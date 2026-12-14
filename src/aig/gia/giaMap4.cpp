/**CFile****************************************************************

  FileName    [giaMap4.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [LUT and cell mapping with arithmetic covers for &if4 and &nf4.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 12, 2026.]

  Revision    [$Id: giaMap4.cpp,v 1.00 2026/12/12 00:00:00 alanmi Exp $]

  Description [Check arithmetic cuts on the original AIG. Map the other
  cones as usual, then join the covers at the cut pins. Internal signals
  with external uses remain live in the ordinary cover. Only the chosen
  LUTs or library cells are emitted, with one output per physical node.]

***********************************************************************/

#if defined(_WIN32) && !defined(NOMINMAX)
#define NOMINMAX
#endif

#include <algorithm>
#include <climits>
#include <cmath>
#include <map>
#include <vector>
#include <utility>

#include "giaEdit.h"
#include "giaMulBox.h"
#include "proof/acec/acec.h"
#include "misc/tim/tim.h"
#include "misc/util/utilTruth.h"
#include "bool/kit/kit.h"

#include "base/main/main.h"
#include "map/mio/mio.h"
#include "map/scl/sclCon.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

namespace Map4
{
using Vec = std::vector<int>;
struct Counter
{
    std::vector<Vec> ins;
    Vec outs;
    int count;
    Vec left, right;
    int lsb = 0; // The regular mapper retains this bit outside the arithmetic cut.
};

struct Detect
{
    Gia_Man_t * g;
    int n;
    Vec_Int_t * v;
    Vec_Wec_t * trees;
    // For each adder, slots 0..2 are the inputs, 3 is the sum and 4
    // the carry. A missing third input denotes a half adder.
    Vec parent, producer, consumer, phase, signs, ranks;
    Detect( Gia_Man_t * p ) : g( p ), n( Gia_ManObjNum( g ) ), parent( n, -1 ), producer( n, -1 ), consumer( n, -1 )
    {
        v = Ree_ManComputeCuts( g, nullptr, 0 );
        trees = Acec_TreeFindTrees( g, v, nullptr, 0, 0 );
        ranks.resize( v->nSize / 6 );
        phase.resize( ranks.size(), -1 );
        signs.resize( ranks.size() );
        Gia_Obj_t *o, *a, *b;
        int i;
        Gia_ManForEachAnd( g, o, i )
            if ( Gia_ObjRecognizeExor( o, &a, &b ) )
                for ( auto q : { Gia_Regular( a ), Gia_Regular( b ) } )
                {
                    int x = Gia_ObjId( g, q );
                    parent[x] = parent[x] == -1 ? i : -2;
                }
    }
    ~Detect()
    {
        Vec_WecFree( trees );
        Vec_IntFree( v );
    }
    int get( int id, int k ) const
    {
        return Vec_IntEntry( v, 6 * id + k );
    }
    int lit( int id, int k ) const
    {
        return 2 * get( id, k ) + ( phase[id] ^ ( ( signs[id] >> k ) & 1 ) );
    }
    // Check both outputs directly over the same boundary, even for a
    // partially redundant cut. Three independent variables fit in one byte.
    int truth( int id, int x, int & left ) const
    {
        for ( int k = 0; k < 3; k++ )
            if ( x == get( id, k ) )
                return k == 0 ? 170 : k == 1 ? 204 : 240;
        if ( --left < 0 )
            return -1;
        auto o = Gia_ManObj( g, x );
        if ( !Gia_ObjIsAnd( o ) )
            return -1;
        int a = truth( id, Gia_ObjFaninId0( o, x ), left );
        int b = truth( id, Gia_ObjFaninId1( o, x ), left );
        if ( a < 0 || b < 0 )
            return -1;
        return ( a ^ ( Gia_ObjFaninC0( o ) ? 255 : 0 ) ) & ( b ^ ( Gia_ObjFaninC1( o ) ? 255 : 0 ) );
    }
    bool check( int id )
    {
        int budget = 80, s = truth( id, get( id, 3 ), budget ), c = truth( id, get( id, 4 ), budget );
        if ( s < 0 || c < 0 )
            return false;
        for ( int m = 0; m < 8; m++ )
        {
            int x = m & 1 ? 85 : 170, y = m & 2 ? 51 : 204, z = get( id, 2 ) ? 240 : 0;
            if ( m & 4 )
                z ^= 255;
            if ( ( ( x & y ) | ( x & z ) | ( y & z ) ) != c )
                continue;
            int inv = x ^ y ^ z ^ s;
            if ( inv != 0 && inv != 255 )
                continue;
            signs[id] = m | ( inv ? 8 : 0 );
            return true;
        }
        return false;
    }
    bool high( Counter & t, Vec & carries )
    {
        int root = carries[0] >> 1;
        for ( int x : carries )
        {
            int y = x >> 1;
            while ( y != root )
            {
                if ( y < root )
                    y = parent[y];
                else
                    root = parent[root];
                if ( y <= 0 || root <= 0 )
                    return false;
            }
        }
        Vec stack{ 2 * root };
        int inv = 0;
        std::sort( carries.begin(), carries.end() );
        Vec seen;
        int budget = 32 * (int)carries.size() + 1024;
        while ( !stack.empty() )
        {
            if ( --budget < 0 )
                return false;
            int l = stack.back();
            stack.pop_back();
            int x = l >> 1;
            auto a = std::lower_bound( carries.begin(), carries.end(), 2 * x );
            if ( a != carries.end() && ( *a >> 1 ) == x )
            {
                inv ^= ( l ^ *a ) & 1;
                seen.push_back( *a );
                continue;
            }
            Gia_Obj_t *f0, *f1, *o = Gia_ManObj( g, x );
            if ( Gia_ObjIsAnd( o ) && Gia_ObjRecognizeExor( o, &f0, &f1 ) )
            {
                inv ^= l & 1;
                for ( auto f : { f0, f1 } )
                    stack.push_back( 2 * Gia_ObjId( g, Gia_Regular( f ) ) + Gia_IsComplement( f ) );
            }
            else
                t.ins.back().push_back( l );
        }
        std::sort( seen.begin(), seen.end() );
        if ( seen != carries )
            return false;
        t.outs.back() = 2 * root + inv;
        return true;
    }
    // Fix a consistent polarity and weight for every internal signal.
    // Summing x+y+z = sum + 2*carry cancels each internal edge once.
    // Require one exposed result bit at every weight, modulo the top bit.
    bool unit( Vec_Int_t * w, Counter & t )
    {
        int id, r, k, idx, h = 0;
        Vec used, list;
        bool ok = true;
        Vec_IntForEachEntryDouble( w, id, r, idx )
        {
            h = std::max( h, r );
            ranks[id] = r;
            if ( !check( id ) )
                ok = false;
            for ( k = 0; k < 5; k++ )
                if ( int x = get( id, k ) )
                {
                    int & target = k < 3 ? consumer[x] : producer[x];
                    if ( target != -1 )
                        ok = false;
                    target = 5 * id + k;
                    used.push_back( x );
                }
        }
        if ( h > 1024 || h < 4 )
            ok = false;
        list.push_back( Vec_IntEntry( w, 0 ) );
        phase[list[0]] = 0;
        for ( size_t i = 0; ok && i < list.size(); i++ )
        {
            int a = list[i];
            for ( k = 0; k < 5; k++ )
            {
                int x = get( a, k ), other = k < 3 ? producer[x] : consumer[x];
                if ( !x || other < 0 )
                    continue;
                int b = other / 5, j = other % 5;
                int want = phase[a] ^ ( ( ( signs[a] >> k ) ^ ( signs[b] >> j ) ) & 1 );
                if ( phase[b] < 0 )
                {
                    phase[b] = want;
                    list.push_back( b );
                }
                if ( phase[b] != want || ranks[a] + ( k == 4 ) != ranks[b] + ( j == 4 ) )
                    ok = false;
            }
        }
        if ( (int)list.size() != w->nSize / 2 )
            ok = false;
        if ( ok )
        {
            // A conditional incrementer can use every unincremented sum
            // as a second output. Cut before its final half-adder chain.
            int last = -1;
            for ( int a : list )
                if ( !ranks[a] && consumer[get( a, 3 )] < 0 )
                    last = a;
            Vec trail;
            while ( last >= 0 && !get( last, 2 ) && consumer[get( last, 3 )] < 0 )
            {
                int a = get( last, 0 ), b = get( last, 1 );
                int chain = trail.empty() ? -1 : get( trail.back(), 4 );
                if ( chain >= 0 && b == chain )
                    std::swap( a, b );
                if ( chain < 0 && producer[a] >= 0 )
                    std::swap( a, b );
                if ( producer[b] < 0 || ( chain < 0 ? producer[a] >= 0 : a != chain ) )
                    break;
                trail.push_back( last );
                int next = consumer[get( last, 4 )];
                last = next < 0 ? -1 : next / 5;
            }
            if ( (int)trail.size() == h + 1 )
            {
                for ( int a : trail )
                {
                    for ( int k = 0; k < 2; k++ )
                        consumer[get( a, k )] = -1;
                    for ( int k = 3; k < 5; k++ )
                        producer[get( a, k )] = -1;
                    ranks[a] = -1;
                }
            }
        }
        if ( ok )
        {
            Vec top;
            t.count = w->nSize / 2;
            t.ins.resize( h + 2 );
            t.outs.assign( h + 2, -1 );
            Vec_IntForEachEntryDouble( w, id, r, idx )
            {
                if ( ranks[id] < 0 )
                    continue;
                for ( int j = 0; j < 3; j++ )
                    if ( producer[get( id, j )] < 0 && lit( id, j ) )
                        t.ins[r].push_back( lit( id, j ) );
                for ( int j = 3; j < 5; j++ )
                    if ( consumer[get( id, j )] < 0 )
                    {
                        int col = r + ( j == 4 );
                        if ( col == h + 1 )
                            top.push_back( lit( id, j ) );
                        else if ( t.outs[col] != -1 )
                            ok = false;
                        else
                            t.outs[col] = lit( id, j );
                    }
            }
            if ( ok && ( top.empty() || !high( t, top ) ) )
                ok = false;
            if ( std::find( t.outs.begin(), t.outs.end(), -1 ) != t.outs.end() )
                ok = false;
        }
        for ( int x : used )
            producer[x] = consumer[x] = -1;
        return ok;
    }
    std::vector<Counter> collect()
    {
        Vec_Int_t * w;
        int i;
        std::vector<Counter> counters;
        Vec_WecForEachLevel( trees, w, i )
        {
            Counter t;
            // Avoid a cut boundary and a second pass over the netlist
            // for short chains. Each tree record is an (adder, rank) pair.
            if ( w->nSize < 2 * 128 || !unit( w, t ) )
                continue;
            counters.push_back( std::move( t ) );
        }
        return counters;
    }
};

struct Signed
{
    Gia_Man_t * g;
    Vec first, next;
    int id( Gia_Obj_t * o )
    {
        return 2 * Gia_ObjId( g, Gia_Regular( o ) ) + Gia_IsComplement( o );
    }
    int mux( int l, int & t, int & e )
    {
        auto o = Gia_ManObj( g, l >> 1 );
        Gia_Obj_t *a, *b;
        if ( !Gia_ObjIsAnd( o ) || !Gia_ObjIsMuxType( o ) )
            return -1;
        Gia_Obj_t * s = Gia_ObjRecognizeMux( o, &a, &b );
        t = id( a ) ^ ( l & 1 );
        e = id( b ) ^ ( l & 1 );
        return id( s );
    }
    int other( int l, int x )
    {
        Gia_Obj_t *o = Gia_ManObj( g, l >> 1 ), *a, *b;
        if ( !Gia_ObjIsAnd( o ) || !Gia_ObjRecognizeExor( o, &a, &b ) )
            return -1;
        if ( ( id( a ) >> 1 ) != ( x >> 1 ) )
            std::swap( a, b );
        return ( id( a ) >> 1 ) == ( x >> 1 ) ? id( b ) ^ ( ( l ^ x ^ id( a ) ) & 1 ) : -1;
    }
    bool conjunction( int l, int x, int y )
    {
        auto o = Gia_ManObj( g, l >> 1 );
        if ( ( l & 1 ) || !Gia_ObjIsAnd( o ) )
            return false;
        int a = Gia_ObjFaninLit0( o, l >> 1 ), b = Gia_ObjFaninLit1( o, l >> 1 );
        return ( a == x && b == y ) || ( a == y && b == x );
    }
    bool prefix( int f, int prev, int bit )
    {
        return !prev ? f == bit : conjunction( f ^ 1, prev ^ 1, bit ^ 1 );
    }
    Signed( Gia_Man_t * p ) : g( p ), first( Gia_ManObjNum( p ), -1 ), next( 2 * Gia_ManObjNum( p ), -1 )
    {
        int i, t, e;
        Gia_Obj_t * o;
        Gia_ManForEachAnd( g, o, i )
            if ( mux( 2 * i, t, e ) >= 0 )
            {
                next[2 * i] = first[e >> 1];
                first[e >> 1] = 2 * i;
                next[2 * i + 1] = first[t >> 1];
                first[t >> 1] = 2 * i + 1;
            }
    }
    int arm( int l, int s, int & t, int & e )
    {
        auto o = Gia_ManObj( g, l >> 1 );
        if ( s >= 0 && !( l & 1 ) && Gia_ObjIsAnd( o ) )
        {
            int a = Gia_ObjFaninLit0( o, l >> 1 ), b = Gia_ObjFaninLit1( o, l >> 1 );
            if ( ( b >> 1 ) == ( s >> 1 ) )
                std::swap( a, b );
            if ( ( a >> 1 ) == ( s >> 1 ) )
            {
                t = b;
                e = a;
                return a;
            }
        }
        return mux( l, t, e );
    }
    // Negating a word toggles bit i precisely when a lower bit is one.
    // Prove the prefix at every bit and allow sign-extension padding.
    bool magnitude( const Vec & A, Vec & raw, int & s )
    {
        int last = 0;
        for ( int l : A )
        {
            int t, e;
            int a = arm( l, s, t, e );
            if ( a < 0 || ( s >= 0 && ( ( a ^ s ) >> 1 ) ) )
                return false;
            if ( a != s )
            {
                std::swap( t, e );
                a ^= 1;
            }
            s = a;
            if ( raw.empty() )
            {
                if ( t != e )
                    return false;
            }
            else
            {
                int v = other( t, e );
                if ( v < 0 || !prefix( v, last, raw.back() ) )
                    return false;
                last = v;
            }
            raw.push_back( e );
        }
        if ( s != raw.back() )
            return false;
        while ( raw.size() > 1 && raw[raw.size() - 2] == s )
            raw.pop_back();
        return true;
    }
    // Match two magnitudes, their triangular product (all bit pairs
    // through this width exactly once), and the final conditional negation.
    // Bit zero is absent from the counter tree. Check its AND at the
    // input of the first output negator. Top-column signs are XOR phases.
    bool trace( Counter & t )
    {
        int w = (int)t.ins.size(), ctrl[2] = { -1, -1 };
        std::map<int, int> cols[2];
        Vec A, B;
        for ( int i = 0; i < w; i++ )
        {
            for ( int l : t.ins[i] )
            {
                if ( l == 1 && i == w - 1 )
                    continue;
                if ( ( l & 1 ) && i < w - 1 )
                    return false;
                auto o = Gia_ManObj( g, l >> 1 );
                if ( !Gia_ObjIsAnd( o ) )
                    return false;
                int a = Gia_ObjFaninLit0( o, l >> 1 ), b = Gia_ObjFaninLit1( o, l >> 1 ), u, v;
                int s = mux( a, u, v ), r = mux( b, u, v );
                auto get = [&]( int l, int s )
                {
                    if ( ctrl[0] >= 0 )
                        for ( int k : ctrl )
                        {
                            if ( s == k )
                                return s;
                            int a = arm( l, k, u, v );
                            if ( a >= 0 && ( a >> 1 ) == ( k >> 1 ) )
                                return k;
                        }
                    return s;
                };
                s = get( a, s );
                r = get( b, r );
                if ( s < 0 || r < 0 || r == s )
                    return false;
                s &= ~1;
                r &= ~1;
                if ( ctrl[0] < 0 )
                {
                    ctrl[0] = s;
                    ctrl[1] = r;
                }
                if ( r == ctrl[0] )
                {
                    std::swap( a, b );
                    std::swap( s, r );
                }
                if ( s != ctrl[0] || r != ctrl[1] )
                    return false;
                cols[0][a]++;
                cols[1][b]++;
            }
        }

        if ( w < 3 || cols[0].size() > w + 1 || cols[1].size() > w + 1 )
            return false;
        // Identify the two least significant factors by checking the
        // missing product against the first carry into the negator.
        for ( int flip = 0; flip < 2; flip++ )
        {
            A.clear();
            B.clear();
            for ( auto p : t.ins[0] )
            {
                auto o = Gia_ManObj( g, p >> 1 );
                int a = Gia_ObjFaninLit0( o, p >> 1 ), b = Gia_ObjFaninLit1( o, p >> 1 );
                if ( !cols[0].count( a ) )
                    std::swap( a, b );
                A.push_back( a );
                B.push_back( b );
            }
            if ( A.size() != 2 || A[0] == A[1] || B[0] == B[1] )
                return false;
            if ( flip )
                std::swap( A[0], A[1] );
            else
                std::swap( B[0], B[1] );
            bool ok = true;
            for ( int i = 1; i < w && ok; i++ )
            {
                Vec seen;
                for ( int p : t.ins[i] )
                {
                    if ( p < 2 )
                        continue;
                    auto o = Gia_ManObj( g, p >> 1 );
                    int a = Gia_ObjFaninLit0( o, p >> 1 ), b = Gia_ObjFaninLit1( o, p >> 1 );
                    if ( !cols[0].count( a ) )
                        std::swap( a, b );
                    if ( a == A[0] && (int)B.size() == i + 1 )
                        B.push_back( b );
                    if ( b == B[0] && (int)A.size() == i + 1 )
                        A.push_back( a );
                    int ia = std::find( A.begin(), A.end(), a ) - A.begin();
                    int ib = std::find( B.begin(), B.end(), b ) - B.begin();
                    if ( ia == (int)A.size() || ib == (int)B.size() || ia + ib != i + 1 ||
                         std::find( seen.begin(), seen.end(), ia ) != seen.end() )
                    {
                        ok = false;
                        break;
                    }
                    seen.push_back( ia );
                }
                if ( (int)seen.size() !=
                     std::min( i + 1, (int)A.size() - 1 ) - std::max( 0, i + 2 - (int)B.size() ) + 1 )
                    ok = false;
            }
            if ( !ok )
                continue;
            Vec a, b;
            if ( !magnitude( A, a, ctrl[0] ) )
            {
                ctrl[0] ^= 1;
                a.clear();
                if ( !magnitude( A, a, ctrl[0] ) )
                    return false;
            }
            if ( !magnitude( B, b, ctrl[1] ) )
            {
                ctrl[1] ^= 1;
                b.clear();
                if ( !magnitude( B, b, ctrl[1] ) )
                    return false;
            }
            Vec outs;
            int prev = 0, bit = 0;
            for ( int i = 0; i < w; i++ )
            {
                int l = t.outs[i];
                if ( i == w - 1 )
                    for ( int z : t.ins[i] )
                        l ^= z & 1;
                for ( int h = first[l >> 1]; h >= 0; h = next[h] )
                {
                    int neg, pos;
                    int sel = mux( h & ~1, neg, pos );
                    if ( h & 1 )
                    {
                        sel ^= 1;
                        std::swap( neg, pos );
                    }
                    if ( sel < 0 || other( sel, ctrl[0] ) != ctrl[1] )
                        continue;
                    int ph = ( l ^ pos ) & 1;
                    int f = other( neg ^ ph, l );
                    if ( f < 0 || ( i ? !prefix( f, prev, bit ) : !conjunction( f, A[0], B[0] ) ) )
                        continue;
                    if ( !i )
                        t.lsb = f;
                    outs.push_back( ( h & ~1 ) + ph );
                    prev = f;
                    bit = l;
                    break;
                }
                if ( (int)outs.size() != i + 1 )
                    return false;
            }
            t.outs.swap( outs );
            t.left.swap( a );
            t.right.swap( b );
            t.ins.clear();
            return true;
        }
        return false;
    }
};

// Nodes use signed literals (2*id+phase). For a LUT the payload is a
// six-variable truth table. For a cell it is the library index.
struct Node
{
    word tt;
    int args[6], n;
};

struct Net
{
    int ci;
    std::vector<Node> nodes;
    Vec outputs;
    static constexpr word vars[6] = { ABC_CONST( 0xaaaaaaaaaaaaaaaa ), ABC_CONST( 0xcccccccccccccccc ),
                                      ABC_CONST( 0xf0f0f0f0f0f0f0f0 ), ABC_CONST( 0xff00ff00ff00ff00 ),
                                      ABC_CONST( 0xffff0000ffff0000 ), ABC_CONST( 0xffffffff00000000 ) };
    Net( int c, int extra ) : ci( c ), nodes( 1 + c + extra ) {}
    int append( word tt, const Vec & args )
    {
        Node a = {};
        a.tt = tt;
        a.n = (int)args.size();
        assert( a.n <= 6 );
        std::copy( args.begin(), args.end(), a.args );
        nodes.push_back( a );
        return 2 * ( (int)nodes.size() - 1 );
    }
    void wire( int o, int l )
    {
        assert( ( o >> 1 ) > ci && ( o >> 1 ) < (int)nodes.size() && nodes[o >> 1].n == 0 );
        Node & a = nodes[o >> 1];
        a.n = 1;
        a.args[0] = l ^ ( o & 1 );
        a.tt = vars[0];
    }
    // Compute actual LUT arrival on the stitched cover and collect live LUTs
    // in topological order. A dependency crossing the same box twice is OK
    // only if there is no combinational cycle.
    Vec level, order;
    bool visit( int id, int depth = 0 )
    {
        if ( level[id] >= 0 )
            return true;
        if ( level[id] == -2 || depth > 8192 )
            return false;
        level[id] = -2;
        Node & a = nodes[id];
        int d = 0;
        for ( int j = 0; j < a.n; j++ )
        {
            int x = a.args[j] >> 1;
            if ( !visit( x, depth + 1 ) )
                return false;
            d = std::max( d, level[x] );
        }
        level[id] = d + ( a.n > 1 );
        order.push_back( id );
        return true;
    }
    int measure( int & area )
    {
        order.clear();
        level.assign( nodes.size(), -1 );
        std::fill( level.begin(), level.begin() + ci + 1, 0 );
        int d = 0;
        area = 0;
        for ( int x : outputs )
        {
            if ( !visit( x >> 1 ) )
                return -1;
            d = std::max( d, level[x >> 1] );
        }
        for ( int x : order )
            area += nodes[x].n > 1;
        return d;
    }
    Gia_Man_t * emit( Gia_Man_t * src, int level )
    {
        Gia_Man_t * q = Gia_ManStart( Gia_ManObjNum( src ) );
        q->pName = Abc_UtilStrsav( src->pName );
        q->pSpec = Abc_UtilStrsav( src->pSpec );
        Vec_Int_t *off = Vec_IntAlloc( nodes.size() ), *map = Vec_IntStart( 1 ), *pins = Vec_IntAlloc( 6 ),
                  *cover = Vec_IntAlloc( 1024 );
        std::map<std::pair<int, word>, Kit_Graph_t *> recipes;
        Vec cp( nodes.size(), -1 );
        auto discard = [&]() -> Gia_Man_t *
        {
            for ( auto & r : recipes )
                if ( r.second )
                    Kit_GraphFree( r.second );
            Vec_IntFree( off );
            Vec_IntFree( map );
            Vec_IntFree( pins );
            Vec_IntFree( cover );
            Gia_ManStop( q );
            return nullptr;
        };
        cp[0] = 0;
        int area = 0;
        for ( int i = 1; i <= ci; i++ )
            cp[i] = Gia_ManAppendCi( q );
        for ( int i : order )
        {
            Node & a = nodes[i];
            Vec_IntClear( pins );
            for ( int k = 0; k < a.n; k++ )
                Vec_IntPush( pins, cp[a.args[k] >> 1] ^ ( a.args[k] & 1 ) );
            if ( a.n == 1 )
            {
                cp[i] = Vec_IntEntry( pins, 0 );
                continue;
            }
            if ( !a.n )
            {
                cp[i] = a.tt & 1;
                continue;
            }
            // A cut output may have become an alias or a constant after
            // joining. Leave that case to the regular mapper.
            for ( int k = 0; k < a.n; k++ )
            {
                int id = Vec_IntEntry( pins, k ) >> 1;
                if ( !id )
                    return discard();
                for ( int h = 0; h < k; h++ )
                    if ( id == ( Vec_IntEntry( pins, h ) >> 1 ) )
                        return discard();
            }
            auto & r = recipes[{ a.n, a.tt }];
            if ( !r )
            {
                unsigned u[2] = { (unsigned)a.tt, (unsigned)( a.tt >> 32 ) };
                r = Kit_TruthToGraph( u, a.n, cover );
            }
            if ( !r )
                return discard();
            cp[i] = Kit_GraphToGia( q, r, pins, 0 );
            int root = cp[i] >> 1;
            Vec_IntSetEntry( off, root, Vec_IntSize( map ) );
            Vec_IntPush( map, a.n );
            for ( int k = 0; k < a.n; k++ )
                Vec_IntPush( map, Vec_IntEntry( pins, k ) >> 1 );
            Vec_IntPush( map, root );
            area++;
        }
        for ( auto & r : recipes )
            Kit_GraphFree( r.second );
        for ( int x : outputs )
            Gia_ManAppendCo( q, cp[x >> 1] ^ ( x & 1 ) );
        Vec_IntFillExtra( off, Gia_ManObjNum( q ), 0 );
        int val, k;
        Vec_IntForEachEntry( off, val, k )
            if ( val )
                Vec_IntAddToEntry( off, k, Gia_ManObjNum( q ) );
        Vec_IntAppend( off, map );
        q->vMapping = off;
        Vec_IntFree( pins );
        Vec_IntFree( cover );
        Vec_IntFree( map );
        q->MappedArea = area;
        q->MappedDelay = level;

        Gie_ManDupMetadata( q, src );
        Gia_ManMappingVerify( q );
        return q;
    }
};

struct Cells : Net
{
    Mio_Cell2_t * lib;
    int nlib, Xor, Xnor, Nand, Nor, Or3, MajI, Aoi32, Aoi222;
    int find( int n, word f )
    {
        for ( int i = 0; i < nlib; i++ )
            if ( lib[i].nFanins == n && lib[i].uTruth == f )
                return i;
        return -1;
    }
    Vec inverters;
    Cells( int n, int nc, Jf_Par_t * p ) : Net( n, nc )
    {
        Vec_Mem_t * mem;
        Vec_Wec_t * matches;
        Mio_LibraryMatchesFetch( (Mio_Library_t *)Abc_FrameReadLibGen(), &mem, &matches, &lib, &nlib, p->fPinFilter,
                                 p->fPinPerm, p->fPinQuick );
        word a = vars[0], b = vars[1], c = vars[2], d = vars[3], e = vars[4], f = vars[5];
        Xor = find( 2, a ^ b );
        Xnor = find( 2, ~( a ^ b ) );
        Nand = find( 2, ~( a & b ) );
        Nor = find( 2, ~( a | b ) );
        Or3 = find( 3, a | b | c );
        MajI = find( 3, ~( ( a & b ) | ( b & c ) | ( a & c ) ) );
        Aoi32 = find( 5, ~( ( a & b & c ) | ( d & e ) ) );
        Aoi222 = find( 6, ~( ( a & b ) | ( c & d ) | ( e & f ) ) );
    }
    bool suitable() const
    {
        for ( int i : { Xor, Xnor, Nand, Nor, Or3, MajI, Aoi32, Aoi222 } )
            if ( i < 0 )
                return false;
        return true;
    }
    int pos( int a )
    {
        if ( a < 2 || !( a & 1 ) )
            return a;
        int v = a >> 1;
        if ( (int)inverters.size() <= v )
            inverters.resize( v + 1 );
        if ( !inverters[v] )
            inverters[v] = append( 3, { a ^ 1 } );
        return inverters[v];
    }
    int product( int a, int b )
    {
        if ( !a || !b || ( a ^ b ) == 1 )
            return 0;
        if ( a == 1 || a == b )
            return b;
        if ( b == 1 )
            return a;
        if ( ( a & b & 1 ) )
            return append( Nor, { a ^ 1, b ^ 1 } );
        return append( Nand, { pos( a ), pos( b ) } ) ^ 1;
    }
    // Use three single-output gates. At least one bit and no majority
    // means exactly one bit. The other odd case is all three bits set.
    // Negating all three inputs complements both outputs.
    void add( int a, int b, int c, int & sum, int & carry )
    {
        if ( a < 2 )
            std::swap( a, c );
        if ( b < 2 )
            std::swap( b, c );
        if ( c < 2 )
        {
            carry = !c ? product( a, b ) : product( a ^ 1, b ^ 1 ) ^ 1;
            if ( a < 2 || b < 2 || ( a ^ b ) <= 1 )
                sum = a ^ b ^ c;
            else
                sum = append( ( a ^ b ^ c ) & 1 ? Xnor : Xor, { a & ~1, b & ~1 } );
            return;
        }
        int h = ( ( a & 1 ) + ( b & 1 ) + ( c & 1 ) ) >= 2;
        a = pos( a ^ h );
        b = pos( b ^ h );
        c = pos( c ^ h );
        int neg = append( MajI, { a, b, c } );
        int any = append( Or3, { a, b, c } );
        sum = append( Aoi32, { a, b, c, any, neg } ) ^ 1 ^ h;
        carry = neg ^ 1 ^ h;
    }
    Gia_Man_t * emitCells( Gia_Man_t * src, Jf_Par_t * p )
    {
        Vec_Int_t *gates = Vec_IntAlloc( 4 * order.size() ), *outs = Vec_IntAlloc( outputs.size() );
        Vec cp( nodes.size(), -1 );
        int count = 0;
        for ( int i = 1; i <= ci; i++ )
            cp[i] = i + 1;
        auto copy = [&]( int l )
        {
            if ( l < 2 )
                return l;
            assert( !( l & 1 ) && cp[l >> 1] >= 0 );
            return cp[l >> 1];
        };
        for ( int i : order )
        {
            Node & a = nodes[i];
            if ( !a.tt )
            {
                assert( a.n == 1 );
                cp[i] = copy( a.args[0] );
                continue;
            }
            assert( a.n == (int)lib[a.tt].nFanins );
            Vec_IntPush( gates, (int)a.tt );
            for ( int k = 0; k < a.n; k++ )
                Vec_IntPush( gates, copy( a.args[k] ) );
            cp[i] = ci + 2 + count++;
        }
        for ( int l : outputs )
            Vec_IntPush( outs, copy( l ) );
        auto q = Nf4_ManExport( src, p, lib, count, gates, outs );
        Vec_IntFree( gates );
        Vec_IntFree( outs );
        return q;
    }
};

struct Cover
{
    Gia_Man_t * g;
    std::vector<Counter> & all;
    Vec ci, co, pin, place, proxies;
    int n;
    Cover( Gia_Man_t * p, std::vector<Counter> & a )
        : g( p ), all( a ), pin( Gia_ManObjNum( p ) ), place( pin.size() ), n( Gia_ManCiNum( p ) )
    {
    }
    // Pin macro outputs as additional inputs and expose the required
    // operands as extra outputs. Copy the other live ANDs in input order.
    Gia_Man_t * partition()
    {
        int i;
        Gia_Obj_t * o;
        Vec needed( place.size() );
        for ( auto & t : all )
            for ( int x : t.outs )
            {
                // A signed match can move a cut beyond its original sum
                // bits. Recheck single ownership at the final boundary.
                if ( place[x >> 1] )
                    return nullptr;
                ci.push_back( x >> 1 );
                place[x >> 1] = n + (int)ci.size();
            }
        Gia_ManForEachCo( g, o, i )
            needed[Gia_ObjFaninId0p( g, o )] = 1;
        auto use = [&]( int l )
        {
            int x = l >> 1;
            if ( !x || pin[x] )
                return;
            co.push_back( x );
            pin[x] = (int)co.size();
            needed[x] = 1;
        };
        for ( auto & t : all )
        {
            for ( auto & row : t.ins )
                for ( int l : row )
                    use( l );
            for ( int l : t.left )
                use( l );
            for ( int l : t.right )
                use( l );
        }
        Gia_ManForEachAndReverse( g, o, i )
            if ( needed[i] && !place[i] )
                needed[Gia_ObjFaninId0( o, i )] = needed[Gia_ObjFaninId1( o, i )] = 1;
        Gia_Man_t * q = Gia_ManStart( Gia_ManObjNum( g ) + ci.size() + co.size() );
        q->pName = Abc_UtilStrsav( g->pName );
        Vec cp( place.size() );
        Gia_ManForEachCi( g, o, i )
            cp[Gia_ObjId( g, o )] = Gia_ManAppendCi( q );
        for ( int x : ci )
            cp[x] = Gia_ManAppendCi( q );
        Gia_ManForEachAnd( g, o, i )
            if ( needed[i] && !place[i] )
                cp[i] = Gia_ManAppendAnd( q, cp[Gia_ObjFaninId0( o, i )] ^ Gia_ObjFaninC0( o ),
                                          cp[Gia_ObjFaninId1( o, i )] ^ Gia_ObjFaninC1( o ) );
        Gia_ManForEachCo( g, o, i )
            Gia_ManAppendCo( q, cp[Gia_ObjFaninId0p( g, o )] ^ Gia_ObjFaninC0( o ) );
        for ( int x : co )
            Gia_ManAppendCo( q, cp[x] );
        return q;
    }
    void importCells( Cells & net, Gia_Man_t * mapped )
    {
        Vec cp( 2 * Gia_ManObjNum( mapped ), -1 );
        cp[0] = 0;
        cp[1] = 1;
        int i, j, x, lit;
        Gia_Obj_t * o;
        Gia_ManForEachCi( mapped, o, i )
            cp[2 * Gia_ObjId( mapped, o )] = 2 * ( i + 1 );
        Gia_ManForEachObj1( mapped, o, i )
        {
            if ( Gia_ObjIsCo( o ) )
                continue;
            int first = Gia_ObjIsAnd( o ) && Gia_ObjIsCellInv( mapped, 2 * i );
            for ( int h = 0; h < 2; h++ )
            {
                lit = 2 * i + ( h ^ first );
                if ( !Gia_ObjIsCell( mapped, lit ) )
                    continue;
                if ( Gia_ObjIsCellInv( mapped, lit ) )
                    cp[lit] = net.pos( cp[lit ^ 1] ^ 1 );
                else
                {
                    Vec args;
                    Gia_CellForEachFanin( mapped, lit, x, j )
                    {
                        assert( cp[x] >= 0 );
                        args.push_back( cp[x] );
                    }
                    cp[lit] = net.append( Gia_ObjCellId( mapped, lit ), args );
                }
            }
        }
        proxies.push_back( 0 );
        Gia_ManForEachCo( mapped, o, i )
        {
            int l = cp[Gia_ObjFaninLit0p( mapped, o )];
            assert( l >= 0 );
            if ( i < Gia_ManCoNum( g ) )
                net.outputs.push_back( l );
            else
                proxies.push_back( l );
        }
    }
    void importLuts( Net & net, Gia_Man_t * mapped )
    {
        Vec cp( Gia_ManObjNum( mapped ) );
        int i, j, x;
        Gia_Obj_t * o;
        Vec_Wrd_t * temp = Vec_WrdStart( Gia_ManObjNum( mapped ) );
        Gia_ManForEachCi( mapped, o, i )
            cp[Gia_ObjId( mapped, o )] = 2 * ( i + 1 );
        Gia_ManForEachLut( mapped, i )
        {
            Vec args;
            Gia_LutForEachFanin( mapped, i, x, j )
                args.push_back( cp[x] );
            cp[i] = net.append( Gia_ObjComputeTruthTable6Lut( mapped, i, temp ), args );
        }
        Vec_WrdFree( temp );
        proxies.push_back( 0 );
        Gia_ManForEachCo( mapped, o, i )
        {
            int l = cp[Gia_ObjFaninId0p( mapped, o )] ^ Gia_ObjFaninC0( o );
            if ( i < Gia_ManCoNum( g ) )
                net.outputs.push_back( l );
            else
                proxies.push_back( l );
        }
    }
    int mapPin( int l )
    {
        return proxies[pin[l >> 1]] ^ ( l & 1 );
    }
    int simple( Net & net, Vec pins, word f )
    {
        Vec args;
        for ( size_t i = 0; i < pins.size(); i++ )
        {
            int l = pins[i];
            if ( l < 2 )
                f = l ? Abc_Tt6Cofactor1( f, i ) : Abc_Tt6Cofactor0( f, i );
            else
            {
                if ( l & 1 )
                    f = Abc_Tt6Flip( f, i );
                for ( size_t k = 0; k < i; k++ )
                    if ( ( pins[k] >> 1 ) == ( l >> 1 ) )
                    {
                        f = ( Net::vars[k] & Abc_Tt6Cofactor1( f, i ) ) |
                            ( ~Net::vars[k] & Abc_Tt6Cofactor0( f, i ) );
                        break;
                    }
            }
            args.push_back( l & ~1 );
        }
        int n = Abc_Tt6MinBase( &f, args.data(), (int)args.size() );
        if ( !n )
            return f & 1;
        if ( n == 1 )
            return args[0] ^ ( f & 1 );
        args.resize( n );
        return net.append( f, args );
    }
    static void constants( std::vector<Vec> & rows, Vec & cons )
    {
        for ( size_t i = 0; i < rows.size(); i++ )
        {
            if ( cons[i] & 1 )
            {
                rows[i].push_back( 1 );
                cons[i]--;
            }
            cons[i + 1] += cons[i] / 2;
        }
    }
    // Radix-4 Booth digits are prev + lo - 2*hi. Each shifted partial
    // product bit takes five pins. Add the negation correction at the
    // low end and collapse the sign extension into one bit and a bias.
    void buildLuts( Net & net, const Counter & t )
    {
        int shift = !t.left.empty();
        int w = (int)t.outs.size() + shift;
        std::vector<Vec> rows( w );
        for ( int i = 0; i < (int)t.ins.size(); i++ )
            for ( int l : t.ins[i] )
                rows[i].push_back( mapPin( l ) );
        if ( shift )
        {
            Vec A, B;
            for ( int x : t.left )
                A.push_back( mapPin( x ) );
            for ( int x : t.right )
                B.push_back( mapPin( x ) );
            if ( A.size() < B.size() )
                A.swap( B );
            int m = A.size(), n = B.size();
            Vec cons( w + 1 );
            auto put = [&]( int i, int l )
            {
                if ( i < w && l )
                    rows[i].push_back( l );
            };
            auto X = Net::vars;
            word odd = X[0] ^ X[1], doubleBit = ( X[1] ^ X[2] ) & X[4];
            word digit = X[2] ^ ( ( odd & X[3] ) | ( ~odd & doubleBit ) );
            for ( int j = 0; j < n && j < w; j += 2 )
            {
                int prev = j ? B[j - 1] : 0, lo = B[j], hi = j + 1 < n ? B[j + 1] : B.back();
                put( j, hi );
                for ( int i = 0; i <= m && i + j < w; i++ )
                {
                    int v = simple( net, { prev, lo, hi, A[std::min( i, m - 1 )], i ? A[i - 1] : 0 }, digit );
                    if ( i == m )
                    {
                        v ^= 1;
                        cons[i + j]--;
                    }
                    put( i + j, v );
                }
            }
            constants( rows, cons );
        }
        // Each 6:3 counter emits the bits of a population count at
        // weights 1, 2 and 4. Discard carries above the observed width.
        for ( int i = 0; i < w; i++ )
        {
            auto & row = rows[i];
            size_t head = 0;
            while ( row.size() - head > 1 )
            {
                Vec pins;
                word sum = 0, c1 = 0, c2 = 0;
                auto var = [&]( int l ) -> word
                {
                    if ( l < 2 )
                        return l ? ~(word)0 : 0;
                    auto a = std::find( pins.begin(), pins.end(), l & ~1 );
                    size_t id = a - pins.begin();
                    if ( a == pins.end() )
                        pins.push_back( l & ~1 );
                    return ( l & 1 ) ? ~Net::vars[id] : Net::vars[id];
                };
                size_t stop = std::min( row.size(), head + 6 );
                while ( head < stop )
                {
                    word v = var( row[head++] );
                    c2 ^= sum & c1 & v;
                    c1 ^= sum & v;
                    sum ^= v;
                }
                auto emit = [&]( word f ) -> int
                {
                    Vec tmp = pins;
                    int k = Abc_Tt6MinBase( &f, tmp.data(), tmp.size() );
                    if ( !k )
                        return f & 1;
                    if ( k == 1 )
                        return tmp[0] ^ ( f & 1 );
                    tmp.resize( k );
                    return net.append( f, tmp );
                };
                row.push_back( emit( sum ) );
                if ( i + 1 < w && c1 )
                    rows[i + 1].push_back( emit( c1 ) );
                if ( i + 2 < w && c2 )
                    rows[i + 2].push_back( emit( c2 ) );
            }
            if ( i < shift )
                continue;
            int out = 2 * place[t.outs[i - shift] >> 1] + ( t.outs[i - shift] & 1 );
            net.wire( out, row.size() == head ? 0 : row[head] );
        }
    }
    // Form the four unsigned digit choices 0, A, 2*A and 3*A once.
    // Select a row with one AOI222 per internal bit. Correct for the
    // sign bits of both operands modulo 2^w, including their cross term.
    void buildCells( Cells & net, const Counter & t )
    {
        int shift = !t.left.empty();
        int w = (int)t.outs.size() + shift;
        std::vector<Vec> rows( w );
        for ( int i = 0; i < (int)t.ins.size(); i++ )
            for ( int l : t.ins[i] )
                rows[i].push_back( mapPin( l ) );
        if ( shift )
        {
            Vec A, B;
            for ( int x : t.left )
                A.push_back( mapPin( x ) );
            for ( int x : t.right )
                B.push_back( mapPin( x ) );
            if ( A.size() < B.size() )
                A.swap( B );
            int m = A.size(), n = B.size();
            Vec cons( w + 1 );
            auto put = [&]( int i, int l )
            {
                if ( i < w && l )
                    rows[i].push_back( l );
            };
            A.push_back( 0 );
            B.push_back( 0 );
            Vec triple( m + 2 );
            int carry = 0;
            for ( int i = 0; i <= m; i++ )
                net.add( A[i], i ? A[i - 1] : 0, carry, triple[i], carry );
            triple[m + 1] = carry;
            for ( int j = 0; j < n && j < w; j += 2 )
            {
                int lo = B[j], hi = B[j + 1];
                if ( !hi )
                {
                    for ( int i = 0; i < m && i + j < w; i++ )
                        put( i + j, net.product( A[i], lo ) );
                    continue;
                }
                int d1 = net.pos( net.product( lo, hi ^ 1 ) );
                int d2 = net.pos( net.product( lo ^ 1, hi ) );
                int d3 = net.pos( net.product( lo, hi ) );
                put( j, net.product( lo, A[0] ) );
                for ( int i = 1; i <= m + 1 && i + j < w; i++ )
                {
                    int a = i >= m ? 0 : A[i], b = A[i - 1], c = triple[i];
                    if ( !a || !b || !c )
                    {
                        int u = net.product( d1, a ), v = net.product( d2, b ), r = net.product( d3, c );
                        put( i + j, net.product( net.product( u ^ 1, v ^ 1 ), r ^ 1 ) ^ 1 );
                    }
                    else
                        put( i + j,
                             net.append( net.Aoi222, { d1, net.pos( a ), d2, net.pos( b ), d3, net.pos( c ) } ) ^
                                 1 );
                }
            }

            for ( int i = 0; i < n && m + i < w; i++ )
            {
                put( m + i, net.product( A[m - 1], B[i] ) ^ 1 );
                cons[m + i]--;
            }
            for ( int i = 0; i < m && n + i < w; i++ )
            {
                put( n + i, net.product( A[i], B[n - 1] ) ^ 1 );
                cons[n + i]--;
            }
            if ( m + n < w )
                put( m + n, net.product( A[m - 1], B[n - 1] ) );
            constants( rows, cons );
        }
        for ( int i = 0; i < w; i++ )
        {
            auto & values = rows[i];
            size_t k = 0;
            while ( k + 1 < values.size() )
            {
                int a = values[k++], b = values[k++], c = k < values.size() ? values[k++] : 0, s, carry;
                net.add( a, b, c, s, carry );
                values.push_back( s );
                if ( i + 1 < w && carry )
                    rows[i + 1].push_back( carry );
            }
            if ( i < shift )
                continue;
            int out = 2 * place[t.outs[i - shift] >> 1];
            int value = net.pos( ( values.empty() ? 0 : values.back() ) ^ ( t.outs[i - shift] & 1 ) );
            net.wire( out, value );
            net.nodes[out >> 1].tt = 0;
        }
    }
};

////////////////////////////////////////////////////////////////////////
///                     INTERNAL PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Finds arithmetic regions and verifies the adder cuts.]

  Description [Only the LUT cover can stitch timed partitions. Keep the ordinary path
  for explicit nodes, constraints and choices and for all cell mappings.]

***********************************************************************/
static std::vector<Counter> Match( Gia_Man_t * g, int verbose, bool timed = false )
{
    if ( Gia_ManAndNum( g ) < 256 || Gia_ManAndNum( g ) > INT_MAX / 30 || g->fGiaSimple ||
         ( g->pManTime && !timed ) || g->vCiArrs || g->vCoReqs || g->vInArrs || g->vOutReqs ||
         Gia_ManHasChoices( g ) || Gia_ManMuxNum( g ) || Gia_ManXorNum( g ) || Gia_ManBufNum( g ) )
        return {};
    int i, nXors = 0;
    Gia_Obj_t *o, *a, *b;
    Gia_ManForEachAnd( g, o, i )
    {
        if ( !Gia_ObjFaninId0( o, i ) || !Gia_ObjFaninId1( o, i ) )
            return {};
        nXors += Gia_ObjRecognizeExor( o, &a, &b ) != 0;
    }
    if ( nXors < 128 )
        return {};
    auto all = Detect( g ).collect();
    if ( all.empty() )
        return {};
    Signed matcher( g );
    int products = 0, adders = 0;
    for ( auto & t : all )
    {
        adders += t.count;
        products += matcher.trace( t );
    }
    if ( verbose )
        Abc_Print( 1, "Arithmetic cuts: %d adders in %d regions, %d signed products.\n", adders, (int)all.size(),
                   products );
    return all;
}

/**Function*************************************************************

  Synopsis    [Combines an arithmetic LUT cover with the ordinary timed cover.]

  Description [Compare the arithmetic candidate against the regular timed cover. Use
  the regular cover's box arrivals and required times at its pins.
  A candidate that is late at one boundary can still replace
  independent cones at other boundaries.]

***********************************************************************/
static Gia_Man_t * LutCover( Gia_Man_t * g, Gia_Man_t * base, If3_Par_t * p, std::vector<Counter> & all )
{
    int ni = Gia_ManCiNum( g ), no = Gia_ManCoNum( g );
    bool boxed = Gia_ManBoxNum( base ) != 0;
    float target = p->fArea ? (float)( INT_MAX / 4 ) : p->DelayTarget > 0 ? p->DelayTarget : p->Delay;
    std::vector<float> arrival( ni ), limit( no, target );
    if ( boxed && !p->fArea && Gie_ManLutBoxTimes( base, target, arrival.data(), limit.data() ) < 0 )
        return nullptr;
    Cover c( g, all );
    auto rem = c.partition();
    if ( !rem )
        return nullptr;
    If3_Par_t trial = *p;
    trial.DelayTarget = target;
    if ( boxed && !p->fArea )
    {
        // The temporary graph has extra arithmetic terminals and no TIM.
        // Set the original terminal constraints explicitly. Arithmetic
        // dependencies are checked on the completed cover below.
        trial.fMap4 = IF4_MAP_REGION;
        rem->vInArrs = Vec_FltStart( Gia_ManCiNum( rem ) );
        rem->vOutReqs = Vec_FltStart( Gia_ManCoNum( rem ) );
        for ( int i = 0; i < ni; ++i )
            Vec_FltWriteEntry( rem->vInArrs, i, arrival[i] );
        for ( int i = 0; i < Gia_ManCoNum( rem ); ++i )
            Vec_FltWriteEntry( rem->vOutReqs, i, i < no ? limit[i] : target );
    }
    auto mapped = If4_ManMapCuts( rem, &trial );
    if ( mapped != rem )
        Gia_ManStop( rem );
    if ( !mapped )
        return nullptr;
    Net net( c.n, c.ci.size() );
    c.importLuts( net, mapped );
    Gia_ManStop( mapped );
    for ( auto & t : all )
        c.buildLuts( net, t );
    int area = 0, depth = net.measure( area );
    if ( depth < 0 )
        return nullptr;
    if ( !p->fArea )
    {
        std::vector<float> time( net.nodes.size() );
        for ( int i = 0; i < ni; ++i )
            time[1 + i] = arrival[i];
        for ( int id : net.order )
        {
            auto & node = net.nodes[id];
            for ( int j = 0; j < node.n; ++j )
                time[id] = std::max( time[id], time[node.args[j] >> 1] );
            time[id] += node.n > 1;
        }
        Vec late;
        for ( int i = 0; i < no; ++i )
            if ( time[net.outputs[i] >> 1] > limit[i] )
                late.push_back( i );
        if ( !late.empty() )
        {
            // Both mappings use the same CI literals. Import regular
            // drivers for only the late outputs and recount the live union.
            if ( p->fVerbose )
                Abc_Print( 1, "&if4: keeping timed cuts at %d of %d outputs.\n", (int)late.size(), no );
            if ( late.size() == no )
                return nullptr;
            c.importLuts( net, base );
            for ( int i : late )
                net.outputs[i] = net.outputs[no + i];
            net.outputs.resize( no );
            depth = net.measure( area );
            if ( depth < 0 )
                return nullptr;
        }
    }
    if ( p->fVerbose )
        Abc_Print( 1, "&if4: arithmetic candidate %d LUTs, timed cover %d LUTs.\n", area, p->Area );
    if ( area >= p->Area )
        return nullptr;
    auto q = net.emit( base, depth );
    if ( !q )
        return nullptr;
    float delay = boxed ? Gie_ManLutBoxDelay( q ) : (float)depth;
    if ( delay < 0 || ( !p->fArea && delay > target ) )
    {
        Gia_ManStop( q );
        return nullptr;
    }
    q->MappedDelay = (int)ceil( delay );
    p->Area = area;
    p->Delay = delay;
    p->Edge = 0;
    for ( int i : net.order )
        if ( net.nodes[i].n > 1 )
            p->Edge += net.nodes[i].n;
    return q;
}

/**Function*************************************************************

  Synopsis    [Maps arithmetic and remaining logic to single-output cells.]

***********************************************************************/
static Gia_Man_t * CellCover( Gia_Man_t * g, Jf_Par_t * p, int recover )
{
    auto all = Match( g, p->fVerbose );
    if ( all.empty() )
        return nullptr;
    Cover c( g, all );
    auto rem = c.partition();
    if ( !rem )
        return nullptr;
    Cells net( c.n, c.ci.size(), p );
    if ( !net.suitable() )
    {
        Gia_ManStop( rem );
        return nullptr;
    }
    int target = (int)p->MapDelayTarget;
    if ( !target && p->DelayTarget > 0 && p->DelayTarget < SCL_INFINITY / SCL_NUM )
        target = p->DelayTarget * SCL_NUM;
    auto mapped = Nf4_ManMapCuts( rem, p, recover );
    if ( mapped != rem )
        Gia_ManStop( rem );
    if ( !mapped )
        return nullptr;
    c.importCells( net, mapped );
    Gia_ManStop( mapped );
    for ( auto & t : all )
        c.buildCells( net, t );
    int area = 0;
    if ( net.measure( area ) < 0 )
        return nullptr;
    auto q = net.emitCells( g, p );
    if ( !p->fAreaOnly && target > 0 && p->MapDelay > target )
    {
        Gia_ManStop( q );
        return nullptr;
    }
    return q;
}
} // namespace Map4

/**Function*************************************************************

  Synopsis    [Estimates an initial delay allowance for crossing a box.]

  Description [Reserve a box crossing in the first cut-open cover. The longest arc
  is a heuristic, not a timing bound for paths with multiple boxes.
  Read each table once and validate the assembled mapping using TIM.]

***********************************************************************/
static float If4_BoxMargin( Gia_Man_t * g )
{
    auto t = (Tim_Man_t *)g->pManTime;
    float margin = 0;
    std::vector<char> seen( Tim_ManDelayTableNum( t ) );
    for ( int b = 0; b < Tim_ManBoxNum( t ); ++b )
    {
        int id = Tim_ManBoxDelayTableId( t, b );
        if ( id < 0 || id >= (int)seen.size() || seen[id] )
            continue;
        seen[id] = 1;
        auto table = Tim_ManBoxDelayTable( t, b );
        size_t size = (size_t)Tim_ManBoxInputNum( t, b ) * Tim_ManBoxOutputNum( t, b );
        for ( size_t k = 0; k < size; ++k )
            margin = std::max( margin, table[3 + k] );
    }
    return margin;
}

////////////////////////////////////////////////////////////////////////
///                     EXPORTED PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Collects the operand and result literals of signed products.]

  Description [The XAIG box includes the full product, including bit zero. Leave
  unrelated weighted sums available to the logic mappers.]

***********************************************************************/
std::vector<GiaMulBox::Product> GiaMulBox::FindSigned( Gia_Man_t * p )
{
    std::vector<Product> result;
    for ( auto & t : Map4::Match( p, 0 ) )
    {
        if ( t.left.empty() )
            continue;
        t.outs.insert( t.outs.begin(), t.lsb );
        result.push_back( { std::move( t.left ), std::move( t.right ), std::move( t.outs ), true } );
    }
    return result;
}

/**Function*************************************************************

  Synopsis    [Maps a GIA to LUTs and checks the assembled cover against box timing.]

***********************************************************************/
Gia_Man_t * If4_ManPerformMapping( Gia_Man_t * g, If3_Par_t * p, int arithmetic )
{
    if ( !g || !p )
        return nullptr;
    p->fMap4 = 1;
    p->fMuxCuts = p->nLutSize == 6 && ( p->fArea || p->DelayTarget > 0 );
    std::vector<Map4::Counter> all;
    bool boxed = Gia_ManBoxNum( g ) != 0;
    if ( arithmetic && p->nLutSize == 6 && p->fPack &&
         ( !boxed || ( !Gia_ManRegNum( g ) && Gia_ManIsNormalized( g ) && Gia_ManObjNum( g ) <= INT_MAX / 64 ) ) )
        all = Map4::Match( g, p->fVerbose, boxed );
    // A cut-open interface allows the plain mapper to use construction
    // choices, MUX cuts and reverse recovery. Restore the exact pin order
    // and check every timing arc before accepting this first attempt.
    if ( boxed && all.empty() && ( p->DelayTarget > 0 || p->fArea ) && !Gia_ManRegNum( g ) &&
         Gia_ManIsNormalized( g ) && !g->fGiaSimple && !Gia_ManHasChoices( g ) && !Gia_ManBufNum( g ) &&
         !Gia_ManMuxNum( g ) && !Gia_ManXorNum( g ) && !g->vCiArrs && !g->vCoReqs && !g->vInArrs && !g->vOutReqs )
    {
        Map4::Cover c( g, all );
        auto rem = c.partition();
        If3_Par_t trial = *p;
        if ( trial.DelayTarget > 1 )
            trial.DelayTarget = std::max( 1.0f, trial.DelayTarget - If4_BoxMargin( g ) );
        auto q = If4_ManMapCuts( rem, &trial );
        if ( rem != q )
            Gia_ManStop( rem );
        if ( q )
        {
            Gie_ManDupMetadata( q, g );
            float delay = Gie_ManLutBoxDelay( q );
            if ( p->fVerbose )
                Abc_Print( 1, "&if4: cut-open interface delay %.3f, area %d.\n", delay, trial.Area );
            if ( delay >= 0 && ( p->fArea || delay <= p->DelayTarget ) )
            {
                float cutTarget = trial.DelayTarget;
                trial.DelayTarget = p->DelayTarget;
                *p = trial;
                p->Delay = delay;
                q->MappedDelay = (int)ceil( delay );
                return If4_ManRemap( q, p, cutTarget, Gia_ManAndNum( g ) );
            }
            Gia_ManStop( q );
        }
    }
    bool plainChoices = !g->pManTime && p->fSynthesis && !p->fArea && p->DelayTarget > 0 &&
                        !Gia_ManHasChoices( g ) && !Gia_ManBufNum( g ) && !Gia_ManXorNum( g ) && !g->fGiaSimple &&
                        !g->vCiArrs && !g->vCoReqs && !g->vInArrs && !g->vOutReqs;
    auto base = If4_ManMapCuts( g, p );
    // A choice graph can displace a critical cut of the original graph.
    // Give plain AIGs the same second chance as the cut-open interface.
    if ( plainChoices && base && base != g && p->Delay > p->DelayTarget )
    {
        If3_Par_t trial = *p;
        trial.fSynthesis = 0;
        auto original = If4_ManMapCuts( g, &trial );
        if ( original && trial.Delay < p->Delay )
        {
            Gia_ManStop( base );
            base = original;
            trial.fSynthesis = p->fSynthesis;
            *p = trial;
        }
        else if ( original && original != g )
            Gia_ManStop( original );
    }
    if ( !base || base == g )
        return base;
    if ( all.empty() )
    {
        float limit = p->DelayTarget > 0 ? p->DelayTarget : p->Delay;
        if ( p->nRemapIters && boxed && base->pManTime )
            limit = std::max( 1.0f, limit - If4_BoxMargin( base ) );
        return If4_ManRemap( base, p, limit, Gia_ManAndNum( g ) );
    }
    if ( auto q = Map4::LutCover( g, base, p, all ) )
    {
        Gia_ManStop( base );
        return q;
    }
    return base;
}

/**Function*************************************************************

  Synopsis    [Maps a GIA to cells with optional arithmetic matching.]

***********************************************************************/
Gia_Man_t * Nf4_ManPerformMapping( Gia_Man_t * g, Jf_Par_t * p, int recover, int arithmetic )
{
    if ( !g || !p || !Abc_FrameReadLibGen() )
        return nullptr;
    if ( arithmetic && p->nLutSize == 6 && !Scl_ConIsRunning() )
    {
        Jf_Par_t trial = *p;
        if ( auto q = Map4::CellCover( g, &trial, recover ) )
        {
            *p = trial;
            return q;
        }
    }
    return Nf4_ManMapCuts( g, p, recover );
}

ABC_NAMESPACE_IMPL_END

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
