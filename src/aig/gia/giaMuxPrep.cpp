/**CFile****************************************************************

  FileName    [giaMuxPrep.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Depth-guarded MUX and comparison restructuring before mapping.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 12, 2026.]

  Revision    [$Id: giaMuxPrep.cpp,v 1.00 2026/12/12 00:00:00 alanmi Exp $]

***********************************************************************/

#if defined(_WIN32) && !defined(NOMINMAX)
#define NOMINMAX
#endif

#include <algorithm>
#include <array>
#include <cstdlib>
#include <climits>
#include <iterator>
#include <map>
#include <tuple>
#include <utility>
#include <vector>
#include <unordered_map>
#include <unordered_set>

#include "giaEdit.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////


namespace MuxPrep
{

using Vec = std::vector<int>;
struct Mux
{
    int sel, hi, lo;
};

////////////////////////////////////////////////////////////////////////
///                     INTERNAL PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Reads MUX literals with a positive select and phased data.]

  Description [A select is always positive here. Push edge phases down to both data
  inputs, including at complemented internal nodes of a priority chain.]

***********************************************************************/
static Mux Read( Gia_Man_t * p, int lit )
{
    Mux m;
    m.sel = Gia_ObjRecognizeMuxLits( p, Gia_ManObj( p, lit >> 1 ), &m.hi, &m.lo );
    m.hi ^= lit & 1;
    m.lo ^= lit & 1;
    return m;
}

/**Function*************************************************************

  Synopsis    [Hashes a MUX while preserving data polarity and branch order.]

***********************************************************************/
static int MakeMux( Gia_Man_t * p, int sel, int hi, int lo )
{
    // Preserve the chosen data phases and product order. Gia_ManHashMux
    // can normalize both, changing which products share with other lanes.
    if ( hi == lo )
        return hi;
    int a = Gia_ManHashAnd( p, sel, hi );
    int b = Gia_ManHashAnd( p, sel ^ 1, lo );
    return Gia_ManHashOr( p, a, b );
}

// Numbered terminals are data literals, followed by constants 0 and 1.
// Internal references follow the constants. A negative select ~i refers
// to address input i (the last input can be a shared enable).
struct Plan
{
    Vec inputs, enable;
    std::vector<Mux> nodes;
    int root = -1;
    int lanes = 0;
};

struct Job
{
    int id;
    Plan * plan;
    Vec data;
};

// Construct a reduced decision diagram of the *selected terminal*, not
// of each lane's data. Keep the variable order deterministic. A terminal
// with a large region can be decoded once and shared across all lanes.
class Diagram
{
    int nData;
    std::vector<Mux> nodes;
    std::map<std::array<int, 3>, int> unique;
    Vec seen;
    int limit;

    int add( int sel, int hi, int lo )
    {
        if ( hi == lo )
            return hi;
        int id = nData + 2 + (int)nodes.size();
        auto res = unique.emplace( std::array<int, 3>{ sel, hi, lo }, id );
        if ( res.second )
            nodes.push_back( { sel, hi, lo } );
        return res.first->second;
    }

    // The only don't-cares (-1) are addresses masked by the outer MUX.
    // A compatible pair of cofactors can eliminate an address variable.
    int build( const Vec & table, unsigned vars )
    {
        if ( nodes.size() > limit )
            return -1;
        int low = nData + 2, high = -1, count = 0;
        std::fill( seen.begin(), seen.end(), 0 );
        for ( int v : table )
            if ( v >= 0 && !seen[v]++ )
                low = std::min( low, v ), high = std::max( high, v ), ++count;
        if ( count <= 1 )
            return high;
        if ( count == 2 && high < nData )
        {
            Vec cond = table;
            for ( int & v : cond )
                if ( v >= 0 )
                    v = nData + ( v == high );
            int c = build( cond, vars );
            return c < 0 ? -1 : add( c, high, low );
        }

        std::tuple<int, int, int, int> best;
        int split = -1, bit = 0, stride = (int)table.size();
        for ( int k = 19; k >= 0; --k )
        {
            if ( !( vars & ( 1u << k ) ) )
                continue;
            stride >>= 1;
            int n0 = 0, n1 = 0;
            bool compatible = true;
            std::fill( seen.begin(), seen.end(), 0 );
            for ( int i = 0; i < table.size(); i += 2 * stride )
                for ( int j = i; j < i + stride; ++j )
                {
                    int a = table[j], b = table[j + stride];
                    if ( a >= 0 && b >= 0 && a != b )
                        compatible = false;
                    if ( a >= 0 && !( seen[a] & 1 ) )
                        seen[a] |= 1, ++n0;
                    if ( b >= 0 && !( seen[b] & 2 ) )
                        seen[b] |= 2, ++n1;
                }
            if ( compatible )
            {
                Vec merged;
                merged.reserve( table.size() / 2 );
                for ( int j = 0; j < table.size(); ++j )
                    if ( !( j & stride ) )
                        merged.push_back( std::max( table[j], table[j + stride] ) );
                return build( merged, vars ^ ( 1u << k ) );
            }
            auto score = std::make_tuple( std::min( n0, n1 ) > 1, n0 + n1, std::abs( n0 - n1 ), k );
            if ( split < 0 || score < best )
                best = score, split = k, bit = stride;
        }
        assert( split >= 0 );
        Vec cof[2];
        for ( auto & c : cof )
            c.reserve( table.size() / 2 );
        for ( int j = 0; j < table.size(); ++j )
            cof[( j & bit ) != 0].push_back( table[j] );
        vars ^= 1u << split;
        int hi = build( cof[1], vars );
        int lo = build( cof[0], vars );
        return hi < 0 || lo < 0 ? -1 : add( ~split, hi, lo );
    }

    // Mark reachable steps and count data MUXes. The address logic of
    // Boolean subgraphs is shared by structural hashing across lanes.
    int cost( int root ) const
    {
        Vec live( nData + 2 + nodes.size() );
        live[root] = 1;
        int n = 0;
        for ( int i = (int)nodes.size() - 1; i >= 0; --i )
        {
            if ( !live[nData + 2 + i] )
                continue;
            const Mux & m = nodes[i];
            if ( m.sel >= 0 )
                live[m.sel] = 1;
            live[m.hi] = live[m.lo] = 1;
        }
        for ( int i = 0; i < nData; ++i )
            live[i] *= 2;
        for ( int i = 0; i < nodes.size(); ++i )
        {
            int & flag = live[nData + 2 + i];
            if ( flag && ( live[nodes[i].hi] == 2 || live[nodes[i].lo] == 2 ) )
                flag = 2, ++n;
        }
        return n;
    }

    // Discard unused steps of either candidate. Emit in dependency order
    // so a rejected candidate cannot affect the AIG's object order.
    int emit( int id, Plan & plan, Vec & ids ) const
    {
        if ( id < nData + 2 )
            return id;
        if ( ids[id] >= 0 )
            return ids[id];
        const Mux & m = nodes[id - nData - 2];
        int sel = emit( m.sel, plan, ids );
        int hi = emit( m.hi, plan, ids );
        int lo = emit( m.lo, plan, ids );
        ids[id] = nData + 2 + (int)plan.nodes.size();
        plan.nodes.push_back( { sel, hi, lo } );
        return ids[id];
    }

  public:
    Diagram( int nTerms, int nMuxes ) : nData( nTerms ), seen( nTerms + 2 ), limit( 8 * nMuxes + 64 ) {}

    bool derive( Plan & plan, const Vec & table, int maxCost )
    {
        unsigned vars = (unsigned)table.size() - 1;
        int root = build( table, vars );
        if ( root < 0 )
            return false;
        int n = cost( root );
        if ( nData >= 3 && n > 1 )
        {
            Vec freq( nData );
            for ( int v : table )
                ++freq[v];
            int t = std::max_element( freq.begin(), freq.end() ) - freq.begin();
            if ( freq[t] >= 2 )
            {
                Vec cond = table, rest = table;
                for ( int & v : cond )
                    v = nData + ( v == t );
                for ( int & v : rest )
                    if ( v == t )
                        v = -1;
                int c = build( cond, vars );
                int r = build( rest, vars );
                if ( c >= 0 && r >= 0 )
                {
                    int alt = add( c, t, r );
                    int nAlt = cost( alt );
                    if ( nAlt < n )
                        root = alt, n = nAlt;
                }
            }
        }
        if ( n > maxCost )
            return false;
        Vec ids( nData + 2 + nodes.size(), -1 );
        plan.root = emit( root, plan, ids );
        return true;
    }
};

/**Function*************************************************************

  Synopsis    [Collects bounded address literals from an AND cone.]

  Description [Expand only positive AND edges. If a cone is too large, its original
  output is an exact (opaque) address input.]

***********************************************************************/
static Vec CubeLeaves( Gia_Man_t * p, int lit )
{
    Vec stack{ lit }, leaves;
    int visits = 0;
    while ( !stack.empty() )
    {
        if ( ++visits > 256 )
            return { lit };
        int x = stack.back();
        stack.pop_back();
        Gia_Obj_t * obj = Gia_ManObj( p, x >> 1 );
        if ( ( x & 1 ) || !Gia_ObjIsAnd( obj ) )
            leaves.push_back( x );
        else
        {
            stack.push_back( Gia_ObjFaninLit0( obj, x >> 1 ) );
            stack.push_back( Gia_ObjFaninLit1( obj, x >> 1 ) );
        }
    }
    std::sort( leaves.begin(), leaves.end() );
    leaves.erase( std::unique( leaves.begin(), leaves.end() ), leaves.end() );
    return leaves.size() <= 48 ? leaves : Vec{ lit };
}

/**Function*************************************************************

  Synopsis    [Derives a shared address plan for a group of MUX trees.]

  Description [A tree points to internal nodes by index and to data terminal t by ~t.
  Compute the exact winner for each address, including overlapping selects,
  uncovered addresses, repeated data, and complemented internal edges.]

***********************************************************************/
static bool Decode( Gia_Man_t * p, const std::vector<Mux> & tree, int nData, int nVars, long long & budget,
                    Plan & plan )
{
    std::map<int, Vec> cubes;
    for ( const Mux & m : tree )
        cubes.emplace( m.sel & ~1, Vec() );
    Vec common;
    bool first = true;
    for ( auto & entry : cubes )
    {
        Vec & leaves = entry.second;
        leaves = CubeLeaves( p, entry.first );
        if ( first && cubes.size() > 1 )
            common = leaves;
        else if ( !common.empty() )
        {
            Vec both;
            std::set_intersection( common.begin(), common.end(), leaves.begin(), leaves.end(),
                                   std::back_inserter( both ) );
            common.swap( both );
        }
        first = false;
    }
    Vec inputs;
    for ( const auto & entry : cubes )
        for ( int lit : entry.second )
            if ( !std::binary_search( common.begin(), common.end(), lit ) )
                inputs.push_back( lit & ~1 );
    std::sort( inputs.begin(), inputs.end() );
    inputs.erase( std::unique( inputs.begin(), inputs.end() ), inputs.end() );
    bool opaque = inputs.size() + !common.empty() > nVars;
    if ( opaque )
    {
        if ( cubes.size() > nVars || ( nData > tree.size() && cubes.size() == tree.size() ) )
            return false;
        inputs.clear();
        common.clear();
        for ( auto & entry : cubes )
            entry.second = { entry.first }, inputs.push_back( entry.first );
    }
    int n = (int)inputs.size() + !common.empty();
    int size = 1 << n;
    // Charge for evaluation and the cofactor scans. Neither table size
    // nor a profusion of unrelated templates may give unbounded work.
    long long work = (long long)size * ( tree.size() + n * n + 1 );
    if ( work > budget )
        return false;
    budget -= work;

    struct Cube
    {
        int mask, bits;
    };
    std::vector<Cube> tests;
    for ( const Mux & node : tree )
    {
        int mask = common.empty() ? 0 : 1 << inputs.size(), bits = mask;
        for ( int lit : cubes.at( node.sel & ~1 ) )
        {
            if ( std::binary_search( common.begin(), common.end(), lit ) )
                continue;
            int bit = 1 << ( std::lower_bound( inputs.begin(), inputs.end(), lit & ~1 ) - inputs.begin() );
            if ( ( mask & bit ) && bool( bits & bit ) == bool( lit & 1 ) )
            {
                bits = -1; // inconsistent cube is always false
                break;
            }
            mask |= bit;
            if ( !( lit & 1 ) )
                bits |= bit;
        }
        tests.push_back( { mask, bits } );
    }
    Vec table( size );
    for ( int a = 0; a < size; ++a )
    {
        int j = 0;
        while ( j >= 0 )
        {
            const Mux & m = tree[j];
            bool on = ( a & tests[j].mask ) == tests[j].bits;
            j = ( on ^ ( m.sel & 1 ) ) ? m.hi : m.lo;
        }
        table[a] = ~j;
    }
    int old = (int)tree.size();
    if ( !Diagram( nData, old ).derive( plan, table, opaque ? old - 1 : old + old / 10 + 1 ) )
        return false;
    plan.inputs.swap( inputs );
    plan.enable.swap( common );
    return true;
}

class Forest
{
    Gia_Man_t * p;
    Vec refs;
    std::vector<unsigned char> isMux, hasParent;

    bool child( int lit ) const
    {
        return isMux[lit >> 1] && refs[lit >> 1] == 1;
    }

  public:
    Vec roots;

    explicit Forest( Gia_Man_t * p )
        : p( p ), refs( Gia_ManObjNum( p ) ), isMux( Gia_ManObjNum( p ) ), hasParent( Gia_ManObjNum( p ) )
    {
        Gia_Obj_t * obj;
        int i;
        Gia_ManForEachAnd( p, obj, i )
        {
            ++refs[Gia_ObjFaninId0( obj, i )];
            ++refs[Gia_ObjFaninId1( obj, i )];
            if ( !Gia_ObjIsMuxType( obj ) )
                continue;
            Mux m = Read( p, 2 * i );
            isMux[i] = ( m.hi ^ m.lo ) != 1; // skip XORs
        }
        Gia_ManForEachCo( p, obj, i )
            ++refs[Gia_ObjFaninId0p( p, obj )];
        Gia_ManForEachAndReverse( p, obj, i )
            if ( isMux[i] )
            {
                Mux m = Read( p, 2 * i );
                if ( !child( m.hi ) && !child( m.lo ) )
                    continue;
                if ( !hasParent[i] )
                    roots.push_back( i );
                if ( child( m.hi ) )
                    hasParent[m.hi >> 1] = 1;
                if ( child( m.lo ) )
                    hasParent[m.lo >> 1] = 1;
            }
        std::reverse( roots.begin(), roots.end() );
    }

    // A preorder key includes the signed selects and repeated-terminal
    // pattern. Data from different lanes never enters a shared template.
    bool collect( int root, std::vector<Mux> & tree, Vec & key, Vec & data, int & visits ) const
    {
        struct Edge
        {
            int lit, parent;
            bool high;
        };
        std::vector<Edge> stack{ { 2 * root, -1, false } };
        std::map<int, int> terms;
        while ( !stack.empty() )
        {
            Edge edge = stack.back();
            stack.pop_back();
            int ref;
            if ( edge.parent == -1 || child( edge.lit ) )
            {
                if ( tree.size() >= 4096 || !visits )
                    return false;
                --visits;
                ref = (int)tree.size();
                Mux m = Read( p, edge.lit );
                // Visit the higher-numbered product first, matching the
                // AIGER order used to break ties between frequent data.
                Gia_Obj_t * prod = Gia_ObjFanin1( Gia_ManObj( p, edge.lit >> 1 ) );
                if ( Gia_ObjFaninLit0p( p, prod ) == ( m.sel ^ 1 ) ||
                     Gia_ObjFaninLit1p( p, prod ) == ( m.sel ^ 1 ) )
                    std::swap( m.hi, m.lo ), m.sel ^= 1;
                key.push_back( m.sel );
                tree.push_back( m );
                stack.push_back( { m.lo, ref, false } );
                stack.push_back( { m.hi, ref, true } );
            }
            else
            {
                auto entry = terms.emplace( edge.lit, (int)data.size() );
                if ( entry.second )
                    data.push_back( edge.lit );
                ref = ~entry.first->second;
                key.push_back( ref );
            }
            if ( edge.parent != -1 )
                ( edge.high ? tree[edge.parent].hi : tree[edge.parent].lo ) = ref;
        }
        return true;
    }

    bool chain( int root, Vec & key, Vec & data, int & visits ) const
    {
        int lit = 2 * root;
        while ( true )
        {
            if ( !visits )
                return false;
            --visits;
            Mux m = Read( p, lit );
            if ( child( m.hi ) && child( m.lo ) )
                return false;
            if ( child( m.hi ) )
                std::swap( m.hi, m.lo ), m.sel ^= 1;
            key.push_back( m.sel );
            data.push_back( m.hi );
            lit = m.lo;
            if ( !child( lit ) )
                break;
        }
        data.push_back( lit );
        return key.size() >= 3;
    }
};

/**Function*************************************************************

  Synopsis    [Translates a data literal while preserving its phase.]

***********************************************************************/
static int CopyLit( const Vec & copy, int lit )
{
    assert( copy[lit >> 1] >= 0 );
    return copy[lit >> 1] ^ ( lit & 1 );
}

/**Function*************************************************************

  Synopsis    [Instantiates a decoded address plan for one data lane.]

***********************************************************************/
static int AddressTree( Gia_Man_t * p, const Job & job, const Vec & copy )
{
    const Plan & plan = *job.plan;
    Vec args, values;
    for ( int lit : plan.inputs )
        args.push_back( CopyLit( copy, lit ) );
    if ( !plan.enable.empty() )
    {
        int enable = 1;
        for ( int lit : plan.enable )
            enable = Gia_ManHashAnd( p, enable, CopyLit( copy, lit ) );
        args.push_back( enable );
    }
    values.reserve( job.data.size() + 2 + plan.nodes.size() );
    for ( int lit : job.data )
        values.push_back( CopyLit( copy, lit ) );
    values.push_back( 0 );
    values.push_back( 1 );
    for ( const Mux & m : plan.nodes )
    {
        int sel = m.sel < 0 ? args[~m.sel] : values[m.sel];
        values.push_back( MakeMux( p, sel, values[m.hi], values[m.lo] ) );
    }
    return values[plan.root];
}

/**Function*************************************************************

  Synopsis    [Builds a priority tree with an explicit default input.]

  Description [Reduce four adjacent (valid, data) pairs to one. If no request is
  active, the data is immaterial and valid is false. The last entry is
  the original default and always valid. No one-hot assumption is made.]

***********************************************************************/
static int PriorityTree( Gia_Man_t * p, const Job & job, const Vec & copy )
{
    struct Pair
    {
        int valid, data;
    };
    std::vector<Pair> seq;
    const Vec & controls = job.plan->inputs;
    for ( int i = 0; i < controls.size(); ++i )
    {
        int valid = CopyLit( copy, controls[i] );
        int data = CopyLit( copy, job.data[i] );
        if ( !seq.empty() && seq.back().data == data )
            seq.back().valid = Gia_ManHashOr( p, seq.back().valid, valid );
        else
            seq.push_back( { valid, data } );
    }
    seq.push_back( { 1, CopyLit( copy, job.data.back() ) } );
    while ( seq.size() >= 4 )
    {
        int i = 0, n = 0;
        for ( ; i + 4 <= seq.size(); i += 4 )
        {
            Pair a = seq[i], b = seq[i + 1], c = seq[i + 2], d = seq[i + 3];
            int hi = Gia_ManHashAnd( p, a.valid ^ 1, b.valid ^ 1 );
            int lo = Gia_ManHashAnd( p, a.valid ^ 1, Gia_ManHashOr( p, b.valid, c.valid ^ 1 ) );
            int x = MakeMux( p, lo, d.data, c.data );
            int y = MakeMux( p, lo, b.data, a.data );
            int value = MakeMux( p, hi, x, y );
            int valid = Gia_ManHashOr( p, hi ^ 1, Gia_ManHashOr( p, c.valid, d.valid ) );
            seq[n++] = { valid, value };
        }
        for ( ; i < seq.size(); ++i )
            seq[n++] = seq[i];
        seq.resize( n );
    }
    int value = seq.back().data;
    for ( int i = (int)seq.size() - 2; i >= 0; --i )
        value = MakeMux( p, seq[i].valid, seq[i].data, value );
    return value;
}

/**Function*************************************************************

  Synopsis    [Removes unused logic after a MUX rewrite.]

***********************************************************************/
static Gia_Man_t * Cleanup( Gia_Man_t * q )
{
    Gia_Obj_t * obj;
    int i;
    // Iterative cleanup also handles deep original chains.
    Gia_ManForEachAnd( q, obj, i )
        obj->fMark0 = 1;
    Gia_ManForEachCo( q, obj, i )
        Gia_ObjFanin0( obj )->fMark0 = 0;
    int unused = 0;
    Gia_ManForEachAndReverse( q, obj, i )
    {
        if ( obj->fMark0 )
            ++unused;
        else
            Gia_ObjFanin0( obj )->fMark0 = Gia_ObjFanin1( obj )->fMark0 = 0;
    }
    if ( unused )
    {
        Gia_Man_t * clean = Gia_ManDupMarked( q );
        Gia_ManStop( q );
        q = clean;
    }
    return q;
}

// Find recodings on the original AIG. The replacement roots are ordinary
// AND/inverter logic. Every mapper sees the same control and data sharing.
struct SharedLogic
{
    int width, maxVars;
    SharedLogic( int w, int k ) : width( w ), maxVars( std::min( k, 10 ) ) {}
    struct Mux
    {
        int s, a, b;
    };
    struct Group
    {
        Vec roots, inputs, table, codes;
    };
    std::vector<Mux> mux;
    std::map<Vec, Group> groups;
    Vec vars;
    int steps = 0;
    bool scan( int id, Vec & inputs, int depth )
    {
        auto & m = mux[id];
        if ( !m.s )
        {
            inputs.push_back( id );
            return true;
        }
        if ( depth >= 12 || inputs.size() > 1024 || ++steps > 4096 )
            return false;
        if ( std::find( vars.begin(), vars.end(), m.s ) == vars.end() )
        {
            if ( vars.size() >= maxVars )
                return false;
            vars.push_back( m.s );
        }
        return scan( m.a >> 1, inputs, depth + 1 ) && scan( m.b >> 1, inputs, depth + 1 );
    }
    void fill( int lit, int fixed, int index, int * data )
    {
        auto m = mux[lit >> 1];
        if ( !m.s )
        {
            int left = ( ( 1 << (int)vars.size() ) - 1 ) ^ fixed;
            for ( int x = left;; x = ( x - 1 ) & left )
            {
                data[index | x] = lit;
                if ( !x )
                    break;
            }
            return;
        }
        int bit = 1 << ( std::find( vars.begin(), vars.end(), m.s ) - vars.begin() );
        if ( !( fixed & bit ) || ( index & bit ) )
            fill( m.a ^ ( lit & 1 ), fixed | bit, index | bit, data );
        if ( !( index & bit ) )
            fill( m.b ^ ( lit & 1 ), fixed | bit, index, data );
    }
    // Match a conjunction of terms !(prefix & a & b). An extra bit
    // extends the prefix by (a XOR b). Check the exact signed literals
    // at each step. The negation of the conjunction is then the ripple
    // recurrence (a & b) | ((a XOR b) & carry), taken in reverse order.
    struct Cmp
    {
        int root;
        Vec pins;
    };
    std::vector<Cmp> cmp;
    void compare( Gia_Man_t * g, int verbose )
    {
        auto pair = [&]( int lit, int & a, int & b )
        {
            Gia_Obj_t * o = Gia_ManObj( g, lit >> 1 );
            if ( lit & 1 || !Gia_ObjIsAnd( o ) )
                return false;
            a = Gia_ObjFaninLit0p( g, o );
            b = Gia_ObjFaninLit1p( g, o );
            return true;
        };
        auto same = [&]( int x, int a, int b )
        {
            Gia_Obj_t *u, *v, *o = Gia_ManObj( g, x >> 1 );
            if ( !Gia_ObjIsAnd( o ) || !Gia_ObjRecognizeExor( o, &u, &v ) )
                return false;
            int i = Gia_ObjId( g, Gia_Regular( u ) ), j = Gia_ObjId( g, Gia_Regular( v ) );
            if ( ( ( a ^ b ^ x ) & 1 ) ^ Gia_IsComplement( u ) ^ Gia_IsComplement( v ) )
                return false;
            return ( i == ( a >> 1 ) && j == ( b >> 1 ) ) || ( i == ( b >> 1 ) && j == ( a >> 1 ) );
        };
        struct Step
        {
            int prev, mask, a, b, n;
        };
        std::vector<Step> match( mux.size() );
        std::vector<char> used( mux.size() );
        int i, total = 0;
        Gia_Obj_t * o;
        Gia_ManForEachAnd( g, o, i )
        {
            int y = Gia_ObjFaninLit0( o, i ), z = Gia_ObjFaninLit1( o, i );
            for ( int dir = 0; dir < 2 && !match[i].n; dir++, std::swap( y, z ) )
            {
                int m, t;
                if ( !pair( z ^ 1, m, t ) )
                    continue;
                for ( int k = 0; k < 2; k++, std::swap( m, t ) )
                {
                    int a, b;
                    if ( !pair( t, a, b ) )
                        continue;
                    int u = y >> 1, l, r;
                    Step p = match[u];
                    if ( !( y & 1 ) && p.n && pair( m, l, r ) &&
                         ( ( l == p.mask && same( r, p.a, p.b ) ) || ( r == p.mask && same( l, p.a, p.b ) ) ) )
                    {
                        match[i] = { u, m, a, b, p.n + 1 };
                        used[u] = 1;
                        break;
                    }
                    if ( pair( y ^ 1, l, r ) && same( m, l, r ) )
                    {
                        match[i] = { -y, m, a, b, 2 };
                        break;
                    }
                }
            }
        }
        for ( i = 0; i < (int)match.size(); i++ )
            if ( !used[i] && match[i].n >= 5 )
            {
                // Several words can share a prefix. Bound the total work
                // even on a DAG with many overlapping comparisons.
                if ( total + match[i].n > Gia_ManAndNum( g ) )
                    break;
                Cmp d;
                d.root = i;
                int x = i;
                while ( x > 0 )
                {
                    auto & s = match[x];
                    d.pins.push_back( s.a );
                    d.pins.push_back( s.b );
                    x = s.prev;
                }
                int a, b;
                if ( !pair( ( -x ) ^ 1, a, b ) )
                    continue;
                d.pins.push_back( a );
                d.pins.push_back( b );
                total += d.pins.size() / 2;
                cmp.push_back( std::move( d ) );
            }
        if ( verbose && total )
            Abc_Print( 1, "&muxprep: comparisons = %d words, %d bits.\n", (int)cmp.size(), total );
    }
    struct Chain
    {
        Vec roots, table;
    };
    std::map<Vec, Chain> chains;
    void findChains( Gia_Man_t * g, const Vec & sel, const std::vector<unsigned char> & used, int verbose )
    {
        int i;
        Gia_Obj_t * o;
        // A tap at an intermediate MUX keeps the old suffix live.
        // Count ordinary AND fanouts as well as every output pin.
        Vec lengths( mux.size() ), refs( mux.size() );
        Gia_ManForEachAnd( g, o, i )
        {
            ++refs[Gia_ObjFaninId0( o, i )];
            ++refs[Gia_ObjFaninId1( o, i )];
        }
        Gia_ManForEachCo( g, o, i )
            ++refs[Gia_ObjFaninId0p( g, o )];
        auto length = [&]( int lit )
        {
            return refs[lit >> 1] == 1 ? lengths[lit >> 1] : 0;
        };
        for ( i = 1; i < mux.size(); i++ )
            if ( mux[i].s && sel[mux[i].s >> 1] >= std::min( width, 6 ) )
                lengths[i] = 1 + std::max( length( mux[i].a ), length( mux[i].b ) );
        std::vector<unsigned char> fixed( mux.size() );
        for ( auto & group : groups )
            for ( int x : group.second.roots )
                fixed[x] = 1;
        for ( auto & d : cmp )
            fixed[d.root] = 1;
        int budget = Gia_ManAndNum( g );
        Vec ctrl, data;
        Gia_ManForEachAnd( g, o, i )
            if ( !used[i] && !fixed[i] && lengths[i] >= 8 )
            {
                int l = 2 * i;
                if ( ( budget -= std::min( lengths[i], 1024 ) ) < 0 )
                    break;
                ctrl.clear();
                data.clear();
                while ( lengths[l >> 1] && ctrl.size() < 1024 )
                {
                    Mux m = mux[l >> 1];
                    int a = m.a ^ ( l & 1 ), b = m.b ^ ( l & 1 ), s = m.s;
                    if ( length( a ) && length( b ) )
                        break;
                    if ( length( a ) > length( b ) )
                    {
                        s ^= 1;
                        std::swap( a, b );
                    }
                    ctrl.push_back( s );
                    data.push_back( a );
                    l = b;
                    if ( !length( l ) )
                        break;
                }
                if ( ctrl.size() < 8 )
                    continue;
                data.push_back( l );
                auto & c = chains[ctrl];
                c.roots.push_back( i );
                c.table.insert( c.table.end(), data.begin(), data.end() );
            }
        int n = 0, m = 0, u = 0;
        for ( auto & d : chains )
        {
            Chain & a = d.second;
            // Share controls across lanes, as in the first priority pass.
            if ( a.roots.size() < width )
            {
                a.roots.clear();
                continue;
            }
            n += a.roots.size();
            m += a.table.size();
            u++;
        }
        if ( verbose && n )
            Abc_Print( 1, "&muxprep: priority chains = %d, %d entries over %d groups.\n", n, m, u );
    }
    // A bounded enumeration of selector assignments gives every data
    // literal on a cut. A shared selector only appears once, even when
    // reached from different branches of the MUX tree.
    void collect( Gia_Man_t * g, int modes, int verbose )
    {
        int n = Gia_ManObjNum( g ), i, total = 0;
        long long slots = 0;
        Gia_Obj_t * o;
        mux.resize( n );
        std::vector<unsigned char> used( n );
        Vec sizes( n ), sel( n );
        Gia_ManForEachAnd( g, o, i )
            if ( Gia_ObjIsMuxType( o ) )
            {
                int a, b, s = Gia_ObjRecognizeMuxLits( g, o, &a, &b );
                if ( ( a >> 1 ) == ( b >> 1 ) )
                    continue;
                mux[i] = { s, a, b };
                sel[s >> 1]++;
                used[a >> 1] = used[b >> 1] = 1;
                sizes[i] = std::min( 2048, 1 + sizes[a >> 1] + sizes[b >> 1] );
            }
        Vec inputs;
        Vec roots;
        Gia_ManForEachAnd( g, o, i )
            if ( !used[i] && sizes[i] >= 10 && sizes[i] <= 1024 )
            {
                int v = i;
                while ( sizes[v] >= 10 )
                {
                    int a = mux[v].a >> 1, b = mux[v].b >> 1;
                    if ( sizes[a] < sizes[b] )
                        std::swap( a, b );
                    if ( sizes[b] || sizes[a] < 10 || sel[mux[v].s >> 1] * 2 >= sel[mux[a].s >> 1] )
                        break;
                    v = a;
                }
                roots.push_back( v );
            }
        std::sort( roots.begin(), roots.end() );
        roots.erase( std::unique( roots.begin(), roots.end() ), roots.end() );
        if ( modes & GIA_PREP_WINDOWS )
            for ( int i : roots )
            {
                vars.clear();
                inputs.clear();
                steps = 0;
                if ( !scan( i, inputs, 0 ) || vars.size() < 4 || ( 1 << vars.size() ) > 4 * sizes[i] )
                    continue;
                if ( ( slots += 1 << vars.size() ) > 16LL * Gia_ManAndNum( g ) )
                    break;
                std::sort( vars.begin(), vars.end() );
                auto & b = groups[vars];
                b.roots.push_back( i );
                b.inputs.insert( b.inputs.end(), inputs.begin(), inputs.end() );
            }
        for ( auto & r : groups )
        {
            Group & b = r.second;
            vars = r.first;
            if ( b.roots.size() < width )
            {
                b = Group{};
                continue;
            }
            std::unordered_set<int> uni( b.inputs.begin(), b.inputs.end() );
            if ( uni.size() * 2 > b.inputs.size() )
            {
                b = Group{};
                continue;
            }
            b.table.resize( b.roots.size() << vars.size() );
            int offset = 0;
            for ( int x : b.roots )
            {
                fill( 2 * x, 0, 0, b.table.data() + offset );
                offset += 1 << vars.size();
            }
            Vec reordered;
            if ( !window( b, vars.size(), reordered, b.codes ) )
            {
                b = Group{};
                continue;
            }
            b.table.swap( reordered );
            total += b.roots.size();
        }
        if ( verbose && total )
            Abc_Print( 1, "&muxprep: shared windows = %d outputs.\n", total );
        if ( modes & GIA_PREP_COMPARE )
            compare( g, verbose );
        if ( modes & GIA_PREP_CHAINS )
            findChains( g, sel, used, verbose );
    }
    // Infer an address order from two overlapping lanes. Only the
    // ordering is heuristic. All merged columns must be identical
    // (including phase) in every lane. Recheck encode/decode for
    // every address, including an optional default/hold column.
    bool window( Group & b, int bits, Vec & newTable, Vec & codes )
    {
        int m = 1 << bits;
        std::unordered_map<int, int> idx;
        Vec count( m ), column( m ), rep;
        for ( int x = 0; x < m; x++ )
        {
            auto z = idx.emplace( b.table[x] >> 1, idx.size() );
            int i = column[x] = z.first->second;
            if ( !count[i]++ )
                rep.push_back( x );
        }
        int n = idx.size();
        if ( n < 9 )
            return false;
        int hold = std::max_element( count.begin(), count.end() ) - count.begin();
        if ( count[hold] >= m / 2 )
            n--;
        else
            hold = -1;
        Vec next( n + 1 ), prev( n + 1 ), seq;
        Vec visited( n + 1 );
        int len = 0;
        for ( int r = 1; r < std::min( 2048, (int)b.roots.size() ); r++ )
        {
            std::fill( next.begin(), next.end(), -1 );
            std::fill( prev.begin(), prev.end(), -1 );
            int links = 0;
            for ( int j = 0; j < (int)rep.size(); j++ )
                if ( j != hold )
                {
                    auto it = idx.find( b.table[m * r + rep[j]] >> 1 );
                    if ( it == idx.end() || it->second == hold )
                        continue;
                    int i = it->second;
                    if ( prev[i] >= 0 )
                        break;
                    next[j] = i;
                    prev[i] = j;
                    links++;
                }
            if ( links < n - 1 )
                continue;
            int first = 0;
            if ( links == n )
            {
                if ( hold == 0 )
                    first++;
            }
            else
                for ( int j = 0; j < (int)rep.size(); j++ )
                    if ( j != hold && prev[j] < 0 )
                        first = j;
            seq.clear();
            for ( int k = first; k >= 0 && visited[k] != r; k = next[k] )
            {
                visited[k] = r;
                seq.push_back( k );
            }
            if ( seq.size() == n && ( next[seq.back()] == first || next[seq.back()] < 0 ) )
            {
                len = n;
                break;
            }
        }
        if ( !len )
            return false;
        if ( hold >= 0 )
            seq.push_back( hold );
        for ( int r = 0; r < (int)b.roots.size(); r++ )
            for ( int x = 0; x < m; x++ )
                if ( b.table[m * r + x] != b.table[m * r + rep[column[x]]] )
                    return false;
        // Choose strides for successive 4:1 stages. Allow the last
        // interval to overlap its neighbor instead of padding with
        // dummy data. This preserves reuse for non-power-of-four widths.
        Vec weight;
        for ( int t = n; t > 1; t = ( t + 3 ) / 4 )
            weight.push_back( ( t + 3 ) / 4 );
        int span = 1 << ( 2 * weight.size() + ( hold >= 0 ) );
        if ( span > 4 * m )
            return false;
        codes.assign( m, 0 );
        Vec encode( seq.size() ), decode( span );
        int step = 1, size = n;
        for ( int w : weight )
        {
            for ( int x = 0; x < n; x++ )
            {
                int y = x - decode[encode[seq[x]]];
                int i = std::min( 3, y / w );
                encode[seq[x]] += i * step;
            }
            for ( int i = 1; i < 4; i++ )
                for ( int j = 0; j < step; j++ )
                    decode[i * step + j] = decode[j] + std::min( i * w, size - w );
            size = w;
            step *= 4;
        }
        if ( hold >= 0 )
        {
            encode[hold] = step;
            for ( int j = step; j < span; j++ )
                decode[j] = n;
        }
        for ( int x = 0; x < m; x++ )
        {
            codes[x] = encode[column[x]];
            if ( seq[decode[codes[x]]] != column[x] )
                return false;
        }
        newTable.resize( (size_t)span * b.roots.size() );
        int j = 0;
        for ( int i = 0; i < b.roots.size(); i++ )
            for ( int c : decode )
                newTable[j++] = b.table[i * m + rep[seq[c]]];
        return true;
    }
    // An encoding bit is a Boolean function of the address alone.
    // Reuse the same address logic for every data lane.
    int controller( Gia_Man_t * q, const Vec & pins, const Vec & codes, int bit, int n, int offset )
    {
        if ( !n )
            return ( codes[offset] >> bit ) & 1;
        int lo = controller( q, pins, codes, bit, n - 1, offset );
        int hi = controller( q, pins, codes, bit, n - 1, offset + ( 1 << ( n - 1 ) ) );
        return MakeMux( q, pins[n - 1], hi, lo );
    }

    // Compose generate/propagate pairs as a balanced prefix. This avoids
    // turning long comparison words into serial carry chains. The first
    // pair in pins has the lowest priority. Neither input phase is implicit.
    int comparison( Gia_Man_t * q, const Vec & copy, const Vec & pins, bool ripple )
    {
        struct Term
        {
            int gen, prop;
        };
        std::vector<Term> terms;
        for ( int i = 0; i < pins.size(); i += 2 )
        {
            int a = CopyLit( copy, pins[i] ), b = CopyLit( copy, pins[i + 1] );
            // When both inputs are high, generate already dominates.
            // OR is therefore sufficient for propagate. Limit the serial
            // part to four steps, then combine groups logarithmically.
            int g = Gia_ManHashAnd( q, a, b );
            int p = i ? Gia_ManHashOr( q, a, b ) : 0;
            if ( !i || ( !ripple && i % 8 == 0 ) )
                terms.push_back( { g, p } );
            else
            {
                auto & lo = terms.back();
                lo.gen = Gia_ManHashOr( q, g, Gia_ManHashAnd( q, p, lo.gen ) );
                if ( !ripple )
                    lo.prop = Gia_ManHashAnd( q, p, lo.prop );
            }
        }
        for ( int n = terms.size(); n > 1; n = ( n + 1 ) / 2 )
        {
            for ( int i = 0; i + 1 < n; i += 2 )
            {
                auto lo = terms[i], hi = terms[i + 1];
                int g = Gia_ManHashOr( q, hi.gen, Gia_ManHashAnd( q, hi.prop, lo.gen ) );
                terms[i / 2] = { g, Gia_ManHashAnd( q, hi.prop, lo.prop ) };
            }
            if ( n & 1 )
                terms[n / 2] = terms[n - 1];
        }
        return terms[0].gen ^ 1;
    }

    // Build in original object order. All replacements refer only to
    // existing fanins. Other users of internal nodes keep their own cones.
    Vec limits;
    std::unordered_set<const void *> late;
    void computeLimits( Gia_Man_t * p, int bound )
    {
        Gia_Obj_t * o;
        int i;
        limits.assign( Gia_ManObjNum( p ), INT_MAX );
        Gia_ManForEachCo( p, o, i )
            limits[Gia_ObjFaninId0p( p, o )] = bound;
        Gia_ManForEachAndReverse( p, o, i )
            if ( limits[i] != INT_MAX )
            {
                int a = Gia_ObjFaninId0( o, i ), b = Gia_ObjFaninId1( o, i );
                limits[a] = std::min( limits[a], limits[i] - 1 );
                limits[b] = std::min( limits[b], limits[i] - 1 );
            }
    }
    Gia_Man_t * rebuild( Gia_Man_t * p, int modes, int form, int verbose )
    {
        struct Work
        {
            int kind, index;
            const Vec * controls;
            Group * window;
            Chain * chain;
        };
        std::map<int, Work> jobs;
        if ( modes & 1 )
            for ( auto & d : groups )
                for ( int i = 0; i < d.second.roots.size(); ++i )
                    jobs[d.second.roots[i]] = { 1, i, &d.first, &d.second, nullptr };
        if ( modes & 2 )
            for ( auto & d : chains )
                for ( int i = 0; i < d.second.roots.size(); ++i )
                    jobs[d.second.roots[i]] = { 2, i, &d.first, nullptr, &d.second };
        if ( modes & 4 )
            for ( int i = 0; i < cmp.size(); ++i )
                jobs[cmp[i].root] = { 4, i, nullptr, nullptr, nullptr };
        auto key = [&]( const Work & w ) -> const void *
        {
            if ( w.kind == 4 )
                return &cmp[w.index];
            return w.controls;
        };
        for ( auto j = jobs.begin(); j != jobs.end(); )
            if ( late.count( key( j->second ) ) )
                j = jobs.erase( j );
            else
                ++j;
        if ( jobs.empty() )
            return p;
        Vec copy( Gia_ManObjNum( p ), -1 );
        Gia_Man_t * q = Gia_ManStart( Gia_ManObjNum( p ) );
        Gia_ManHashStart( q );
        Gia_Obj_t * o;
        int i;
        copy[0] = 0;
        Gia_ManForEachCi( p, o, i )
            copy[Gia_ObjId( p, o )] = Gia_ManAppendCi( q );
        std::map<Group *, Vec> select;
        // Time each replacement using its actual hashed fanins. The
        // reverse bounds select the form locally. A separate check below
        // enforces depth across the complete graph, including boxes.
        Vec level( 1 + Gia_ManCiNum( q ) );
        auto depth = [&]( int lit )
        {
            for ( int k = level.size(); k < Gia_ManObjNum( q ); ++k )
            {
                Gia_Obj_t * a = Gia_ManObj( q, k );
                level.push_back( 1 + std::max( level[Gia_ObjFaninId0( a, k )], level[Gia_ObjFaninId1( a, k )] ) );
            }
            return level[lit >> 1];
        };
        int nRipple = 0, nBal = 0;
        auto next = jobs.begin();
        Gia_ManForEachAnd( p, o, i )
        {
            if ( next == jobs.end() || next->first != i )
            {
                copy[i] = Gia_ManHashAnd( q, CopyLit( copy, Gia_ObjFaninLit0( o, i ) ),
                                          CopyLit( copy, Gia_ObjFaninLit1( o, i ) ) );
                continue;
            }
            Work w = ( next++ )->second;
            if ( w.kind == 4 )
            {
                if ( form >= 0 )
                    copy[i] = comparison( q, copy, cmp[w.index].pins, true );
                if ( form < 0 || ( !form && depth( copy[i] ) > limits[i] ) )
                {
                    copy[i] = comparison( q, copy, cmp[w.index].pins, false );
                    ++nBal;
                }
                else
                    ++nRipple;
                continue;
            }
            if ( w.kind == 2 )
            {
                Plan plan;
                plan.inputs = *w.controls;
                int n = (int)plan.inputs.size() + 1;
                auto first = w.chain->table.begin() + n * w.index;
                Job job{ i, &plan, Vec( first, first + n ) };
                copy[i] = PriorityTree( q, job, copy );
                continue;
            }
            Group & b = *w.window;
            int n = b.table.size() / b.roots.size();
            Vec & signals = select[&b];
            if ( signals.empty() )
            {
                Vec pins;
                for ( int x : *w.controls )
                    pins.push_back( CopyLit( copy, x ) );
                for ( int j = 0; ( 1 << j ) < n; ++j )
                    signals.push_back( controller( q, pins, b.codes, j, pins.size(), 0 ) );
            }
            Vec row( n );
            for ( int j = 0; j < n; ++j )
                row[j] = CopyLit( copy, b.table[w.index * n + j] );
            for ( int x : signals )
            {
                for ( int j = 0; j < n; j += 2 )
                    row[j / 2] = MakeMux( q, x, row[j + 1], row[j] );
                n /= 2;
            }
            copy[i] = row[0];
        }
        for ( auto & job : jobs )
            if ( depth( copy[job.first] ) > limits[job.first] )
                late.insert( key( job.second ) );
        if ( verbose && ( nRipple || nBal ) )
            Abc_Print( 1, "&muxprep: %d ripple, %d balanced comparisons.\n", nRipple, nBal );
        Gia_ManForEachCo( p, o, i )
            Gia_ManAppendCo( q, CopyLit( copy, Gia_ObjFaninLit0p( p, o ) ) );
        Gia_ManHashStop( q );
        return Cleanup( q );
    }
};

/**Function*************************************************************

  Synopsis    [Rebuilds the live cones with the selected MUX replacements.]

  Description [Mark the fanins that the new cover actually needs. Rebuild in object
  order without using the source manager's scratch fields. In particular
  a rejected decoded trial leaves the original graph entirely unchanged.]

***********************************************************************/
static Gia_Man_t * Rebuild( Gia_Man_t * p, const std::vector<Job> & jobs, bool decode )
{
    Gia_Obj_t * obj;
    Vec copy( Gia_ManObjNum( p ), -1 );
    int i, j = (int)jobs.size() - 1;
    Gia_ManForEachCo( p, obj, i )
        copy[Gia_ObjFaninId0p( p, obj )] = 0;
    Gia_ManForEachAndReverse( p, obj, i )
    {
        const Job * job = j >= 0 && jobs[j].id == i ? &jobs[j--] : nullptr;
        if ( copy[i] < 0 )
            continue;
        if ( job )
        {
            for ( int lit : job->data )
                copy[lit >> 1] = 0;
            for ( int lit : job->plan->inputs )
                copy[lit >> 1] = 0;
            for ( int lit : job->plan->enable )
                copy[lit >> 1] = 0;
        }
        else
            copy[Gia_ObjFaninId0( obj, i )] = copy[Gia_ObjFaninId1( obj, i )] = 0;
    }
    Gia_Man_t * q = Gia_ManStart( Gia_ManObjNum( p ) );
    Gia_ManHashStart( q );
    copy[0] = 0;
    Gia_ManForEachCi( p, obj, i )
        copy[Gia_ObjId( p, obj )] = Gia_ManAppendCi( q );
    j = 0;
    Gia_ManForEachAnd( p, obj, i )
    {
        const Job * job = j < jobs.size() && jobs[j].id == i ? &jobs[j++] : nullptr;
        if ( copy[i] < 0 )
            continue;
        if ( job )
            copy[i] = decode ? AddressTree( q, *job, copy ) : PriorityTree( q, *job, copy );
        else
            copy[i] = Gia_ManHashAnd( q, CopyLit( copy, Gia_ObjFaninLit0( obj, i ) ),
                                      CopyLit( copy, Gia_ObjFaninLit1( obj, i ) ) );
    }
    Gia_ManForEachCo( p, obj, i )
        Gia_ManAppendCo( q, CopyLit( copy, Gia_ObjFaninLit0p( p, obj ) ) );
    Gia_ManHashStop( q );

    return Cleanup( q );
}

/**Function*************************************************************

  Synopsis    [Computes the maximum structural depth at combinational outputs.]

  Description [Only paths ending at a PO or a register input define the depth bound.
  Do not overwrite the original manager's timing or level information.]

***********************************************************************/
static int Depth( Gia_Man_t * p )
{
    Vec level( Gia_ManObjNum( p ), 0 );
    Gia_Obj_t * obj;
    int i, depth = 0;
    Gia_ManForEachAnd( p, obj, i )
        level[i] = 1 + std::max( level[Gia_ObjFaninId0( obj, i )], level[Gia_ObjFaninId1( obj, i )] );
    Gia_ManForEachCo( p, obj, i )
        depth = std::max( depth, level[Gia_ObjFaninId0p( p, obj )] );
    return depth;
}

/**Function*************************************************************

  Synopsis    [Computes depth through the box interface in dependency order.]

  Description [The local depth bound also covers the box inputs. Check the complete
  path through the timing boxes separately, using the same interface on
  the candidate. A newly introduced backwards reference is illegal even
  when it is logically redundant.]

***********************************************************************/
static int HierarchyDepth( Gia_Man_t * p, Gia_Man_t * pOrig )
{
    void * saved = p->pManTime;
    p->pManTime = pOrig->pManTime;
    Vec_Int_t * order = Gia_ManOrderWithBoxes( p );
    int depth = -1;
    if ( order )
    {
        Vec_IntFree( order );
        Vec_Int_t * levels = p->vLevels;
        int count = p->nLevels;
        p->vLevels = nullptr;
        p->nAnd2Delay = pOrig->nAnd2Delay;
        depth = Gia_ManLevelWithBoxes( p );
        Vec_IntFreeP( &p->vLevels );
        p->vLevels = levels;
        p->nLevels = count;
    }
    p->pManTime = saved;
    return depth;
}

/**Function*************************************************************

  Synopsis    [Checks the local and hierarchical depth bounds.]

***********************************************************************/
static bool WithinDepth( Gia_Man_t * p, Gia_Man_t * q, int verbose, int & maxDepth )
{
    bool accept = true;
    {
        if ( maxDepth < 0 )
            maxDepth = Depth( p );
        int depth = Depth( q );
        accept = depth <= maxDepth;
        if ( verbose )
            Abc_Print( 1, "&muxprep: levels = %d -> %d%s\n", maxDepth, depth,
                       accept ? "" : "  rejected by depth guard" );
    }
    if ( accept && Gia_ManBoxNum( p ) )
    {
        int before = HierarchyDepth( p, p );
        int after = HierarchyDepth( q, p );
        accept = before >= 0 && after >= 0 && after <= before;
        if ( verbose )
            Abc_Print( 1, "&muxprep: levels with boxes = %d -> %d%s\n", before, after,
                       accept ? "" : "  rejected by box depth guard" );
    }
    return accept;
}

/**Function*************************************************************

  Synopsis    [Evaluates one decoded or priority rewrite against the original AIG.]

***********************************************************************/
static Gia_Man_t * Try( Gia_Man_t * p, const Forest & forest, bool decode, int nVars, int nWidth, int nGain,
                        int verbose, int & maxDepth )
{
    std::map<Vec, Plan> plans;
    std::vector<Job> jobs;
    long long budget = 1LL << 31;
    // Shared product terms can make distinct roots revisit the same chains.
    int visits = Gia_ManAndNum( p );
    for ( int id : forest.roots )
    {
        if ( !visits )
            break;
        Vec key, data;
        std::vector<Mux> tree;
        if ( decode ? !forest.collect( id, tree, key, data, visits ) : !forest.chain( id, key, data, visits ) )
            continue;
        auto item = plans.try_emplace( std::move( key ) );
        Plan & plan = item.first->second;
        if ( item.second )
        {
            if ( decode )
                Decode( p, tree, (int)data.size(), nVars, budget, plan );
            else
                plan.inputs = item.first->first;
        }
        if ( decode && plan.root < 0 )
            continue;
        ++plan.lanes;
        jobs.push_back( { id, &plan, std::move( data ) } );
    }
    if ( !decode )
        jobs.erase( std::remove_if( jobs.begin(), jobs.end(),
                                    [nWidth]( const Job & j )
                                    {
                                        return j.plan->lanes < nWidth;
                                    } ),
                    jobs.end() );

    Gia_Man_t * q = jobs.empty() ? p : Rebuild( p, jobs, decode );
    bool accept = q != p && ( !decode || 100LL * Gia_ManAndNum( q ) <= ( 100LL - nGain ) * Gia_ManAndNum( p ) );
    if ( accept )
        accept = WithinDepth( p, q, verbose, maxDepth );
    if ( verbose )
    {
        int groups = 0;
        for ( const auto & item : plans )
            groups += item.second.lanes >= ( decode ? 1 : nWidth );
        Abc_Print( 1, "&muxprep: %s  groups = %d  trees = %d  skipped = %d  ANDs = %d -> %d  %s\n",
                   decode ? "decoded " : "priority", groups, (int)jobs.size(),
                   (int)( forest.roots.size() - jobs.size() ), Gia_ManAndNum( p ), Gia_ManAndNum( q ),
                   accept ? "accepted" : "skipped" );
    }
    if ( !accept )
    {
        if ( q != p )
            Gia_ManStop( q );
        return p;
    }
    q->pName = Abc_UtilStrsav( p->pName );
    q->pSpec = Abc_UtilStrsav( p->pSpec );
    Gie_ManDupMetadata( q, p );
    return q;
}

/**Function*************************************************************

  Synopsis    [Tries shared windows, priority controls and comparison rewrites.]

  Description [A timing failure of one kind of rewrite must not discard independent
  rewrites. Retry disjoint subsets in a fixed order on the same input.]

***********************************************************************/
static Gia_Man_t * Shared( Gia_Man_t * p, int vars, int width, int enabled, int form, int verbose )
{
    if ( Gia_ManAndNum( p ) < 16 || Gia_ManObjNum( p ) > INT_MAX / 64 )
        return p;
    SharedLogic logic( width, vars );
    logic.collect( p, enabled, verbose );
    int modes = logic.cmp.empty() ? 0 : 4, bound = -1;
    for ( auto & w : logic.groups )
        if ( !w.second.roots.empty() )
            modes |= 1;
    for ( auto & w : logic.chains )
        if ( !w.second.roots.empty() )
            modes |= 2;
    if ( !modes )
        return p;
    bound = Depth( p );
    logic.computeLimits( p, bound );
    for ( int mask : { 7, 3, 5, 6, 1, 2, 4 } )
    {
        if ( ( modes & mask ) != mask )
            continue;
        logic.late.clear();
        auto q = logic.rebuild( p, mask, form, verbose );
        if ( q == p )
            continue;
        bool accept = WithinDepth( p, q, verbose, bound );
        // If only some groups are late, try the other groups together.
        // A single retry bounds the cost independently of the group count.
        if ( !accept && !logic.late.empty() )
        {
            Gia_ManStop( q );
            if ( verbose )
                Abc_Print( 1, "&muxprep: excluding %d late groups.\n", (int)logic.late.size() );
            q = logic.rebuild( p, mask, form, verbose );
            accept = q != p && WithinDepth( p, q, verbose, bound );
        }
        // A tied rebuild with no depth benefit can oscillate on the
        // next call. Never pay additional ANDs for the shared encoding.
        if ( accept )
            accept = Gia_ManAndNum( q ) < Gia_ManAndNum( p ) ||
                     ( Gia_ManAndNum( q ) == Gia_ManAndNum( p ) && Depth( q ) < bound );
        if ( verbose )
            Abc_Print( 1, "&muxprep: shared logic (windows %d, priority %d, comparisons %d)  ANDs = %d -> %d  %s\n",
                       mask & 1, ( mask >> 1 ) & 1, mask >> 2, Gia_ManAndNum( p ), Gia_ManAndNum( q ),
                       accept ? "accepted" : "skipped" );
        if ( !accept )
        {
            if ( q != p )
                Gia_ManStop( q );
            continue;
        }
        q->pName = Abc_UtilStrsav( p->pName );
        q->pSpec = Abc_UtilStrsav( p->pSpec );
        Gie_ManDupMetadata( q, p );
        return q;
    }
    return p;
}
} // namespace MuxPrep

////////////////////////////////////////////////////////////////////////
///                     EXPORTED PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Restructures MUXes on an AIG or XAIG before technology mapping.]

  Description [Try address trees above a minimum whole-graph AND gain.
  Otherwise try the shared priority encoding on the original input.
  The caller owns the input and any distinct returned manager.]

***********************************************************************/
Gia_Man_t * Gia_ManMuxPrep( Gia_Man_t * p, int nVars, int nWidth, int nGain, int fDecode, int fPriority,
                            int Mask, int Compare, int fVerbose )
{
    if ( !p || nVars < 1 || nVars > 20 || nWidth < 1 || nGain < 0 || nGain > 100 || Gia_ManHasChoices( p ) ||
         ( p->pManTime && ( Gia_ManRegNum( p ) || !Gia_ManIsNormalized( p ) ) ) || Gia_ManBufNum( p ) ||
         Gia_ManMuxNum( p ) || Gia_ManXorNum( p ) || Gia_ManHasMapping( p ) || Gia_ManHasMapping2( p ) ||
         Gia_ManHasCellMapping( p ) )
        return nullptr;
    Gia_Man_t * q = p;
    {
        MuxPrep::Forest forest( p );
        int maxDepth = -1;
        if ( fDecode )
            q = MuxPrep::Try( p, forest, true, nVars, nWidth, nGain, fVerbose, maxDepth );
        if ( q == p && fPriority )
            q = MuxPrep::Try( p, forest, false, nVars, nWidth, nGain, fVerbose, maxDepth );
    }
    if ( fDecode && fPriority && Mask )
    {
        Gia_Man_t * r = MuxPrep::Shared( q, nVars, nWidth, Mask, Compare, fVerbose );
        if ( r != q && q != p )
            Gia_ManStop( q );
        q = r;
    }
    return q;
}

ABC_NAMESPACE_IMPL_END

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
