/**CFile****************************************************************

  FileName    [giaMulBox.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Multiplier and register white boxes for XAIG mapping.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 12, 2026.]

  Revision    [$Id: giaMulBox.cpp,v 1.00 2026/12/12 00:00:00 alanmi Exp $]

  Description [Copy the original implementation of each product into
  the holes AIG. Recognition chooses boundaries only. It never replaces
  the logic of a candidate by an assumed arithmetic function.]

***********************************************************************/

#if defined(_WIN32) && !defined(NOMINMAX)
#define NOMINMAX
#endif

#include <algorithm>
#include <climits>
#include <cstdio>
#include <map>
#include <random>
#include <set>
#include <tuple>
#include <utility>
#include "giaMulBox.h"
#include "misc/tim/tim.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

namespace GiaMulBox
{

using Vec = std::vector<int>;
using Products = std::vector<Product>;

////////////////////////////////////////////////////////////////////////
///                     INTERNAL PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Translates a source literal through the copy map.]

***********************************************************************/
static int Lit( const Vec & copy, int lit )
{
    assert( copy[lit >> 1] >= 0 );
    return copy[lit >> 1] ^ ( lit & 1 );
}

/**Function*************************************************************

  Synopsis    [Checks the partial products and identifies consecutive result bits.]

  Description [Require the complete array of distinct partial products and a unique
  observable result for each consecutive low bit. The ordinary multiplier
  finder may choose an internal signal with the same short signature.]

***********************************************************************/
static bool Unsigned( Gia_Man_t * g, Product & b )
{
    int m = b.left.size(), n = b.right.size();
    Vec side( Gia_ManObjNum( g ) ), scope, exits;
    for ( int x : b.left )
        side[x >> 1] = 1;
    for ( int x : b.right )
        side[x >> 1] = 2;
    std::set<std::pair<int, int>> pairs;
    Gia_Obj_t * obj;
    int i;
    Gia_ManForEachAnd( g, obj, i )
    {
        int a = Gia_ObjFaninId0( obj, i ), c = Gia_ObjFaninId1( obj, i );
        if ( side[i] || !side[a] || !side[c] )
            continue;
        if ( side[a] + side[c] == 3 && !Gia_ObjFaninC0( obj ) && !Gia_ObjFaninC1( obj ) )
            pairs.emplace( a, c );
        side[i] = 3;
        scope.push_back( i );
    }
    if ( (int)pairs.size() != m * n )
        return false;
    Vec used( side.size() );
    Gia_ManForEachAnd( g, obj, i )
        if ( side[i] != 3 )
            used[Gia_ObjFaninId0( obj, i )] = used[Gia_ObjFaninId1( obj, i )] = 1;
    Gia_ManForEachCo( g, obj, i )
        used[Gia_ObjFaninId0p( g, obj )] = 1;
    for ( int x : scope )
        if ( used[x] )
            exits.push_back( x );
    int w = exits.size();
    if ( w < m + n - 1 || w > m + n )
        return false;

    // Bit-parallel schoolbook reference, independent of machine word width.
    std::mt19937_64 random( 320144765 );
    std::vector<word> data( side.size() );
    for ( int batch = 0; batch < 16; ++batch )
    {
        for ( auto pins : { &b.left, &b.right } )
            for ( int x : *pins )
                data[x >> 1] = random();
        for ( int x : scope )
        {
            obj = Gia_ManObj( g, x );
            word a = data[Gia_ObjFaninId0( obj, x )], c = data[Gia_ObjFaninId1( obj, x )];
            data[x] = ( Gia_ObjFaninC0( obj ) ? ~a : a ) & ( Gia_ObjFaninC1( obj ) ? ~c : c );
        }
        std::vector<word> ref( m + n );
        for ( int j = 0; j < n; ++j )
        {
            word carry = 0;
            for ( int k = 0; k < m; ++k )
            {
                word x = data[b.left[k] >> 1] & data[b.right[j] >> 1], y = ref[j + k];
                ref[j + k] = x ^ y ^ carry;
                carry = ( x & y ) | ( ( x ^ y ) & carry );
            }
            ref[j + m] = carry;
        }
        for ( int j = 0; j < w; ++j )
        {
            if ( !batch )
            {
                int lit = -1;
                for ( int x : exits )
                    if ( data[x] == ref[j] || ~data[x] == ref[j] )
                    {
                        if ( lit != -1 )
                            return false;
                        lit = 2 * x + ( data[x] != ref[j] );
                    }
                if ( lit == -1 )
                    return false;
                b.outputs.push_back( lit );
            }
            int l = b.outputs[j];
            if ( ( ( l & 1 ) ? ~data[l >> 1] : data[l >> 1] ) != ref[j] )
                return false;
        }
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Adds unsigned products with matching output signatures.]

***********************************************************************/
static void FindUnsigned( Gia_Man_t * g, Products & blocks )
{
    ABC_FREE( g->pRefs );
    Vec_Wec_t * sets = Gia_ManMulFindAInputs2( g, 0 );
    Gia_ManCleanMark01( g );
    ABC_FREE( g->pRefs );
    for ( int i = 0; i < Vec_WecSize( sets ); i += 3 )
    {
        Vec_Int_t *a = Vec_WecEntry( sets, i ), *b = Vec_WecEntry( sets, i + 1 );
        if ( a->nSize < 4 || b->nSize < 4 || a->nSize > 256 || b->nSize > 256 )
            continue;
        Product t = {};
        int j, x;
        Vec_IntForEachEntry( a, x, j )
            t.left.push_back( 2 * x );
        Vec_IntForEachEntry( b, x, j )
            t.right.push_back( 2 * x );
        if ( Unsigned( g, t ) )
            blocks.push_back( std::move( t ) );
    }
    Vec_WecFree( sets );
}

/**Function*************************************************************

  Synopsis    [Orders product boxes by their dependencies and rejects cycles.]

  Description [A product can feed another product. An ordering by the first (or last)
  output ID is insufficient when the result bits have interleaved cones.]

***********************************************************************/
static bool Order( Gia_Man_t * g, Products & blocks )
{
    Vec owner( Gia_ManObjNum( g ), -1 ), mark( owner.size(), -1 ), stack;
    int count = blocks.size();
    std::vector<Vec> edges( count );
    Vec indegree( count ), ready;
    for ( int j = 0; j < count; ++j )
        for ( int l : blocks[j].outputs )
        {
            if ( owner[l >> 1] >= 0 || !Gia_ObjIsAnd( Gia_ManObj( g, l >> 1 ) ) )
                return false;
            owner[l >> 1] = j;
        }
    for ( int j = 0; j < count; ++j )
    {
        for ( auto pins : { &blocks[j].left, &blocks[j].right } )
            for ( int x : *pins )
                stack.push_back( x >> 1 );
        while ( !stack.empty() )
        {
            int x = stack.back();
            stack.pop_back();
            if ( mark[x] == j )
                continue;
            mark[x] = j;
            auto o = Gia_ManObj( g, x );
            if ( owner[x] >= 0 )
            {
                edges[owner[x]].push_back( j );
                ++indegree[j];
            }
            else if ( Gia_ObjIsAnd( o ) )
            {
                stack.push_back( Gia_ObjFaninId0( o, x ) );
                stack.push_back( Gia_ObjFaninId1( o, x ) );
            }
        }
        if ( !indegree[j] )
            ready.push_back( j );
    }
    for ( size_t i = 0; i < ready.size(); ++i )
        for ( int j : edges[ready[i]] )
            if ( !--indegree[j] )
                ready.push_back( j );
    if ( (int)ready.size() != count )
        return false;
    Products ordered;
    for ( int j : ready )
        ordered.push_back( std::move( blocks[j] ) );
    blocks.swap( ordered );
    return true;
}

/**Function*************************************************************

  Synopsis    [Copies the original box functions into the shared implementation AIG.]

  Description [All instances share the input variables of the holes AIG. Hashing also
  lets repeated implementations share their internal ANDs.]

***********************************************************************/
static Gia_Man_t * Holes( Gia_Man_t * g, const Products & blocks )
{
    int n = 1;
    for ( const auto & b : blocks )
        n = std::max( n, (int)( b.left.size() + b.right.size() ) );
    Gia_Man_t * h = Gia_ManStart( 1000 + Gia_ManRegNum( g ) );
    h->pName = Abc_UtilStrsav( "multipliers" );
    for ( int i = 0; i < n; ++i )
        Gia_ManAppendCi( h );
    Gia_ManHashAlloc( h );
    Vec copy( Gia_ManObjNum( g ), -1 ), roots;
    copy[0] = 0;
    for ( const auto & b : blocks )
    {
        int pin = 0;
        Vec stack, nodes;
        for ( auto pins : { &b.left, &b.right } )
            for ( int x : *pins )
                copy[x >> 1] = 2 * ( ++pin ) + ( x & 1 );
        for ( int x : b.outputs )
            stack.push_back( x >> 1 );
        while ( !stack.empty() )
        {
            int x = stack.back();
            stack.pop_back();
            if ( copy[x] != -1 )
                continue;
            auto obj = Gia_ManObj( g, x );
            if ( !Gia_ObjIsAnd( obj ) )
            {
                Gia_ManStop( h );
                return nullptr;
            }
            copy[x] = -2;
            nodes.push_back( x );
            stack.push_back( Gia_ObjFaninId0( obj, x ) );
            stack.push_back( Gia_ObjFaninId1( obj, x ) );
        }
        std::sort( nodes.begin(), nodes.end() );
        for ( int i : nodes )
        {
            auto obj = Gia_ManObj( g, i );
            copy[i] = Gia_ManHashAnd( h, Lit( copy, Gia_ObjFaninLit0( obj, i ) ),
                                      Lit( copy, Gia_ObjFaninLit1( obj, i ) ) );
        }
        for ( int x : b.outputs )
            roots.push_back( Lit( copy, x ) );
        for ( int i : nodes )
            copy[i] = -1;
        for ( auto pins : { &b.left, &b.right } )
            for ( int x : *pins )
                copy[x >> 1] = -1;
    }
    Gia_ManHashStop( h );
    for ( int x : roots )
        Gia_ManAppendCo( h, x );
    for ( int i = 0; i < Gia_ManRegNum( g ); ++i )
        Gia_ManAppendCo( h, 2 );
    return h;
}

// Register boxes implement D -> D. Q is a separate real CI, and the
// final register CO is driven directly by the box output (XAIG section 4).
struct Library
{
    using Key = std::tuple<bool, int, int, int>;
    std::map<Key, int> ids;
    std::vector<int> counts;
    int add( bool sign, int a, int b, int w )
    {
        auto result = ids.emplace( Key( sign, a, b, w ), (int)ids.size() + 1 );
        if ( result.second )
            counts.push_back( 0 );
        ++counts[result.first->second - 1];
        return result.first->second;
    }

    bool write( Tim_Man_t * tim, const char * file, int verbose )
    {
        FILE * out = fopen( file, "w" );
        if ( !out )
            return false;
        Vec_Ptr_t * tables = Vec_PtrStart( ids.size() + 1 );
        fprintf( out, "# XAIG white boxes. Unit timing arcs. Multiplier operands and outputs are LSB first.\n" );
        for ( const auto & entry : ids )
        {
            int a, b, w, id = entry.second;
            bool sign;
            std::tie( sign, a, b, w ) = entry.first;
            int n = a + b;
            char name[96];
            if ( b )
                snprintf( name, sizeof( name ), "%cmul_%dx%d_%d", sign ? 's' : 'u', a, b, w );
            else
                snprintf( name, sizeof( name ), "reg_d" );
            if ( verbose )
                Abc_Print( 1, "&mulbox: %s  instances = %d\n", name, counts[id - 1] );
            fprintf( out, "%s %d 1 %d %d\n", name, id, n, w );
            float * table = ABC_ALLOC( float, 3 + n * w );
            table[0] = id;
            table[1] = n;
            table[2] = w;
            // Conservative timing model. All pins are connected, including
            // any structural dependencies introduced by sign conversion.
            for ( int k = 0; k < n * w; ++k )
            {
                table[3 + k] = 1;
                fprintf( out, "1%c", ( k + 1 ) % n ? ' ' : '\n' );
            }
            Vec_PtrWriteEntry( tables, id, table );
        }
        Tim_ManSetDelayTables( tim, tables );
        bool ok = !ferror( out );
        return fclose( out ) == 0 && ok;
    }
};

/**Function*************************************************************

  Synopsis    [Builds the XAIG interface, box functions and unit-delay library.]

***********************************************************************/
static Gia_Man_t * Extract( Gia_Man_t * p, const Products & blocks, const char * file, int verbose )
{
    int regs = Gia_ManRegNum( p );
    size_t inputs = 0, outputs = 0;
    for ( const auto & b : blocks )
    {
        inputs += b.left.size() + b.right.size();
        outputs += b.outputs.size();
    }
    if ( Gia_ManObjNum( p ) + inputs + outputs + 2u * regs > INT_MAX / 2 )
        return nullptr;
    Gia_Man_t * holes = Holes( p, blocks );
    if ( !holes )
        return nullptr;
    int nCi = Gia_ManCiNum( p ), nCo = Gia_ManCoNum( p );
    Gia_Man_t * q = Gia_ManStart( Gia_ManObjNum( p ) + inputs + outputs + 2 * regs );
    q->pName = Abc_UtilStrsav( p->pName );
    q->pSpec = Abc_UtilStrsav( p->pSpec );
    q->pAigExtra = holes;
    auto tim = Tim_ManStart( nCi + outputs + regs, nCo + inputs + regs );
    q->pManTime = tim;
    Library lib;
    Vec copy( Gia_ManObjNum( p ), -1 );
    std::vector<unsigned char> live( copy.size() );
    Gia_Obj_t * obj;
    int i, ci = nCi, co = 0, index = 0;
    copy[0] = 0;
    Gia_ManForEachCi( p, obj, i )
        copy[Gia_ObjId( p, obj )] = Gia_ManAppendCi( q );
    for ( const auto & b : blocks )
    {
        int id = lib.add( b.isSigned, b.left.size(), b.right.size(), b.outputs.size() );
        int n = b.left.size() + b.right.size();
        Tim_ManCreateBox( tim, co, n, ci, b.outputs.size(), id, 0 );
        Tim_ManBoxSetCopy( tim, index, index );
        ++index;
        for ( int x : b.outputs )
            copy[x >> 1] = Gia_ManAppendCi( q ) ^ ( x & 1 );
        for ( auto pins : { &b.left, &b.right } )
            for ( int x : *pins )
                live[x >> 1] = 1;
        co += n;
        ci += b.outputs.size();
    }
    if ( regs )
    {
        int id = lib.add( false, 1, 0, 1 );
        lib.counts[id - 1] = regs;
        q->vRegClasses = Vec_IntAlloc( regs );
        Vec_IntFill( q->vRegClasses, regs, 1 );
        q->vRegInits = p->vRegInits ? Vec_IntDup( p->vRegInits ) : Vec_IntStart( regs );
        for ( i = 0; i < regs; ++i )
        {
            Tim_ManCreateBox( tim, co + i, 1, ci + i, 1, id, 0 );
            Tim_ManBoxSetCopy( tim, index, index );
            ++index;
            Gia_ManAppendCi( q );
        }
    }
    // Keep internal nodes tapped by any PO, register or other operand.
    Gia_ManForEachCo( p, obj, i )
        live[Gia_ObjFaninId0p( p, obj )] = 1;
    Gia_ManForEachAndReverse( p, obj, i )
        if ( live[i] && copy[i] == -1 )
            live[Gia_ObjFaninId0( obj, i )] = live[Gia_ObjFaninId1( obj, i )] = 1;
    Gia_ManForEachAnd( p, obj, i )
        if ( live[i] && copy[i] == -1 )
            copy[i] = Gia_ManAppendAnd( q, Lit( copy, Gia_ObjFaninLit0( obj, i ) ),
                                        Lit( copy, Gia_ObjFaninLit1( obj, i ) ) );
    for ( const auto & b : blocks )
        for ( auto pins : { &b.left, &b.right } )
            for ( int x : *pins )
                Gia_ManAppendCo( q, Lit( copy, x ) );
    Gia_ManForEachRi( p, obj, i )
        Gia_ManAppendCo( q, Lit( copy, Gia_ObjFaninLit0p( p, obj ) ) );
    Gia_ManForEachPo( p, obj, i )
        Gia_ManAppendCo( q, Lit( copy, Gia_ObjFaninLit0p( p, obj ) ) );
    for ( i = 0; i < regs; ++i )
        Gia_ManAppendCo( q, 2 * ( ci + i + 1 ) );
    assert( Gia_ManCiNum( q ) == Tim_ManCiNum( tim ) && Gia_ManCoNum( q ) == Tim_ManCoNum( tim ) );
    if ( !lib.write( tim, file, verbose ) )
    {
        Gia_ManStop( q );
        return nullptr;
    }
    Abc_Print( 1, "&mulbox: products = %d  registers = %d  outside ANDs = %d / %d\n", (int)blocks.size(), regs,
               Gia_ManAndNum( q ), Gia_ManAndNum( p ) );
    return q;
}

} // namespace GiaMulBox

////////////////////////////////////////////////////////////////////////
///                     EXPORTED PROCEDURES                          ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Extracts multiplier and register boxes from a plain AIG.]

***********************************************************************/
Gia_Man_t * Gia_ManMulBox( Gia_Man_t * p, const char * pFile, int fVerbose )
{
    if ( !p || !pFile || !Gia_ManIsNormalized( p ) || p->pManTime || p->pAigExtra || p->vRegClasses ||
         Gia_ManHasChoices( p ) || Gia_ManBufNum( p ) || Gia_ManXorNum( p ) || Gia_ManMuxNum( p ) ||
         Gia_ManHasMapping( p ) || Gia_ManHasMapping2( p ) || Gia_ManHasCellMapping( p ) || p->nConstrs ||
         p->vCiArrs || p->vCoReqs || p->vInArrs || p->vOutReqs ||
         ( p->vRegInits && Vec_IntSize( p->vRegInits ) != Gia_ManRegNum( p ) ) )
    {
        Abc_Print( -1, "&mulbox: Expected a normalized, unconstrained, unmapped AIG.\n" );
        return nullptr;
    }
    auto blocks = GiaMulBox::FindSigned( p );
    GiaMulBox::FindUnsigned( p, blocks );
    if ( blocks.empty() && !Gia_ManRegNum( p ) )
    {
        Abc_Print( 1, "&mulbox: No products or registers. AIG unchanged.\n" );
        return p;
    }
    if ( !GiaMulBox::Order( p, blocks ) )
    {
        Abc_Print( -1, "&mulbox: Conflicting or cyclic product boundaries.\n" );
        return nullptr;
    }
    auto q = GiaMulBox::Extract( p, blocks, pFile, fVerbose );
    if ( !q )
        Abc_Print( -1, "&mulbox: Check the product boundaries and the output path for the box library.\n" );
    return q;
}

ABC_NAMESPACE_IMPL_END

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
