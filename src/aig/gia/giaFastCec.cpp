/**CFile****************************************************************

  FileName    [giaFastCec.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Cut-based exhaustive combinational equivalence checking.]

  Author      [Aleksandr Andriasyan]

  Date        [Ver. 1.0. Started - December 21, 2026.]

***********************************************************************/

#include <algorithm>
#include <vector>
#include "gia.h"
#include "misc/util/utilTruth.h"

ABC_NAMESPACE_IMPL_START

namespace FastCec {

struct Cut
{
    int Leaf[3], Size;
    unsigned Truth;
    float Flow;
};

struct Node
{
    Cut Best;
    word Supp;
    int Refs, Last, Slot;
    bool Used, Keep;
};

struct Op
{
    int In[3], Out;
    unsigned Truth;
};

/**Function*************************************************************

  Synopsis    [Merges two cuts and evaluates their AND on all eight rows.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static bool Merge( const Cut & a, const Cut & b, int InvA, int InvB, Cut & c )
{
    const Cut * pFans[2] = { &a, &b };
    unsigned Tables[2] = { 0, 0 };
    c.Size = 0;
    for ( int k = 0; k < 2; k++ )
    {
        const Cut & f = *pFans[k];
        for ( int j = 0; j < f.Size; j++ )
        {
            int Id = f.Leaf[j];
            if ( std::find(c.Leaf, c.Leaf + c.Size, Id) != c.Leaf + c.Size )
                continue;
            if ( c.Size == 3 )
                return false;
            c.Leaf[c.Size++] = Id;
        }
    }
    if ( c.Size > 1 && c.Leaf[0] > c.Leaf[1] )
        std::swap( c.Leaf[0], c.Leaf[1] );
    if ( c.Size == 3 && c.Leaf[1] > c.Leaf[2] )
    {
        std::swap( c.Leaf[1], c.Leaf[2] );
        if ( c.Leaf[0] > c.Leaf[1] )
            std::swap( c.Leaf[0], c.Leaf[1] );
    }
    for ( int k = 0; k < 2; k++ )
    {
        const Cut & f = *pFans[k];
        int Pos[3];
        for ( int j = 0; j < f.Size; j++ )
            Pos[j] = (int)(std::find(c.Leaf, c.Leaf + c.Size, f.Leaf[j]) - c.Leaf);
        for ( int r = 0; r < 8; r++ )
        {
            int Row = 0;
            for ( int j = 0; j < f.Size; j++ )
                Row |= ((r >> Pos[j]) & 1) << j;
            Tables[k] |= ((f.Truth >> Row) & 1) << r;
        }
    }
    c.Truth = (Tables[0] ^ (InvA ? 255 : 0)) & (Tables[1] ^ (InvB ? 255 : 0));
    return true;
}

/**Function*************************************************************

  Synopsis    [Maps a plain AND miter to three-input cuts, retaining eight alternatives per node.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Map( Gia_Man_t * p, std::vector<Node> & Nodes )
{
    int i;
    Gia_Obj_t * pObj;
    std::vector<std::vector<Cut> > Cuts( Nodes.size() );
    Cut Zero = {};
    Cuts[0].push_back( Zero );
    Gia_ManForEachAnd( p, pObj, i )
    {
        Nodes[Gia_ObjFaninId0(pObj, i)].Refs++;
        Nodes[Gia_ObjFaninId1(pObj, i)].Refs++;
    }
    Gia_ManForEachCo( p, pObj, i )
    {
        Node & Out = Nodes[Gia_ObjFaninId0(pObj, Gia_ObjId(p, pObj))];
        Out.Refs++;
        Out.Keep = Out.Used = true;
    }
    Gia_ManForEachObj( p, pObj, i )
    {
        if ( !i || Gia_ObjIsCo(pObj) )
            continue;
        std::vector<Cut> & List = Cuts[i];
        if ( Gia_ObjIsAnd(pObj) )
        {
            const std::vector<Cut> & A = Cuts[Gia_ObjFaninId0(pObj, i)];
            const std::vector<Cut> & B = Cuts[Gia_ObjFaninId1(pObj, i)];
            for ( const Cut & a : A )
                for ( const Cut & b : B )
                {
                    Cut c = {};
                    if ( !Merge(a, b, Gia_ObjFaninC0(pObj), Gia_ObjFaninC1(pObj), c) )
                        continue;
                    bool Duplicate = false;
                    for ( const Cut & Old : List )
                        if ( Old.Size == c.Size && std::equal(c.Leaf, c.Leaf+c.Size, Old.Leaf) )
                            Duplicate = true;
                    if ( Duplicate )
                        continue;
                    c.Flow = 1;
                    for ( int j = 0; j < c.Size; j++ )
                    {
                        const Node & Fan = Nodes[c.Leaf[j]];
                        c.Flow += Fan.Best.Flow / Abc_MaxInt(1, Fan.Refs);
                    }
                    std::vector<Cut>::iterator It = List.begin();
                    while ( It != List.end() && It->Flow <= c.Flow )
                        ++It;
                    List.insert( It, c );
                    if ( List.size() > 8 )
                        List.pop_back();
                }
            assert( !List.empty() );
            Nodes[i].Best = List.front();
        }
        Cut Unit = { {i, 0, 0}, 1, 0xAA, 0 };
        List.push_back( Unit );
    }
    Gia_ManForEachAndReverse( p, pObj, i )
        if ( Nodes[i].Used )
            for ( int j = 0; j < Nodes[i].Best.Size; j++ )
                Nodes[Nodes[i].Best.Leaf[j]].Used = true;
}

/**Function*************************************************************

  Synopsis    [Orders packed inputs by mapped fanout and computes the remaining dynamic supports.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Order( Gia_Man_t * p, std::vector<Node> & Nodes, int K, std::vector<int> & Vars )
{
    int i, Counts[40] = {0};
    Gia_Obj_t * pObj;
    Gia_ManForEachCi( p, pObj, i )
    {
        Nodes[Gia_ObjId(p, pObj)].Supp = (word)1 << i;
        if ( Nodes[Gia_ObjId(p, pObj)].Used )
            Vars.push_back( i );
    }
    Gia_ManForEachAnd( p, pObj, i )
    {
        Node & n = Nodes[i];
        if ( !n.Used )
            continue;
        for ( int j = 0; j < n.Best.Size; j++ )
            n.Supp |= Nodes[n.Best.Leaf[j]].Supp;
        for ( word m = n.Supp; m; m &= m-1 )
            Counts[Abc_Tt6FirstBit(m)]++;
    }
    std::stable_sort( Vars.begin(), Vars.end(), [&](int a, int b) { return Counts[a] > Counts[b]; } );
    word Dynamic = 0;
    for ( int j = K; j < (int)Vars.size(); j++ )
        Dynamic |= (word)1 << Vars[j];
    for ( Node & n : Nodes )
        n.Supp &= Dynamic;
}

/**Function*************************************************************

  Synopsis    [Reuses a temporary only if every consumer runs on exactly the same input changes.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Allocate( Gia_Man_t * p, std::vector<Node> & Nodes, bool fReuse )
{
    int i, nSlots = 1;
    Gia_Obj_t * pObj;
    std::vector<int> Free;
    Gia_ManForEachCi( p, pObj, i )
    {
        Node & Input = Nodes[Gia_ObjId(p, pObj)];
        Input.Keep = true;
        Input.Slot = nSlots++;
    }
    Gia_ManForEachAnd( p, pObj, i )
    {
        Node & n = Nodes[i];
        if ( !n.Used )
            continue;
        n.Keep |= !fReuse || !n.Supp;
        for ( int j = 0; j < n.Best.Size; j++ )
        {
            Node & Fan = Nodes[n.Best.Leaf[j]];
            Fan.Last = i;
            Fan.Keep |= Fan.Supp != n.Supp;
        }
    }
    Gia_ManForEachAnd( p, pObj, i )
    {
        Node & n = Nodes[i];
        if ( !n.Used )
            continue;
        if ( n.Keep || Free.empty() )
            n.Slot = nSlots++;
        else
        {
            n.Slot = Free.back();
            Free.pop_back();
        }
        for ( int j = 0; j < n.Best.Size; j++ )
        {
            const Node & Fan = Nodes[n.Best.Leaf[j]];
            if ( !Fan.Keep && Fan.Last == i )
                Free.push_back( Fan.Slot );
        }
    }
    return nSlots;
}

// Unaligned 64-bit slots are valid on all paths. Select only instructions
// enabled by the compiler target and use ordinary words everywhere else.
#if (defined(__GNUC__) || defined(__clang__)) && (defined(__SSE2__) || defined(__ARM_NEON))
#if defined(__AVX512F__)
typedef word Simd __attribute__((vector_size(64)));
#elif defined(__AVX2__)
typedef word Simd __attribute__((vector_size(32)));
#else
typedef word Simd __attribute__((vector_size(16)));
#endif
#else
typedef word Simd;
#endif

/**Function*************************************************************

  Synopsis    [Applies a word or SIMD function to slots that have only word alignment.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
template<class T, class Func> static inline void Apply( const Op & Step, word * pData, int nWords, Func Eval )
{
    // Template parameters can lose alignment attributes. Fixed-size copies
    // allow vector loads and stores without assuming a vector-aligned base.
    for ( int i = 0; i < nWords; i += (int)(sizeof(T)/sizeof(word)) )
    {
        T x, y, z, Value;
        memcpy( &x, pData + Step.In[0] + i, sizeof(T) );
        memcpy( &y, pData + Step.In[1] + i, sizeof(T) );
        memcpy( &z, pData + Step.In[2] + i, sizeof(T) );
        Value = Eval( x, y, z );
        memcpy( pData + Step.Out + i, &Value, sizeof(T) );
    }
}

/**Function*************************************************************

  Synopsis    [Evaluates common arithmetic cuts directly, with Shannon expansion for all others.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
template<class T> static inline void Eval( const Op & Step, word * pData, int nWords )
{
    switch ( Step.Truth )
    {
    case 0x88: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return x & y; } );
    case 0x44: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return ~x & y; } );
    case 0x22: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return x & ~y; } );
    case 0x11: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return ~(x | y); } );
    case 0x66: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return x ^ y; } );
    case 0x99: return Apply<T>( Step, pData, nWords, []( T x, T y, T ) { return ~(x ^ y); } );
    case 0x96: return Apply<T>( Step, pData, nWords, []( T x, T y, T z ) { return x ^ y ^ z; } );
    case 0x69: return Apply<T>( Step, pData, nWords, []( T x, T y, T z ) { return ~(x ^ y ^ z); } );
    case 0xE8: return Apply<T>( Step, pData, nWords, []( T x, T y, T z ) { return (x & y) | ((x ^ y) & z); } );
    case 0x17: return Apply<T>( Step, pData, nWords, []( T x, T y, T z ) { return ~((x & y) | ((x ^ y) & z)); } );
    default:
        word Masks[8];
        for ( int k = 0; k < 8; k++ )
            Masks[k] = (Step.Truth >> k) & 1 ? ~(word)0 : 0;
        Apply<T>( Step, pData, nWords, [&]( T x, T y, T z ) {
            T p0 = (~x & Masks[0]) | (x & Masks[1]);
            T p1 = (~x & Masks[2]) | (x & Masks[3]);
            T p2 = (~x & Masks[4]) | (x & Masks[5]);
            T p3 = (~x & Masks[6]) | (x & Masks[7]);
            return (~z & ((~y & p0) | (y & p1))) | (z & ((~y & p2) | (y & p3)));
        } );
    }
}

/**Function*************************************************************

  Synopsis    [Builds per-input plans and checks all blocks in reflected Gray order.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Run( Gia_Man_t * p, int K, int Limit, bool fReuse, bool fSimd, bool fVerbose )
{
    abctime clk = Abc_Clock();
    int i, nVars = Gia_ManCiNum(p);
    Gia_Obj_t * pObj;
    std::vector<Node> Nodes( Gia_ManObjNum(p) );
    std::vector<Op> Plans[41];
    std::vector<int> Vars;
    Nodes[0].Keep = true;
    K = Abc_MaxInt( 6, Abc_MinInt(K, nVars) );
    int nWords = Abc_Truth6WordNum( K );
    Map( p, Nodes );
    Order( p, Nodes, K, Vars );
    int nActive = (int)Vars.size(), nBits = Abc_MinInt( K, nActive );
    word nBlocks = (word)1 << (nActive - nBits);
    int nSlots = Allocate( p, Nodes, fReuse );
    if ( nSlots > ABC_INT_MAX / nWords || (size_t)nSlots > (size_t)-1 / sizeof(word) / nWords )
        return -1;
    std::vector<word> Data( (size_t)nSlots * nWords, 0 );
    Gia_ManForEachAnd( p, pObj, i )
    {
        const Node & n = Nodes[i];
        if ( !n.Used )
            continue;
        Op Step = {};
        Step.Out = n.Slot * nWords;
        Step.Truth = n.Best.Truth;
        for ( int j = 0; j < n.Best.Size; j++ )
            Step.In[j] = Nodes[n.Best.Leaf[j]].Slot * nWords;
        Plans[nVars].push_back( Step );
        for ( word m = n.Supp; m; m &= m-1 )
            Plans[Abc_Tt6FirstBit(m)].push_back( Step );
    }
    Vec_Ptr_t * vTruths = Vec_PtrAllocTruthTables( K );
    for ( i = 0; i < nBits; i++ )
    {
        int Slot = Nodes[Gia_ManCiIdToId(p, Vars[i])].Slot;
        memcpy( &Data[Slot*nWords], Vec_PtrEntry(vTruths, i), sizeof(word)*nWords );
    }
    Vec_PtrFree( vTruths );
    fSimd = fSimd && sizeof(Simd) > sizeof(word) && nWords >= (int)(sizeof(Simd)/sizeof(word));
    if ( fVerbose )
        Abc_Print( 1, "FastCEC: %d ANDs, %d cuts, %d slots, %d-bit kernels, %llu blocks.\n",
            Gia_ManAndNum(p), (int)Plans[nVars].size(), nSlots, fSimd ? (int)sizeof(Simd)*8 : 64,
            (unsigned long long)nBlocks );
    for ( word r = 0; r < nBlocks; r++ )
    {
        int Var = nVars;
        if ( Limit && Abc_Clock() - clk >= (abctime)Limit * CLOCKS_PER_SEC )
            return -1;
        if ( r )
        {
            Var = Vars[nActive-1-Abc_Tt6FirstBit(r)];
            word * pIn = &Data[Nodes[Gia_ManCiIdToId(p, Var)].Slot*nWords];
            for ( int w = 0; w < nWords; w++ )
                pIn[w] = ~pIn[w];
        }
        if ( fSimd )
            for ( const Op & Step : Plans[Var] )
                Eval<Simd>( Step, Data.data(), nWords );
        else
            for ( const Op & Step : Plans[Var] )
                Eval<word>( Step, Data.data(), nWords );
        Gia_ManForEachCo( p, pObj, i )
        {
            const Node & Fan = Nodes[Gia_ObjFaninId0(pObj, Gia_ObjId(p, pObj))];
            if ( r && !((Fan.Supp >> Var) & 1) )
                continue;
            word Inv = Gia_ObjFaninC0(pObj) ? ~(word)0 : 0;
            for ( int w = 0; w < nWords; w++ )
            {
                word Diff = Data[Fan.Slot*nWords+w] ^ Inv;
                if ( !Diff )
                    continue;
                int b = Abc_Tt6FirstBit( Diff );
                Abc_Cex_t * pCex = Abc_CexAlloc( 0, nVars, 1 );
                pCex->iPo = i;
                for ( int j = 0; j < nVars; j++ )
                    if ( (Data[Nodes[Gia_ManCiIdToId(p, j)].Slot*nWords+w] >> b) & 1 )
                        Abc_InfoSetBit( pCex->pData, j );
                if ( !Gia_ManVerifyCex(p, pCex, 0) )
                {
                    Abc_CexFree( pCex );
                    return -1;
                }
                p->pCexComb = pCex;
                return 0;
            }
        }
    }
    return 1;
}

} // namespace FastCec

/**Function*************************************************************

  Synopsis    [Checks a combinational AND miter with up to 40 inputs.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
#ifndef ABC_NAMESPACE
extern "C"
#endif
int Gia_ManFastCec( Gia_Man_t * p, int K, int Limit, int fReuse, int fSimd, int fVerbose )
{
    Abc_CexFreeP( &p->pCexComb );
    if ( K < 6 || K > 16 || Gia_ManCiNum(p) > 40 || Gia_ManRegNum(p) ||
         Gia_ManXorNum(p) || Gia_ManMuxNum(p) || Gia_ManBufNum(p) )
        return -1;
    return FastCec::Run( p, K, Limit, fReuse, fSimd, fVerbose );
}

ABC_NAMESPACE_IMPL_END
