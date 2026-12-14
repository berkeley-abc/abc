/**CFile****************************************************************

  FileName    [abcLutResyn.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Network and node package.]

  Synopsis    [Reduces the LUT count by post-mapping Boolean decomposition.]

  Description [For every LUT of a mapped network, tries to re-implement the
  function of a fanout-free cone rooted at the LUT by one or two LUTs of the
  same size. The timing is protected: the levels of all nodes are never
  increased (with a user-given growth bound), by requiring the new LUTs to
  finish no later than the required level of the replaced root.]

  Author      [Longfei Fan]

***********************************************************************/

#include "base/abc/abc.h"
#include "misc/util/utilTruth.h"
#include "map/if/if.h"

ABC_NAMESPACE_IMPL_START

#define LUTRESYN_CONE_MAX   16
#define LUTRESYN_LEAF_MAX   11
#define LUTRESYN_WORD_MAX   ( 1 << ( LUTRESYN_LEAF_MAX - 6 ) )
#define LUTRESYN_SLICE_MAX  ( 1 << 5 )
#define LUTRESYN_CUT_EXPAND_MAX 16
#define LUTRESYN_CUT_TRY_MAX    2
#define LUTRESYN_CUT_CAND_MAX   16

extern Hop_Obj_t * Kit_TruthToHop( Hop_Man_t * pMan, unsigned * pTruth, int nVars, Vec_Int_t * vMemory );

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Abc_LutResynSol_t_
{
    int              Mode;                         // 0 = none, 1/2/3 = number of resulting LUTs
    int              nLeaves;                      // one-LUT solution
    int              pLeaves[LUTRESYN_LEAF_MAX];   // one-LUT solution: indices into vLeaves
    word             Truth1[LUTRESYN_WORD_MAX];    // one-LUT solution: truth over pLeaves
    int              nG;                           // two-LUT solution: first prefix g
    int              pGLeaves[LUTRESYN_LEAF_MAX];  // two-LUT solution: indices into vLeaves
    word             TruthG;                       // two-LUT solution: truth over pGLeaves
    int              nH;                           // two-LUT solution: suffix h
    int              pHLeaves[LUTRESYN_LEAF_MAX];  // suffix h: -1 marks g
    word             TruthH;                       // suffix h: truth over pHLeaves
} Abc_LutResynSol_t;

typedef struct Abc_LutResynCone_t_
{
    Vec_Ptr_t *      vCone;                      // fanout-free cone rooted at a node
    Vec_Ptr_t *      vLeaves;                    // leaves of the cone
} Abc_LutResynCone_t;

#define LUTRESYN_CACHE_LOG2 15
#define LUTRESYN_CACHE_SIZE (1 << LUTRESYN_CACHE_LOG2)
#define LUTRESYN_CACHE_ENTRY_MAX (3 * LUTRESYN_CACHE_SIZE / 4)
#define LUTRESYN_CACHE_PROBE_MAX 64

typedef struct Abc_LutResynCache_t_
{
    unsigned          Hash;
    unsigned          MaskCrit;
    short             n;
    short             fUsed;
    word              pTruth[LUTRESYN_WORD_MAX];
    Abc_LutResynSol_t Sol;
} Abc_LutResynCache_t;

typedef struct Abc_LutResynCacheMgr_t_
{
    Abc_LutResynCache_t * pTable;   // the hash table, NULL when disabled
    int                   nEntries;
} Abc_LutResynCacheMgr_t;

/**Function*************************************************************

  Synopsis    [Hashes the cone truth table.]

***********************************************************************/
static unsigned Abc_LutResynCacheHash( word * pTruth, int n, unsigned MaskCrit )
{
    unsigned h = (2166136261u ^ (unsigned)n) * 16777619u ^ MaskCrit;
    int i, w;
    for ( i = 0; i < Abc_TtWordNum(n); i++ )
    {
        word x = pTruth[i];
        for ( w = 0; w < 4; w++ )
        {
            h = (h ^ (unsigned)x) * 16777619u;
            x >>= 32;
        }
    }
    return h;
}

/**Function*************************************************************

  Synopsis    [Looks up the decomposition of a truth table.]

  Description [The key is the cone truth table, the number of leaves, and
  the level-class mask: one bit per essential leaf records whether its level
  is ReqLevel-1 (a leaf that the two-LUT split cannot push through a prefix),
  and a second bit records ReqLevel-2. Every timing check of the search
  compares a leaf level against ReqLevel-1 or ReqLevel-2, so the outcome of
  the whole search is fully determined by this key. Both successful and
  failed searches are cached; failed entries are stored with Mode=0.]

***********************************************************************/
static Abc_LutResynSol_t * Abc_LutResynCacheLookup( Abc_LutResynCacheMgr_t * pCache, word * pTruth, int n, unsigned MaskCrit )
{
    unsigned Mask = LUTRESYN_CACHE_SIZE - 1;
    unsigned h = Abc_LutResynCacheHash( pTruth, n, MaskCrit );
    unsigned i = h & Mask;
    int probe;
    if ( pCache->pTable == NULL )
        return NULL;
    for ( probe = 0; probe < LUTRESYN_CACHE_PROBE_MAX; probe++, i = (i + 1) & Mask )
    {
        Abc_LutResynCache_t * pEnt = pCache->pTable + i;
        if ( !pEnt->fUsed )
            return NULL;
        if ( pEnt->Hash == h && pEnt->n == n && pEnt->MaskCrit == MaskCrit &&
             memcmp( pEnt->pTruth, pTruth, sizeof(word) * Abc_TtWordNum(n) ) == 0 )
            return &pEnt->Sol;
    }
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Stores the decomposition of a truth table.]

***********************************************************************/
static void Abc_LutResynCacheInsert( Abc_LutResynCacheMgr_t * pCache, word * pTruth, int n, unsigned MaskCrit, Abc_LutResynSol_t * pSol )
{
    unsigned Mask = LUTRESYN_CACHE_SIZE - 1;
    unsigned h = Abc_LutResynCacheHash( pTruth, n, MaskCrit );
    unsigned i = h & Mask;
    int probe;
    if ( pCache->pTable == NULL || pCache->nEntries >= LUTRESYN_CACHE_ENTRY_MAX )
        return;
    for ( probe = 0; probe < LUTRESYN_CACHE_PROBE_MAX; probe++, i = (i + 1) & Mask )
    {
        Abc_LutResynCache_t * pEnt = pCache->pTable + i;
        if ( pEnt->fUsed )
        {
            if ( pEnt->Hash == h && pEnt->n == n && pEnt->MaskCrit == MaskCrit &&
                 memcmp( pEnt->pTruth, pTruth, sizeof(word) * Abc_TtWordNum(n) ) == 0 )
                return;
            continue;
        }
        pEnt->Hash = h;
        pEnt->MaskCrit = MaskCrit;
        pEnt->n = (short)n;
        pEnt->fUsed = 1;
        memcpy( pEnt->pTruth, pTruth, sizeof(word) * Abc_TtWordNum(n) );
        pEnt->Sol = *pSol;
        pCache->nEntries++;
        return;
    }
}

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Returns the next combination of nComb elements out of nTotal.]

  Description [The combination is stored as increasing indices and starts
  from (0, 1, ..., nComb-1). Returns 0 when the combinations are exhausted.]

***********************************************************************/
static int Abc_LutResynNextComb( int * pComb, int nComb, int nTotal )
{
    int i, j;
    for ( i = nComb - 1; i >= 0; i-- )
        if ( pComb[i] < nTotal - nComb + i )
        {
            pComb[i]++;
            for ( j = i + 1; j < nComb; j++ )
                pComb[j] = pComb[j-1] + 1;
            return 1;
        }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Computes the truth table of variable iVar over nVars variables.]

***********************************************************************/
static void Abc_LutResynTruthVar( word * pTruth, int nVars, int iVar )
{
    int nWords = Abc_TtWordNum( nVars );
    int w;
    if ( iVar < 6 )
    {
        word Pat = s_Truths6[iVar];
        for ( w = 0; w < nWords; w++ )
            pTruth[w] = Pat;
    }
    else
    {
        int Step = iVar - 6;
        for ( w = 0; w < nWords; w++ )
            pTruth[w] = ((w >> Step) & 1) ? ~(word)0 : (word)0;
    }
}

/**Function*************************************************************

  Synopsis    [Converts a 64-bit truth table into the Kit word format.]

***********************************************************************/
static void Abc_LutResynToKit( word * pTruth, int nVars, unsigned * pKit )
{
    int nWords = Abc_TtWordNum( nVars );
    int i;
    if ( nVars <= 5 )
    {
        // Kit stores small functions periodically in a 32-bit word
        unsigned u = (unsigned)pTruth[0];
        int nShift = 1 << nVars;
        while ( nShift < 32 )
        {
            u |= u << nShift;
            nShift <<= 1;
        }
        pKit[0] = u;
        return;
    }
    for ( i = 0; i < nWords; i++ )
    {
        pKit[2*i]   = (unsigned)pTruth[i];
        pKit[2*i+1] = (unsigned)(pTruth[i] >> 32);
    }
}

/**Function*************************************************************

  Synopsis    [Returns 1 if the node has fanouts outside the cone.]

  Description [A node with outside fanouts is duplicated when absorbed.
  The callers only test for the existence of an outside fanout, so the scan
  stops at the first one. Since the cone has no more fanouts inside it than
  it has nodes, a fanout count above the cone size settles the answer without
  walking the fanout list at all. Both guards matter for nodes such as clock
  and reset nets, which can drive thousands of fanouts.]

***********************************************************************/
static int Abc_LutResynLeafOutside( Vec_Ptr_t * vCone, Abc_Obj_t * pObj )
{
    int k;
    if ( Abc_ObjFanoutNum(pObj) > Vec_PtrSize(vCone) )
        return 1;
    for ( k = 0; k < Abc_ObjFanoutNum(pObj); k++ )
        if ( Vec_PtrFind( vCone, Abc_ObjFanout(pObj, k) ) == -1 )
            return 1;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Collects a fanout-free cone rooted at pRoot.]

  Description [Starts from the root and greedily absorbs the leaf whose
  inclusion adds the fewest new leaves. A leaf is absorbed only when all
  its fanouts are already in the cone, unless it has outside fanouts and
  the duplicated-LUT budget nMaxExt is not exhausted. The cone is limited
  to LUTRESYN_CONE_MAX nodes and its leaves to min(LUTRESYN_LEAF_MAX, 2K-1).]

***********************************************************************/
static int Abc_LutResynCollectCone( Abc_Obj_t * pRoot, int nLutSize, int nMaxExt, Vec_Ptr_t * vCone, Vec_Ptr_t * vLeaves )
{
    int nLeafMax = Abc_MinInt( LUTRESYN_LEAF_MAX, 2 * nLutSize - 1 );
    Abc_Obj_t * pObj, * pFanin;
    int i, k, Best, BestDelta, Delta, nNew, nExt = 0, fExt, fBestExt = 0;
    Vec_PtrClear( vCone );
    Vec_PtrClear( vLeaves );
    if ( Abc_ObjFaninNum(pRoot) > nLeafMax )
        return 0;
    Vec_PtrPush( vCone, pRoot );
    for ( i = 0; i < Abc_ObjFaninNum(pRoot); i++ )
        Vec_PtrPushUnique( vLeaves, Abc_ObjFanin(pRoot, i) );
    while ( Vec_PtrSize(vCone) < LUTRESYN_CONE_MAX )
    {
        Best = -1;
        BestDelta = 0;
        fBestExt = 0;
        for ( i = 0; i < Vec_PtrSize(vLeaves); i++ )
        {
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, i );
            if ( !Abc_ObjIsNode(pObj) || pObj->pData == NULL || Abc_ObjFanoutNum(pObj) == 0 )
                continue;
            fExt = Abc_LutResynLeafOutside( vCone, pObj );
            if ( fExt && nExt >= nMaxExt )
                continue;
            nNew = 0;
            for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
            {
                pFanin = Abc_ObjFanin( pObj, k );
                if ( Vec_PtrFind(vLeaves, pFanin) == -1 && Vec_PtrFind(vCone, pFanin) == -1 )
                    nNew++;
            }
            Delta = nNew - 1;
            if ( Vec_PtrSize(vLeaves) + Delta > nLeafMax )
                continue;
            if ( Best == -1 || Delta < BestDelta || (Delta == BestDelta && !fExt && fBestExt) )
            {
                Best = i;
                BestDelta = Delta;
                fBestExt = fExt;
                if ( Delta == -1 && !fExt )
                    break;
            }
        }
        if ( Best == -1 )
            break;
        if ( fBestExt )
            nExt++;
        pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, Best );
        Vec_PtrRemove( vLeaves, pObj );
        Vec_PtrPush( vCone, pObj );
        for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
        {
            pFanin = Abc_ObjFanin( pObj, k );
            if ( Vec_PtrFind(vLeaves, pFanin) == -1 && Vec_PtrFind(vCone, pFanin) == -1 )
                Vec_PtrPush( vLeaves, pFanin );
        }
    }
    return Vec_PtrSize(vCone) >= 2;
}

/**Function*************************************************************

  Synopsis    [Records the current cone state as a candidate cut.]

***********************************************************************/
static void Abc_LutResynCollectCuts_rec( Vec_Ptr_t * vCone, Vec_Ptr_t * vLeaves, int nLeafMax, int nMaxExt, int nExtUsed,
                                       Abc_LutResynCone_t * pCands, int * pnCands, int * pnExpand )
{
    Abc_Obj_t * pObj, * pFanin;
    int pOrder[LUTRESYN_LEAF_MAX], pDelta[LUTRESYN_LEAF_MAX], pExt[LUTRESYN_LEAF_MAX];
    int nAvail = 0, i, j, k, nLeavesOld, nNew, Delta, fExt;
    if ( Vec_PtrSize(vCone) >= 2 && Vec_PtrSize(vLeaves) <= nLeafMax && *pnCands < LUTRESYN_CUT_CAND_MAX )
    {
        pCands[*pnCands].vCone = Vec_PtrDup( vCone );
        pCands[*pnCands].vLeaves = Vec_PtrDup( vLeaves );
        (*pnCands)++;
    }
    if ( Vec_PtrSize(vCone) >= LUTRESYN_CONE_MAX || *pnExpand >= LUTRESYN_CUT_EXPAND_MAX )
        return;
    if ( Vec_PtrSize(vLeaves) > LUTRESYN_LEAF_MAX )
        return;
    // rank the absorbable leaves by the number of new leaves they add
    for ( i = 0; i < Vec_PtrSize(vLeaves); i++ )
    {
        pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, i );
        if ( !Abc_ObjIsNode(pObj) || pObj->pData == NULL || Abc_ObjFanoutNum(pObj) == 0 )
            continue;
        fExt = Abc_LutResynLeafOutside( vCone, pObj );
        if ( fExt && nExtUsed >= nMaxExt )
            continue;
        nNew = 0;
        for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
        {
            pFanin = Abc_ObjFanin( pObj, k );
            if ( Vec_PtrFind(vLeaves, pFanin) == -1 && Vec_PtrFind(vCone, pFanin) == -1 )
                nNew++;
        }
        Delta = nNew - 1;
        if ( Vec_PtrSize(vLeaves) + Delta > nLeafMax )
            continue;
        pOrder[nAvail] = i;
        pDelta[nAvail] = Delta;
        pExt[nAvail] = fExt;
        nAvail++;
    }
    for ( i = 1; i < nAvail; i++ )
        for ( j = i; j > 0 && pDelta[j-1] > pDelta[j]; j-- )
        {
            int Temp = pDelta[j]; pDelta[j] = pDelta[j-1]; pDelta[j-1] = Temp;
            Temp = pOrder[j]; pOrder[j] = pOrder[j-1]; pOrder[j-1] = Temp;
            Temp = pExt[j]; pExt[j] = pExt[j-1]; pExt[j-1] = Temp;
        }
    for ( i = 0; i < nAvail && *pnExpand < LUTRESYN_CUT_EXPAND_MAX; i++ )
    {
        pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, pOrder[i] );
        (*pnExpand)++;
        nLeavesOld = Vec_PtrSize( vLeaves );
        Vec_PtrRemove( vLeaves, pObj );
        Vec_PtrPush( vCone, pObj );
        for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
        {
            pFanin = Abc_ObjFanin( pObj, k );
            if ( Vec_PtrFind(vLeaves, pFanin) == -1 && Vec_PtrFind(vCone, pFanin) == -1 )
                Vec_PtrPush( vLeaves, pFanin );
        }
        Abc_LutResynCollectCuts_rec( vCone, vLeaves, nLeafMax, nMaxExt, nExtUsed + pExt[i], pCands, pnCands, pnExpand );
        Vec_PtrShrink( vLeaves, nLeavesOld - 1 );
        Vec_PtrPop( vCone );
        if ( pOrder[i] < Vec_PtrSize(vLeaves) )
            Vec_PtrInsert( vLeaves, pOrder[i], pObj );
        else
            Vec_PtrPush( vLeaves, pObj );
    }
}

/**Function*************************************************************

  Synopsis    [Enumerates several fanout-free cones rooted at pRoot.]

  Description [Runs a bounded depth-first search over the states obtained
  by absorbing leaves. Every state is a valid cone, so the search covers
  all cones that the greedy collector can build in any absorption order,
  including its own result. The number of expansions is limited by
  LUTRESYN_CUT_EXPAND_MAX and the number of recorded cones by
  LUTRESYN_CUT_CAND_MAX.]

***********************************************************************/
static int Abc_LutResynCollectCuts( Abc_Obj_t * pRoot, int nLutSize, int nMaxExt, Abc_LutResynCone_t * pCands )
{
    Vec_Ptr_t * vCone = Vec_PtrAlloc( LUTRESYN_CONE_MAX );
    Vec_Ptr_t * vLeaves = Vec_PtrAlloc( LUTRESYN_LEAF_MAX );
    int nLeafMax = Abc_MinInt( LUTRESYN_LEAF_MAX, 2 * nLutSize - 1 );
    int nCands = 0, nExpand = 0, i;
    Vec_PtrPush( vCone, pRoot );
    for ( i = 0; i < Abc_ObjFaninNum(pRoot); i++ )
        Vec_PtrPushUnique( vLeaves, Abc_ObjFanin(pRoot, i) );
    Abc_LutResynCollectCuts_rec( vCone, vLeaves, nLeafMax, nMaxExt, 0, pCands, &nCands, &nExpand );
    Vec_PtrFree( vCone );
    Vec_PtrFree( vLeaves );
    return nCands;
}

/**Function*************************************************************

  Synopsis    [Orders candidate cones by decreasing node count.]

***********************************************************************/
static int Abc_LutResynConeCompare( const void * p1, const void * p2 )
{
    Abc_LutResynCone_t * pC1 = (Abc_LutResynCone_t *)p1;
    Abc_LutResynCone_t * pC2 = (Abc_LutResynCone_t *)p2;
    if ( Vec_PtrSize(pC1->vCone) != Vec_PtrSize(pC2->vCone) )
        return Vec_PtrSize(pC2->vCone) - Vec_PtrSize(pC1->vCone);
    return Vec_PtrSize(pC1->vLeaves) - Vec_PtrSize(pC2->vLeaves);
}

/**Function*************************************************************

  Synopsis    [Checks whether two cones have the same leaves.]

***********************************************************************/
static int Abc_LutResynConeSameLeaves( Abc_LutResynCone_t * pC1, Abc_LutResynCone_t * pC2 )
{
    int i;
    if ( Vec_PtrSize(pC1->vLeaves) != Vec_PtrSize(pC2->vLeaves) )
        return 0;
    for ( i = 0; i < Vec_PtrSize(pC1->vLeaves); i++ )
        if ( Vec_PtrFind( pC2->vLeaves, Vec_PtrEntry(pC1->vLeaves, i) ) == -1 )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Composes a LUT truth over the truth tables of its fanins.]

  Description [Shannon expansion on the fanin variables: pOut = t(t0,..,tk-1)
  where variable j is the truth table ppTruths[j].]

***********************************************************************/
static void Abc_LutResynComposeTruth( word * pOut, word t, int nFans, word ** ppTruths, int nWords )
{
    word Buf0[LUTRESYN_WORD_MAX], Buf1[LUTRESYN_WORD_MAX];
    word Mask = (nFans >= 6) ? ~(word)0 : (((word)1 << (1 << nFans)) - 1);
    int v, w;
    t &= Mask;
    if ( t == 0 )
    {
        Abc_TtClear( pOut, nWords );
        return;
    }
    if ( t == Mask )
    {
        Abc_TtFill( pOut, nWords );
        return;
    }
    for ( v = nFans - 1; v >= 0; v-- )
        if ( Abc_Tt6HasVar( t, v ) )
            break;
    assert( v >= 0 );
    Abc_LutResynComposeTruth( Buf0, Abc_Tt6Cofactor0(t, v), v, ppTruths, nWords );
    Abc_LutResynComposeTruth( Buf1, Abc_Tt6Cofactor1(t, v), v, ppTruths, nWords );
    for ( w = 0; w < nWords; w++ )
        pOut[w] = (Buf0[w] & ~ppTruths[v][w]) | (Buf1[w] & ppTruths[v][w]);
}

/**Function*************************************************************

  Synopsis    [Builds the truth table of the cone root over its leaves.]

  Description [The leaves are the first variables. The cone nodes are
  ordered so that every node is processed after its fanins. This order
  is computed here because absorbed nodes with outside fanouts can make
  the absorption order non-topological.]

***********************************************************************/
static int Abc_LutResynTruthCone( Abc_Ntk_t * pNtk, Vec_Ptr_t * vCone, Vec_Ptr_t * vLeaves, word * pStore, word * pConeTruth )
{
    Hop_Man_t * pMan = (Hop_Man_t *)pNtk->pManFunc;
    Vec_Int_t * vTruth = Vec_IntAlloc( 0 );
    int n = Vec_PtrSize( vLeaves );
    int nCone = Vec_PtrSize( vCone );
    int nWords = Abc_TtWordNum( n );
    int pOrder[LUTRESYN_CONE_MAX], fDone[LUTRESYN_CONE_MAX];
    int i, k, j, m, nFans, iLeaf, iCone, nBits, nDone, kNext, fReady;
    Abc_Obj_t * pObj, * pFanin;
    word t, * pFansTruth[6];
    unsigned * pTruth;
    int fOk = 1;

    for ( i = 0; i < n; i++ )
        Abc_LutResynTruthVar( pStore + i * nWords, n, i );
    for ( k = 0; k < nCone; k++ )
        fDone[k] = 0;
    for ( nDone = 0; nDone < nCone; nDone++ )
    {
        kNext = -1;
        for ( k = 0; k < nCone && kNext == -1; k++ )
        {
            if ( fDone[k] )
                continue;
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, k );
            fReady = 1;
            for ( j = 0; j < Abc_ObjFaninNum(pObj); j++ )
            {
                iCone = Vec_PtrFind( vCone, Abc_ObjFanin(pObj, j) );
                if ( iCone >= 0 && !fDone[iCone] )
                {
                    fReady = 0;
                    break;
                }
            }
            if ( fReady )
                kNext = k;
        }
        if ( kNext == -1 )
        {
            fOk = 0;
            break;
        }
        fDone[kNext] = 1;
        pOrder[nDone] = kNext;
    }
    for ( m = 0; m < nDone; m++ )
    {
        k = pOrder[m];
        pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, k );
        nFans = Abc_ObjFaninNum( pObj );
        if ( nFans > 6 || nFans > Hop_ManPiNum(pMan) )
        {
            fOk = 0;
            break;
        }
        pTruth = Hop_ManConvertAigToTruth( pMan, (Hop_Obj_t *)pObj->pData, nFans, vTruth, 0 );
        t = (word)pTruth[0] | (nFans >= 6 ? ((word)pTruth[1] << 32) : (word)0);
        if ( nFans < 6 )
            t &= ((word)1 << (1 << nFans)) - 1;
        if ( nFans == 0 )
        {
            if ( t & 1 )
                Abc_TtFill( pStore + (n + k) * nWords, nWords );
            else
                Abc_TtClear( pStore + (n + k) * nWords, nWords );
            continue;
        }
        for ( j = 0; j < nFans; j++ )
        {
            pFanin = Abc_ObjFanin( pObj, j );
            iLeaf = Vec_PtrFind( vLeaves, pFanin );
            if ( iLeaf >= 0 )
                pFansTruth[j] = pStore + iLeaf * nWords;
            else
            {
                iCone = Vec_PtrFind( vCone, pFanin );
                assert( iCone >= 0 );
                pFansTruth[j] = pStore + (n + iCone) * nWords;
            }
        }
        Abc_LutResynComposeTruth( pStore + (n + k) * nWords, t, nFans, pFansTruth, nWords );
    }
    if ( fOk )
    {
        Abc_TtCopy( pConeTruth, pStore + n * nWords, nWords, 0 );
        nBits = 1 << n;
        if ( nBits & 63 )
            pConeTruth[nWords-1] &= ((word)1 << (nBits & 63)) - 1;
    }
    Vec_IntFree( vTruth );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Tries one partition of the variables into Free, Bound, and
  Shared sets.]

  Description [The prefix LUT g is over Bound and Shared; the suffix LUT h
  is over Free, Shared, and g. A partition works when for every assignment
  of Shared the cofactors over Bound produce at most two distinct slices
  over Free. The timing is checked first: Free leaves must arrive by
  ReqLevel-1 and Bound/Shared leaves by ReqLevel-2.]

***********************************************************************/
static int Abc_LutResynTryPartition( Abc_LutResynSol_t * pSol, word * pTruth, int n, int * pPerm, int * pLev, int ReqLevel,
                                   int * pFree, int nFree, int * pBound, int nBound, int * pShared, int nShared )
{
    word Buf[LUTRESYN_WORD_MAX];
    word Slice0[LUTRESYN_SLICE_MAX] = { 0 }, Slice1[LUTRESYN_SLICE_MAX];
    int nKinds[LUTRESYN_SLICE_MAX];
    word TruthG = 0, TruthH = 0, MaskF;
    int pOrder[16], pGMap[16], pHMap[16];
    int nWords = Abc_TtWordNum( n );
    int nFbits = 1 << nFree, nBbits = 1 << nBound, nSbits = 1 << nShared;
    int i, s, b, f, pos, idx, fG1, fHasG;
    int Lev, MaxFree, MaxRest, nG, nH;
    assert( nFree + nBound + nShared == n );
    assert( nShared <= 5 && nBound + nShared <= 6 && nFree + nShared + 1 <= 6 );
    // timing
    MaxFree = -1;
    for ( i = 0; i < nFree; i++ )
    {
        Lev = pLev[pFree[i]];
        MaxFree = Abc_MaxInt( MaxFree, Lev );
    }
    MaxRest = -1;
    for ( i = 0; i < nBound; i++ )
    {
        Lev = pLev[pBound[i]];
        MaxRest = Abc_MaxInt( MaxRest, Lev );
    }
    for ( i = 0; i < nShared; i++ )
    {
        Lev = pLev[pShared[i]];
        MaxRest = Abc_MaxInt( MaxRest, Lev );
    }
    if ( MaxFree + 1 > ReqLevel || MaxRest > ReqLevel - 2 )
        return 0;
    // reorder the truth as [Free, Bound, Shared]
    pos = 0;
    for ( i = 0; i < nFree; i++ )
        pOrder[pos++] = pFree[i];
    for ( i = 0; i < nBound; i++ )
        pOrder[pos++] = pBound[i];
    for ( i = 0; i < nShared; i++ )
        pOrder[pos++] = pShared[i];
    assert( pos == n );
    Abc_TtCopy( Buf, pTruth, nWords, 0 );
    Abc_TtPermute( Buf, pOrder, n );
    // slice the cofactors over Shared and Bound
    MaskF = ((word)1 << nFbits) - 1;
    for ( s = 0; s < nSbits; s++ )
    {
        nKinds[s] = 0;
        for ( b = 0; b < nBbits; b++ )
        {
            word Slice;
            idx = (b << nFree) | (s << (nFree + nBound));
            Slice = Buf[idx>>6] >> (idx & 63);
            if ( (idx & 63) + nFbits > 64 )
                Slice |= Buf[(idx>>6)+1] << (64 - (idx & 63));
            Slice &= MaskF;
            if ( nKinds[s] == 0 )
            {
                Slice0[s] = Slice;
                nKinds[s] = 1;
                fG1 = 0;
            }
            else if ( Slice == Slice0[s] )
                fG1 = 0;
            else if ( nKinds[s] == 1 )
            {
                Slice1[s] = Slice;
                nKinds[s] = 2;
                fG1 = 1;
            }
            else if ( Slice == Slice1[s] )
                fG1 = 1;
            else
                return 0;
            if ( fG1 )
                TruthG |= (word)1 << (b | (s << nBound));
        }
    }
    // build the suffix truth over [Free, Shared, g]
    for ( s = 0; s < nSbits; s++ )
    {
        word SliceX = (nKinds[s] == 2) ? Slice1[s] : Slice0[s];
        for ( f = 0; f < nFbits; f++ )
        {
            if ( (Slice0[s] >> f) & 1 )
                TruthH |= (word)1 << (f | (s << nFree));
            if ( (SliceX >> f) & 1 )
                TruthH |= (word)1 << (f | (s << nFree) | (1 << (nFree + nShared)));
        }
    }
    // minimize the pins of g and h
    for ( i = 0; i < nBound + nShared; i++ )
        pGMap[i] = i;
    for ( i = 0; i < nFree + nShared + 1; i++ )
        pHMap[i] = i;
    nG = Abc_Tt6MinBase( &TruthG, pGMap, nBound + nShared );
    nH = Abc_Tt6MinBase( &TruthH, pHMap, nFree + nShared + 1 );
    if ( nG == 0 || nH == 0 )
        return 0;
    // h does not depend on g: the function fits in one LUT
    fHasG = 0;
    for ( i = 0; i < nH; i++ )
        if ( pHMap[i] == nFree + nShared )
            fHasG = 1;
    if ( !fHasG )
    {
        pSol->Mode = 1;
        pSol->nLeaves = nH;
        for ( i = 0; i < nH; i++ )
            pSol->pLeaves[i] = pPerm[ pHMap[i] < nFree ? pFree[pHMap[i]] : pShared[pHMap[i] - nFree] ];
        Abc_TtCopy( pSol->Truth1, &TruthH, 1, 0 );
        return 1;
    }
    pSol->Mode = 2;
    pSol->nG = nG;
    for ( i = 0; i < nG; i++ )
        pSol->pGLeaves[i] = pPerm[ pGMap[i] < nBound ? pBound[pGMap[i]] : pShared[pGMap[i] - nBound] ];
    pSol->TruthG = TruthG;
    pSol->nH = nH;
    for ( i = 0; i < nH; i++ )
    {
        if ( pHMap[i] < nFree )
            pSol->pHLeaves[i] = pPerm[ pFree[pHMap[i]] ];
        else if ( pHMap[i] < nFree + nShared )
            pSol->pHLeaves[i] = pPerm[ pShared[pHMap[i] - nFree] ];
        else
            pSol->pHLeaves[i] = -1;
    }
    pSol->TruthH = TruthH;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Enumerates the Free subset for a given Shared subset.]

***********************************************************************/
static int Abc_LutResynTryFree( Abc_LutResynSol_t * pSol, word * pTruth, int n, int * pPerm, int * pLev,
                              int nLutSize, int ReqLevel, int * pShared, int nShared, int * pAvail, int nAvail )
{
    int pFree[LUTRESYN_LEAF_MAX], pBound[LUTRESYN_LEAF_MAX], pComb[LUTRESYN_LEAF_MAX];
    int nFree, nBound, i, j, MaskF;
    for ( nFree = 0; nFree <= nLutSize - 1 - nShared && nFree <= nAvail; nFree++ )
    {
        nBound = nAvail - nFree;
        if ( nBound <= 0 || nBound > nLutSize - nShared )
            continue;
        for ( i = 0; i < nFree; i++ )
            pComb[i] = i;
        while ( 1 )
        {
            for ( MaskF = 0, i = 0; i < nFree; i++ )
            {
                pFree[i] = pAvail[pComb[i]];
                MaskF |= 1 << pFree[i];
            }
            for ( j = 0, i = 0; i < nAvail; i++ )
                if ( !((MaskF >> pAvail[i]) & 1) )
                    pBound[j++] = pAvail[i];
            assert( j == nBound );
            if ( Abc_LutResynTryPartition( pSol, pTruth, n, pPerm, pLev, ReqLevel,
                                         pFree, nFree, pBound, nBound, pShared, nShared ) )
                return 1;
            if ( nFree == 0 || !Abc_LutResynNextComb( pComb, nFree, nAvail ) )
                break;
        }
    }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Enumerates all three-way partitions for the two-LUT search.]

***********************************************************************/
static int Abc_LutResynComposeTwo( Abc_LutResynSol_t * pSol, word * pTruth, int n, int * pPerm, int * pLev, int nLutSize, int ReqLevel )
{
    int pShared[LUTRESYN_LEAF_MAX], pAvail[LUTRESYN_LEAF_MAX], pComb[LUTRESYN_LEAF_MAX];
    int nShared, i, m, MaskF;
    if ( nLutSize > 6 )
        return 0;
    for ( nShared = 0; nShared <= nLutSize - 1 && nShared <= n; nShared++ )
    {
        if ( nShared == 0 )
        {
            for ( m = 0; m < n; m++ )
                pAvail[m] = m;
            if ( Abc_LutResynTryFree( pSol, pTruth, n, pPerm, pLev, nLutSize, ReqLevel, pShared, 0, pAvail, n ) )
                return 1;
            continue;
        }
        for ( i = 0; i < nShared; i++ )
            pComb[i] = i;
        while ( 1 )
        {
            for ( i = 0; i < nShared; i++ )
                pShared[i] = pComb[i];
            for ( MaskF = 0, i = 0; i < nShared; i++ )
                MaskF |= 1 << pShared[i];
            for ( m = 0, i = 0; i < n; i++ )
                if ( !((MaskF >> i) & 1) )
                    pAvail[m++] = i;
            if ( Abc_LutResynTryFree( pSol, pTruth, n, pPerm, pLev, nLutSize, ReqLevel, pShared, nShared, pAvail, m ) )
                return 1;
            if ( !Abc_LutResynNextComb( pComb, nShared, n ) )
                break;
        }
    }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Decomposes the cone truth table into one or two LUTs.]

***********************************************************************/
static int Abc_LutResynCompose( Abc_LutResynCacheMgr_t * pCache, Abc_LutResynSol_t * pSol, word * pTruth, int n, Vec_Ptr_t * vLeaves, int nLutSize, int ReqLevel, int nMaxLuts )
{
    word Buf[LUTRESYN_WORD_MAX];
    int pPerm[16], pLevEss[16], pLevIn[LUTRESYN_LEAF_MAX];
    unsigned MaskCrit;
    int nWords = Abc_TtWordNum( n );
    int nEss, i, MaxLev, Lev;
    pSol->Mode = 0;
    if ( n > LUTRESYN_LEAF_MAX )
        return 0;
    for ( i = 0; i < n; i++ )
        pLevIn[i] = Abc_ObjLevel( (Abc_Obj_t *)Vec_PtrEntry(vLeaves, i) );
    Abc_TtCopy( Buf, pTruth, nWords, 0 );
    for ( i = 0; i < n; i++ )
        pPerm[i] = i;
    nEss = Abc_TtMinBase( Buf, pPerm, n, n );
    if ( nEss == 0 )
        return 0;
    // two bits per essential leaf: 0 = level <= ReqLevel-3,
    // 1 = level == ReqLevel-2, 2 = level == ReqLevel-1
    // (the third class no longer matters now that the chain decomposition is
    // gone, but keeping it costs nothing and leaves the key self-contained)
    MaskCrit = 0;
    for ( i = 0; i < nEss; i++ )
    {
        pLevEss[i] = pLevIn[pPerm[i]];
        if ( pLevEss[i] > ReqLevel - 1 )
            return 0;
        if ( pLevEss[i] == ReqLevel - 1 )
            MaskCrit |= 3 << (2 * i);
        else if ( pLevEss[i] == ReqLevel - 2 )
            MaskCrit |= 1 << (2 * i);
    }
    {
        Abc_LutResynSol_t * pOld = Abc_LutResynCacheLookup( pCache, pTruth, n, MaskCrit );
        if ( pOld && pOld->Mode == 0 )
            return 0;
        if ( pOld )
        {
            *pSol = *pOld;
            return 1;
        }
    }
    if ( nEss <= nLutSize )
    {
        MaxLev = -1;
        for ( i = 0; i < nEss; i++ )
        {
            Lev = pLevEss[i];
            MaxLev = Abc_MaxInt( MaxLev, Lev );
        }
        if ( MaxLev + 1 > ReqLevel )
            return 0;
        pSol->Mode = 1;
        pSol->nLeaves = nEss;
        for ( i = 0; i < nEss; i++ )
            pSol->pLeaves[i] = pPerm[i];
        Abc_TtCopy( pSol->Truth1, Buf, Abc_TtWordNum(nEss), 0 );
        Abc_LutResynCacheInsert( pCache, pTruth, n, MaskCrit, pSol );
        return 1;
    }
    if ( nMaxLuts >= 2 && Abc_LutResynComposeTwo( pSol, Buf, nEss, pPerm, pLevEss, nLutSize, ReqLevel ) )
    {
        Abc_LutResynCacheInsert( pCache, pTruth, n, MaskCrit, pSol );
        return 1;
    }
    Abc_LutResynCacheInsert( pCache, pTruth, n, MaskCrit, pSol );
    return 0;
}

/**Function*************************************************************

  Synopsis    [Rewrites the cone to the decomposition found.]

***********************************************************************/
static void Abc_LutResynCommit( Abc_Ntk_t * pNtk, Abc_Obj_t * pRoot, Vec_Ptr_t * vCone, Vec_Ptr_t * vLeaves, Abc_LutResynSol_t * pSol, Vec_Vec_t * vLevels, Vec_Int_t * vLeafIds )
{
    Hop_Man_t * pMan = (Hop_Man_t *)pNtk->pManFunc;
    unsigned KitTruth[2 * LUTRESYN_WORD_MAX];
    Abc_Obj_t * pObj, * pBound = NULL;
    int i, k;

    if ( pSol->Mode == 1 )
    {
        Abc_ObjRemoveFanins( pRoot );
        for ( i = 0; i < pSol->nLeaves; i++ )
            Abc_ObjAddFanin( pRoot, (Abc_Obj_t *)Vec_PtrEntry(vLeaves, pSol->pLeaves[i]) );
        Abc_LutResynToKit( pSol->Truth1, pSol->nLeaves, KitTruth );
        pRoot->pData = Kit_TruthToHop( pMan, KitTruth, pSol->nLeaves, NULL );
    }
    else
    {
        pBound = Abc_NtkCreateNode( pNtk );
        for ( i = 0; i < pSol->nG; i++ )
            Abc_ObjAddFanin( pBound, (Abc_Obj_t *)Vec_PtrEntry(vLeaves, pSol->pGLeaves[i]) );
        Abc_ObjSetLevel( pBound, Abc_ObjLevelNew(pBound) );
        Abc_LutResynToKit( &pSol->TruthG, pSol->nG, KitTruth );
        pBound->pData = Kit_TruthToHop( pMan, KitTruth, pSol->nG, NULL );

        Abc_ObjRemoveFanins( pRoot );
        for ( i = 0; i < pSol->nH; i++ )
            Abc_ObjAddFanin( pRoot, pSol->pHLeaves[i] == -1 ? pBound :
                                   (Abc_Obj_t *)Vec_PtrEntry(vLeaves, pSol->pHLeaves[i]) );
        Abc_LutResynToKit( &pSol->TruthH, pSol->nH, KitTruth );
        pRoot->pData = Kit_TruthToHop( pMan, KitTruth, pSol->nH, NULL );
    }
    // delete the cone nodes that lost all their fanouts
    for ( ;; )
    {
        int fProgress = 0;
        for ( k = 1; k < Vec_PtrSize(vCone); k++ )
        {
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, k );
            if ( pObj == NULL || Abc_ObjFanoutNum(pObj) > 0 )
                continue;
            Abc_NtkDeleteObj( pObj );
            Vec_PtrWriteEntry( vCone, k, NULL );
            fProgress = 1;
        }
        if ( !fProgress )
            break;
    }
    // update the forward levels
    Abc_NtkUpdateLevel( pRoot, vLevels );
    // update the reverse levels
    if ( pBound )
        Abc_NtkUpdateReverseLevel( pBound, vLevels );
    // remove the leaves that became dangling.  The recursive delete can free a
    // leaf that comes later in vLeaves, so the leaf ids are copied out first
    // and each id is resolved through the object array, where a freed object
    // shows up as NULL.
    if ( vLeafIds )
    {
        Vec_IntClear( vLeafIds );
        for ( i = 0; i < Vec_PtrSize(vLeaves); i++ )
        {
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, i );
            Vec_IntPush( vLeafIds, Abc_ObjIsNode(pObj) ? Abc_ObjId(pObj) : -1 );
        }
    }
    for ( i = 0; i < Vec_PtrSize(vLeaves); i++ )
    {
        if ( vLeafIds )
            pObj = Vec_IntEntry(vLeafIds, i) < 0 ? NULL : Abc_NtkObj( pNtk, Vec_IntEntry(vLeafIds, i) );
        else
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vLeaves, i );
        if ( pObj && Abc_ObjIsNode(pObj) && Abc_ObjFanoutNum(pObj) == 0 )
            Abc_NtkDeleteObj_rec( pObj, 1 );
    }
}

/**Function*************************************************************

  Synopsis    [Counts the absorbed nodes with fanouts outside the cone.]

***********************************************************************/
static int Abc_LutResynConeExtNum( Vec_Ptr_t * vCone )
{
    int i, nExt = 0;
    for ( i = 1; i < Vec_PtrSize(vCone); i++ )
        nExt += Abc_LutResynLeafOutside( vCone, (Abc_Obj_t *)Vec_PtrEntry(vCone, i) ) > 0;
    return nExt;
}

/**Function*************************************************************

  Synopsis    [Marks the cone nodes that stay in the network.]

  Description [A cone node stays when it has a fanout outside the cone
  or when one of its fanouts stays. The root is rewired, so it never
  keeps its old fanins alive and is not marked.]

***********************************************************************/
static void Abc_LutResynConeAliveFlags( Vec_Ptr_t * vCone, int * pAlive )
{
    int nCone = Vec_PtrSize( vCone );
    int i, k, iFanout, fChange;
    for ( i = 0; i < nCone; i++ )
    {
        Abc_Obj_t * pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, i );
        pAlive[i] = 0;
        for ( k = 0; k < Abc_ObjFanoutNum(pObj); k++ )
            if ( Vec_PtrFind( vCone, Abc_ObjFanout(pObj, k) ) == -1 )
            {
                pAlive[i] = 1;
                break;
            }
    }
    pAlive[0] = 0;
    do {
        fChange = 0;
        for ( i = 1; i < nCone; i++ )
        {
            Abc_Obj_t * pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, i );
            if ( pAlive[i] )
                continue;
            for ( k = 0; k < Abc_ObjFanoutNum(pObj); k++ )
            {
                iFanout = Vec_PtrFind( vCone, Abc_ObjFanout(pObj, k) );
                if ( iFanout >= 0 && pAlive[iFanout] )
                {
                    pAlive[i] = 1;
                    fChange = 1;
                    break;
                }
            }
        }
    } while ( fChange );
}

/**Function*************************************************************

  Synopsis    [Tries to reduce the cone rooted at pRoot.]

  Description [Returns 1 if the network was changed and the number of
  removed nodes is added to pnSaved together with the area gain.]

***********************************************************************/
static int Abc_LutResynTryCone( Abc_LutResynCacheMgr_t * pCache, Abc_Ntk_t * pNtk, Abc_Obj_t * pRoot, Vec_Ptr_t * vCone, Vec_Ptr_t * vLeaves, int nLutSize, int nMaxLuts, If_LibLut_t * pLutLib, Vec_Vec_t * vLevels, int * pnSaved, float * pfGain, int * pModeCnt )
{
    Abc_LutResynSol_t Sol;
    word * pStore, ConeTruth[LUTRESYN_WORD_MAX];
    int pAlive[LUTRESYN_CONE_MAX];
    Vec_Int_t * vLeafIds;
    int n, nCone, nDead, nWords, i, fOk;
    int nNodesBefore, ReqLevel;
    float OldArea = 0.0, NewArea = 0.0;

    nCone = Vec_PtrSize( vCone );
    n = Vec_PtrSize( vLeaves );
    if ( nCone < 2 || n == 0 || n > LUTRESYN_LEAF_MAX )
        return 0;
    nWords = Abc_TtWordNum( n );
    pStore = ABC_ALLOC( word, (n + nCone) * nWords );
    fOk = Abc_LutResynTruthCone( pNtk, vCone, vLeaves, pStore, ConeTruth );
    ABC_FREE( pStore );
    if ( !fOk )
        return 0;
    ReqLevel = Abc_ObjRequiredLevel( pRoot );
    fOk = Abc_LutResynCompose( pCache, &Sol, ConeTruth, n, vLeaves, nLutSize, ReqLevel, nMaxLuts );
    if ( !fOk )
        return 0;
    Abc_LutResynConeAliveFlags( vCone, pAlive );
    nDead = 1;
    for ( i = 1; i < nCone; i++ )
        nDead += !pAlive[i];
    // without a LUT library, the only gain is a smaller LUT count
    if ( pLutLib == NULL && nDead <= Sol.Mode )
        return 0;
    if ( pLutLib )
    {
        for ( i = 0; i < nCone; i++ )
        {
            Abc_Obj_t * pObj = (Abc_Obj_t *)Vec_PtrEntry( vCone, i );
            if ( Abc_ObjFaninNum(pObj) > pLutLib->LutMax )
                return 0;
            if ( i == 0 || !pAlive[i] )
                OldArea += pLutLib->pLutAreas[Abc_ObjFaninNum(pObj)];
        }
        if ( Sol.Mode == 1 )
            NewArea = pLutLib->pLutAreas[Sol.nLeaves];
        else
            NewArea = pLutLib->pLutAreas[Sol.nG] + pLutLib->pLutAreas[Sol.nH];
        if ( OldArea <= NewArea + 1e-6 )
            return 0;
    }
    pModeCnt[Sol.Mode]++;
    nNodesBefore = Abc_NtkNodeNum( pNtk );
    vLeafIds = Vec_IntAlloc( n );
    Abc_LutResynCommit( pNtk, pRoot, vCone, vLeaves, &Sol, vLevels, vLeafIds );
    Vec_IntFree( vLeafIds );
    *pnSaved = nNodesBefore - Abc_NtkNodeNum( pNtk );
    *pfGain = OldArea - NewArea;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Tries the greedy cone and the DFS candidates.]

  Description [Tries the greedy cone collected with the given budget,
  then a bounded number of alternative cones collected by the bounded
  DFS. A pipeline with nMaxExt > 0 is skipped when the greedy cone did
  not absorb a node with outside fanouts, because then it repeats the
  plain pipeline.]

***********************************************************************/
static int Abc_LutResynTryPipeline( Abc_LutResynCacheMgr_t * pCache, Abc_Ntk_t * pNtk, Abc_Obj_t * pRoot, int nLutSize, int nMaxLuts, int nMaxExt, If_LibLut_t * pLutLib, Vec_Vec_t * vLevels, int * pnSaved, float * pfGain, int * pModeCnt, int * pnCutsTried, int * pnCutsUsed )
{
    Vec_Ptr_t * vCone = Vec_PtrAlloc( LUTRESYN_CONE_MAX );
    Vec_Ptr_t * vLeaves = Vec_PtrAlloc( LUTRESYN_LEAF_MAX );
    Abc_LutResynCone_t Cands[LUTRESYN_CUT_CAND_MAX];
    int nCands, i, k, nTried = 0, fOk = 0, fCol;
    fCol = Abc_LutResynCollectCone( pRoot, nLutSize, nMaxExt, vCone, vLeaves );
    fCol = fCol && ( nMaxExt == 0 || Abc_LutResynConeExtNum(vCone) > 0 );
    if ( fCol &&
         Abc_LutResynTryCone( pCache, pNtk, pRoot, vCone, vLeaves, nLutSize, nMaxLuts, pLutLib, vLevels, pnSaved, pfGain, pModeCnt ) )
    {
        fOk = 1;
        goto cleanup;
    }
    nCands = Abc_LutResynCollectCuts( pRoot, nLutSize, nMaxExt, Cands );
    qsort( Cands, nCands, sizeof(Abc_LutResynCone_t), Abc_LutResynConeCompare );
    // keep only the largest cone for every leaf set
    for ( i = 0; i < nCands; i++ )
    {
        for ( k = 0; k < i; k++ )
            if ( Cands[k].vCone && Abc_LutResynConeSameLeaves( &Cands[i], &Cands[k] ) )
                break;
        if ( k < i )
        {
            Vec_PtrFree( Cands[i].vCone );
            Vec_PtrFree( Cands[i].vLeaves );
            Cands[i].vCone = NULL;
        }
    }
    for ( i = 0; i < nCands && nTried < LUTRESYN_CUT_TRY_MAX; i++ )
    {
        if ( Cands[i].vCone == NULL )
            continue;
        nTried++;
        if ( Abc_LutResynTryCone( pCache, pNtk, pRoot, Cands[i].vCone, Cands[i].vLeaves, nLutSize, nMaxLuts, pLutLib, vLevels, pnSaved, pfGain, pModeCnt ) )
        {
            fOk = 1;
            (*pnCutsUsed)++;
            break;
        }
    }
    *pnCutsTried += nTried;
    for ( i = 0; i < nCands; i++ )
        if ( Cands[i].vCone )
        {
            Vec_PtrFree( Cands[i].vCone );
            Vec_PtrFree( Cands[i].vLeaves );
        }
cleanup:
    Vec_PtrFree( vCone );
    Vec_PtrFree( vLeaves );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Tries to reduce the cone rooted at pRoot.]

  Description [Runs the plain pipeline first and repeats it with the
  outside-fanout budget only when the plain one fails, so the outside
  nodes never preempt a rewrite that the plain pipeline would accept.
  Returns 1 if the network was changed and the number of removed nodes
  is added to pnSaved with the area gain.]

***********************************************************************/
static int Abc_LutResynTryRoot( Abc_LutResynCacheMgr_t * pCache, Abc_Ntk_t * pNtk, Abc_Obj_t * pRoot, int nLutSize, int nMaxLuts, int nMaxExt, If_LibLut_t * pLutLib, Vec_Vec_t * vLevels, int * pnSaved, float * pfGain, int * pModeCnt, int * pnCutsTried, int * pnCutsUsed )
{
    *pnSaved = 0;
    *pfGain = 0.0;
    if ( Abc_LutResynTryPipeline( pCache, pNtk, pRoot, nLutSize, nMaxLuts, 0, pLutLib, vLevels, pnSaved, pfGain, pModeCnt, pnCutsTried, pnCutsUsed ) )
        return 1;
    if ( nMaxExt > 0 && Abc_LutResynTryPipeline( pCache, pNtk, pRoot, nLutSize, nMaxLuts, nMaxExt, pLutLib, vLevels, pnSaved, pfGain, pModeCnt, pnCutsTried, pnCutsUsed ) )
        return 1;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Reduces the LUT count by remapping fanout-free cones.]

  Description [Runs nRounds passes over the network in the reverse
  topological order. The timing is protected by the required levels,
  which allow LUTs to grow by at most nGrowthLevel levels. Up to
  nMaxExtLuts nodes with fanouts outside the cone can be absorbed into
  the cone; they stay in the network for their other fanouts. If a LUT
  library is given, the replacement must strictly reduce the total LUT
  area. Returns the number of removed nodes.]

***********************************************************************/
int Abc_NtkLutResyn( Abc_Ntk_t * pNtk, int nLutSize, int nRounds, int nGrowthLevel, int nMaxLuts, int nMaxExtLuts, int fVerbose, If_LibLut_t * pLutLib, float * pfAreaGain )
{
    Vec_Ptr_t * vNodes = NULL;
    Vec_Int_t * vIds;
    Vec_Vec_t * vLevels;
    Abc_LutResynCacheMgr_t Cache;
    Abc_Obj_t * pRoot;
    int i, r, nSaved, nRoundSaved, nTotal = 0;
    int nLevelMax, nCutsTried, nCutsUsed;
    int ModeCnt[3];
    float Gain, GainRound, GainTotal = 0.0;

    if ( pfAreaGain )
        *pfAreaGain = 0.0;
    assert( Abc_NtkIsLogic(pNtk) && Abc_NtkHasAig(pNtk) );
    // a replacement LUT wider than the library has no area entry, so it
    // would be counted as free; cap the search to the library's width
    if ( pLutLib && nLutSize > pLutLib->LutMax )
        nLutSize = pLutLib->LutMax;
    memset( &Cache, 0, sizeof(Cache) );
    Cache.pTable = ABC_CALLOC( Abc_LutResynCache_t, LUTRESYN_CACHE_SIZE );
    vLevels = Vec_VecAlloc( 1000 );
    nLevelMax = Abc_NtkLevel( pNtk ) + nGrowthLevel;
    for ( r = 0; r < nRounds; r++ )
    {
        Abc_NtkStartReverseLevels( pNtk, nLevelMax - Abc_NtkLevel(pNtk) );
        vNodes = Abc_NtkDfsReverse( pNtk );
        vIds = Vec_IntAlloc( Vec_PtrSize(vNodes) );
        Vec_PtrForEachEntry( Abc_Obj_t *, vNodes, pRoot, i )
            Vec_IntPush( vIds, Abc_ObjId(pRoot) );
        Vec_PtrFree( vNodes );
        vNodes = NULL;

        nRoundSaved = 0;
        GainRound = 0.0;
        nCutsTried = nCutsUsed = 0;
        ModeCnt[0] = ModeCnt[1] = ModeCnt[2] = 0;
        for ( i = 0; i < Vec_IntSize(vIds); i++ )
        {
            pRoot = Abc_NtkObj( pNtk, Vec_IntEntry(vIds, i) );
            if ( pRoot == NULL || !Abc_ObjIsNode(pRoot) || pRoot->pData == NULL )
                continue;
            if ( Abc_ObjFaninNum(pRoot) < 2 )
                continue;
            if ( Abc_LutResynTryRoot( &Cache, pNtk, pRoot, nLutSize, nMaxLuts, nMaxExtLuts, pLutLib, vLevels, &nSaved, &Gain, ModeCnt, &nCutsTried, &nCutsUsed ) )
            {
                nRoundSaved += nSaved;
                GainRound += Gain;
            }
        }
        Vec_IntFree( vIds );
        Abc_NtkStopReverseLevels( pNtk );
        if ( fVerbose )
        {
            if ( pLutLib )
                Abc_Print( 1, "Round %d: removed %d nodes, area gain %.2f (cones 1:%d 2:%d).\n",
                    r + 1, nRoundSaved, GainRound, ModeCnt[1], ModeCnt[2] );
            else
                Abc_Print( 1, "Round %d: removed %d nodes (cones 1:%d 2:%d).\n",
                    r + 1, nRoundSaved, ModeCnt[1], ModeCnt[2] );
            if ( nCutsTried )
                Abc_Print( 1, "    Extra cuts tried %d, accepted %d.\n", nCutsTried, nCutsUsed );
        }
        nTotal += nRoundSaved;
        GainTotal += GainRound;
        if ( nRoundSaved == 0 )
            break;
    }
    Vec_VecFree( vLevels );
    if ( pfAreaGain )
        *pfAreaGain = GainTotal;
    ABC_FREE( Cache.pTable );
    return nTotal;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END