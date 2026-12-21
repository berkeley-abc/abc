/**CFile****************************************************************

  FileName    [giaSimCompact.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Cache-sized exhaustive simulation of dual-output miters.]

  Author      [Aleksandr Andriasyan]

  Date        [Ver. 1.0. Started - December 21, 2026.]

***********************************************************************/

#include "gia.h"
#include "misc/util/utilTruth.h"

ABC_NAMESPACE_IMPL_START

extern Vec_Wec_t * Gia_ManComputeTfos( Gia_Man_t * p );

typedef struct Gia_CmpOp_t_ Gia_CmpOp_t;
struct Gia_CmpOp_t_
{
    word * pA, * pB, * pOut;
    word InvA, InvB;
};
typedef struct Gia_CmpPair_t_ Gia_CmpPair_t;
struct Gia_CmpPair_t_
{
    word * pA, * pB;
    word Phase;
    int iPo;
};
typedef struct Gia_CmpPlan_t_ Gia_CmpPlan_t;
struct Gia_CmpPlan_t_
{
    word * pInput;
    Gia_CmpOp_t * pOps;
    Gia_CmpPair_t * pPairs;
    int nOps, nPairs;
};

/**Function*************************************************************

  Synopsis    [Compiles a full pass or the affected gates and output pairs of one input.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Gia_CmpPrepare( Gia_Man_t * p, Gia_CmpPlan_t * pPlan, Vec_Int_t * vCone, word * pData, int nWords )
{
    int i, Id, n = Gia_ManObjNum(p), nPairs = Gia_ManCoNum(p)/2;
    int nEntries = vCone ? Vec_IntSize(vCone) : n + nPairs;
    if ( vCone )
        pPlan->pInput = pData + nWords * Vec_IntEntry(vCone, 0);
    pPlan->pOps = ABC_ALLOC( Gia_CmpOp_t, Abc_MinInt(nEntries, n) );
    pPlan->pPairs = ABC_ALLOC( Gia_CmpPair_t, Abc_MinInt(nEntries, nPairs) );
    if ( !pPlan->pOps || !pPlan->pPairs )
        return 0;
    for ( i = vCone != NULL; i < nEntries; i++ )
    {
        Id = vCone ? Vec_IntEntry(vCone, i) : i;
        if ( Id < n )
        {
            Gia_Obj_t * pObj = Gia_ManObj( p, Id );
            Gia_CmpOp_t * q;
            if ( !Gia_ObjIsAnd(pObj) )
                continue;
            q = pPlan->pOps + pPlan->nOps++;
            q->pA   = pData + nWords * Gia_ObjFaninId0(pObj, Id);
            q->pB   = pData + nWords * Gia_ObjFaninId1(pObj, Id);
            q->pOut = pData + nWords * Id;
            q->InvA = Gia_ObjFaninC0(pObj) ? ~(word)0 : 0;
            q->InvB = Gia_ObjFaninC1(pObj) ? ~(word)0 : 0;
        }
        else
        {
            Gia_CmpPair_t * q = pPlan->pPairs + pPlan->nPairs++;
            Gia_Obj_t * a = Gia_ManCo( p, 2*(Id-n) );
            Gia_Obj_t * b = Gia_ManCo( p, 2*(Id-n)+1 );
            q->pA = pData + nWords * Gia_ObjFaninId0(a, Gia_ObjId(p, a));
            q->pB = pData + nWords * Gia_ObjFaninId0(b, Gia_ObjId(p, b));
            q->Phase = Gia_ObjFaninC0(a) == Gia_ObjFaninC0(b) ? 0 : ~(word)0;
            q->iPo = Id - n;
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Updates a block of assignments and returns the first differing output pair.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Gia_CmpEvaluate( Gia_CmpPlan_t * pPlan, int nWords, int * piBit )
{
    int i, w;
    for ( i = 0; i < pPlan->nOps; i++ )
    {
        Gia_CmpOp_t * q = pPlan->pOps + i;
        word * a = q->pA, * b = q->pB, * d = q->pOut;
        word m = q->InvA, n = q->InvB;
        for ( w = 0; w+3 < nWords; w += 4 )
        {
            d[w]   = (a[w]   ^ m) & (b[w]   ^ n);
            d[w+1] = (a[w+1] ^ m) & (b[w+1] ^ n);
            d[w+2] = (a[w+2] ^ m) & (b[w+2] ^ n);
            d[w+3] = (a[w+3] ^ m) & (b[w+3] ^ n);
        }
        for ( ; w < nWords; w++ )
            d[w] = (a[w] ^ m) & (b[w] ^ n);
    }
    for ( i = 0; i < pPlan->nPairs; i++ )
    {
        Gia_CmpPair_t * q = pPlan->pPairs + i;
        for ( w = 0; w < nWords; w++ )
        {
            word Diff = q->pA[w] ^ q->pB[w] ^ q->Phase;
            if ( Diff )
            {
                *piBit = 64*w + Abc_Tt6FirstBit(Diff);
                return q->iPo;
            }
        }
    }
    return -1;
}

/**Function*************************************************************

  Synopsis    [Enumerates a dual-output AND miter and replays a mismatch in original CI order.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Gia_ManCheckSimCompact( Gia_Man_t * p, int K, int nTimeOut, int fVerbose )
{
    Gia_CmpPlan_t Plans[41] = {{0}};
    int i, w, iBit = 0, Ret = -1, nWords, nVars = Gia_ManCiNum(p);
    int nObjs = Gia_ManObjNum(p), nActive = nVars;
    word r, nRounds, * pData;
    Vec_Wec_t * vCones;
    Vec_Ptr_t * vTruths;
    abctime clk = Abc_Clock();
    Abc_CexFreeP( &p->pCexComb );
    if ( nVars > 40 || K < 6 || K > 16 || Gia_ManRegNum(p) || (Gia_ManCoNum(p) & 1) ||
         Gia_ManXorNum(p) || Gia_ManMuxNum(p) || Gia_ManBufNum(p) )
        return -1;
    if ( !Gia_ManCoNum(p) )
        return 1;
    K = Abc_MaxInt( 6, Abc_MinInt(K, nVars) );
    nWords = Abc_Truth6WordNum( K );
    if ( nObjs > ABC_INT_MAX / nWords || nObjs > ABC_INT_MAX - Gia_ManCoNum(p)/2 ||
         (size_t)nObjs > (size_t)-1 / (sizeof(word)*nWords) ||
         (size_t)nObjs > (size_t)-1 / sizeof(Gia_CmpOp_t) )
        return -1;
    pData = ABC_CALLOC( word, (size_t)nObjs * nWords );
    if ( pData == NULL )
        return -1;
    // Pack the largest cones. Gray traversal toggles the smallest cone most often.
    vCones = Gia_ManComputeTfos( p );
    // A cone containing just its CI cannot affect any output pair.
    while ( nActive && Vec_IntSize(Vec_WecEntry(vCones, nActive-1)) == 1 )
        nActive--;
    nRounds = (word)1 << Abc_MaxInt(0, nActive - K);
    vTruths = Vec_PtrAllocTruthTables( K );
    for ( i = 0; i < Abc_MinInt(K, nActive); i++ )
        memcpy( pData + nWords * Vec_IntEntry(Vec_WecEntry(vCones, i), 0),
                Vec_PtrEntry(vTruths, i), sizeof(word) * nWords );
    Vec_PtrFree( vTruths );
    for ( i = K; i < nActive; i++ )
        if ( !Gia_CmpPrepare(p, Plans+i, Vec_WecEntry(vCones, i), pData, nWords) )
            goto cleanup;
    if ( !Gia_CmpPrepare(p, Plans+nActive, NULL, pData, nWords) )
        goto cleanup;
    if ( fVerbose )
        Abc_Print( 1, "Compact simulation: K = %d, blocks = %llu, data = %.2f MiB.\n",
            K, (unsigned long long)nRounds, (double)nObjs*nWords*sizeof(word)/(1<<20) );
    for ( r = 0; r < nRounds; r++ )
    {
        Gia_CmpPlan_t * pPlan = Plans + nActive;
        int iPo;
        if ( nTimeOut && Abc_Clock() - clk >= (abctime)nTimeOut * CLOCKS_PER_SEC )
            goto cleanup;
        if ( r )
        {
            pPlan -= 1 + Abc_Tt6FirstBit(r);
            for ( w = 0; w < nWords; w++ )
                pPlan->pInput[w] = ~pPlan->pInput[w];
        }
        iPo = Gia_CmpEvaluate( pPlan, nWords, &iBit );
        if ( iPo >= 0 )
        {
            Abc_Cex_t * pCex = Abc_CexAlloc( 0, nVars, 1 );
            pCex->iPo = iPo;
            for ( i = 0; i < nVars; i++ )
                if ( Abc_TtGetBit(pData + nWords * Gia_ManCiIdToId(p, i), iBit) )
                    Abc_InfoSetBit( pCex->pData, i );
            if ( Gia_ManVerifyCex(p, pCex, 1) )
                p->pCexComb = pCex, Ret = 0;
            else
                Abc_CexFree( pCex );
            goto cleanup;
        }
    }
    Ret = 1;
cleanup:
    Vec_WecFree( vCones );
    for ( i = 0; i <= nVars; i++ )
    {
        ABC_FREE( Plans[i].pOps );
        ABC_FREE( Plans[i].pPairs );
    }
    ABC_FREE( pData );
    return Ret;
}

ABC_NAMESPACE_IMPL_END
