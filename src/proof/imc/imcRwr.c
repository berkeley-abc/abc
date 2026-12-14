/**CFile****************************************************************

  FileName    [imcRwr.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [Bounded BDD and SAT simplification of interpolants.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imcRwr.c,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

#include "imcInt.h"
#include "proof/dch/dch.h"
#ifdef ABC_USE_CUDD
#include "bdd/extrab/extraBdd.h"
#include "misc/st/st.h"
#endif

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

#ifdef ABC_USE_CUDD

/**Function*************************************************************

  Synopsis    [Converts a BDD to a hashed GIA using memoized node literals.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_BddToGia_rec( Gia_Man_t * p, DdNode * bFunc, st__table * tNodes, Vec_Int_t * vVars )
{
    DdNode * bNode = Cudd_Regular(bFunc);
    char * pEntry;
    int Lit;
    if ( st__lookup(tNodes, (char *)bNode, &pEntry) )
        return Abc_Ptr2Int(pEntry) ^ Cudd_IsComplement(bFunc);
    Lit = Gia_ManHashMux( p, Gia_Obj2Lit(p, Gia_ManCi(p, Vec_IntEntry(vVars, Cudd_NodeReadIndex(bNode)))),
        Imc_BddToGia_rec(p, Cudd_T(bNode), tNodes, vVars),
        Imc_BddToGia_rec(p, Cudd_E(bNode), tNodes, vVars) );
    st__insert( tNodes, (char *)bNode, (char *)Abc_Int2Ptr(Lit) );
    return Lit ^ Cudd_IsComplement(bFunc);
}

/**Function*************************************************************

  Synopsis    [Releases a BDD value after its last AIG reference is consumed.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_BddDeref( Gia_Man_t * p, DdManager * dd, Vec_Ptr_t * vNodes, int Id )
{
    if ( Gia_ObjRefDecId(p, Id) )
        return;
    Cudd_RecursiveDeref( dd, (DdNode *)Vec_PtrEntry(vNodes, Id) );
    Vec_PtrWriteEntry( vNodes, Id, NULL );
}

#endif

/**Function*************************************************************

  Synopsis    [Returns an equivalent smaller AIG, or NULL.]

  Description [Limits both BDD growth and the time spent on a frontier.
  Failure leaves the original interpolant available for AIG rewriting.]

  SideEffects [Uses the AIG reference counts.]

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Imc_ManRewriteBdd( Gia_Man_t * p, int nLimit, abctime TimeStop )
{
#ifdef ABC_USE_CUDD
    DdManager * dd;
    DdNode * bFunc, * bFunc0, * bFunc1;
    Gia_Man_t * pNew = NULL, * pResult = NULL;
    Gia_Obj_t * pObj;
    Vec_Ptr_t * vNodes;
    Vec_Int_t * vVars;
    st__table * tNodes;
    abctime TimeBdd = TimeStop;
    int i, k, Headroom, * pRefsSave;
    if ( nLimit <= 4 || Gia_ManAndNum(p) < 100 )
        return NULL;
    pRefsSave = p->pRefs;
    p->pRefs = NULL;
    Gia_ManCreateRefs( p );
    vVars = Vec_IntAlloc( 64 );
    Gia_ManForEachCi( p, pObj, i )
        if ( Gia_ObjRefNum(p, pObj) )
            Vec_IntPush( vVars, i );
    // Interpolants retain the full register interface, although a frontier
    // often depends on only a few registers. Bound the actual support.
    if ( nLimit <= Vec_IntSize(vVars) + 4 || Vec_IntSize(vVars) > 512 )
        goto free_refs;
    dd = Cudd_Init( Vec_IntSize(vVars), 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0 );
    Cudd_SetMaxLive( dd, nLimit );
    Cudd_SetSiftMaxSwap( dd, 10000 );
    // This bundled CUDD predates Cudd_SetTimeLimit. Its recursive AND
    // checks TimeStop. Reordering has no equivalent bound in this version.
    dd->TimeStop = TimeBdd;
    Cudd_AutodynDisable( dd );
    vNodes = Vec_PtrStart( Gia_ManObjNum(p) );
    Vec_PtrWriteEntry( vNodes, 0, Cudd_ReadLogicZero(dd) );
    Cudd_Ref( Cudd_ReadLogicZero(dd) );
    Vec_IntForEachEntry( vVars, i, k )
    {
        pObj = Gia_ManCi(p, i);
        bFunc = Cudd_bddIthVar( dd, k );
        Cudd_Ref( bFunc );
        Vec_PtrWriteEntry( vNodes, Gia_ObjId(p, pObj), bFunc );
    }
    Gia_ManForEachAnd( p, pObj, i )
    {
        if ( Imc_ManCheckStop(TimeBdd) )
            goto finish;
        bFunc0 = Cudd_NotCond( (DdNode *)Vec_PtrEntry(vNodes, Gia_ObjFaninId0(pObj, i)), Gia_ObjFaninC0(pObj) );
        bFunc1 = Cudd_NotCond( (DdNode *)Vec_PtrEntry(vNodes, Gia_ObjFaninId1(pObj, i)), Gia_ObjFaninC1(pObj) );
        Headroom = nLimit - (int)(dd->keys - dd->dead + dd->keysZ - dd->deadZ);
        if ( Headroom < 0 )
            goto finish;
        bFunc = Cudd_bddAndLimit( dd, bFunc0, bFunc1, Headroom );
        if ( bFunc == NULL )
            goto finish;
        Cudd_Ref( bFunc );
        Vec_PtrWriteEntry( vNodes, i, bFunc );
        // Bundled CUDD checks maxLive when refilling its allocation block.
        // Also enforce the aggregate cap before releasing either operand;
        // otherwise a short-lived peak can disappear between AND calls.
        if ( (word)(dd->keys - dd->dead + dd->keysZ - dd->deadZ) > (word)nLimit )
            goto finish;
        Imc_BddDeref( p, dd, vNodes, Gia_ObjFaninId0(pObj, i) );
        Imc_BddDeref( p, dd, vNodes, Gia_ObjFaninId1(pObj, i) );
    }
    Cudd_AutodynDisable( dd );
    pObj = Gia_ManCo( p, 0 );
    bFunc = Cudd_NotCond( (DdNode *)Vec_PtrEntry(vNodes, Gia_ObjFaninId0p(p, pObj)), Gia_ObjFaninC0(pObj) );
    if ( Cudd_DagSize(bFunc) >= Gia_ManAndNum(p) )
        goto finish;
    pNew = Gia_ManStart( Gia_ManObjNum(p) );
    Gia_ManHashStart( pNew );
    Gia_ManForEachCi( p, pObj, i )
        Gia_ManAppendCi( pNew );
    tNodes = st__init_table( st__ptrcmp, st__ptrhash );
    st__insert( tNodes, (char *)Cudd_ReadOne(dd), (char *)Abc_Int2Ptr(1) );
    Gia_ManAppendCo( pNew, Imc_BddToGia_rec(pNew, bFunc, tNodes, vVars) );
    st__free_table( tNodes );
    Gia_ManHashStop( pNew );
    pResult = Gia_ManCleanup( pNew );
    if ( Gia_ManAndNum(pResult) >= Gia_ManAndNum(p) )
        Gia_ManStopP( &pResult );
finish:
    Gia_ManStopP( &pNew );
    Vec_PtrForEachEntry( DdNode *, vNodes, bFunc, i )
        if ( bFunc )
            Cudd_RecursiveDeref( dd, bFunc );
    Vec_PtrFree( vNodes );
    Cudd_Quit( dd );
free_refs:
    Vec_IntFree( vVars );
    ABC_FREE( p->pRefs );
    p->pRefs = pRefsSave;
    return pResult;
#else
    return NULL;
#endif
}

/**Function*************************************************************

  Synopsis    [Returns a smaller equivalent AIG using bounded SAT sweeping.]

  Description [Only proven equivalences are used, including when the
  sweeping deadline expires partway through the graph.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Imc_ManRewriteSat( Gia_Man_t * p, abctime TimeStop )
{
    Dch_Pars_t Pars;
    Aig_Man_t * pAig = Gia_ManToAigSimple( p ), * pTemp;
    Gia_Man_t * pResult;
    Dch_ManSetDefaultParams( &Pars );
    Pars.nBTLimit = 100;
    Pars.nWords = 4;
    // Deterministic conflict and simulation limits select the work. Only
    // the caller's overall deadline may interrupt an otherwise equal run.
    pAig->Time2Quit = TimeStop;
    Dch_ComputeEquivalences( pAig, &Pars );
    pTemp = Aig_ManDupRepr( pAig, 0 );
    pResult = Gia_ManFromAigSimple( pTemp );
    Aig_ManStop( pTemp );
    Aig_ManStop( pAig );
    if ( Gia_ManAndNum(pResult) >= Gia_ManAndNum(p) )
        Gia_ManStopP( &pResult );
    return pResult;
}

/**Function*************************************************************

  Synopsis    [Collects the negation of a short clause over state variables.]

  Description [Only clauses excluding a cube disjoint from reset zero
  are candidates. At most eight distinct literals are retained.]

***********************************************************************/
static void Imc_ManCollectHintClause( Gia_Man_t * p, int Root, Vec_Wec_t * vCubes )
{
    Vec_Int_t * vStack = Vec_IntAlloc(16), * vCube = Vec_IntAlloc(8), * vOther;
    Gia_Obj_t * pObj;
    int i, Lit, nOrs = 0, fNonInit = 0;
    Vec_IntPush(vStack, Root);
    while ( Vec_IntSize(vStack) )
    {
        Lit = Vec_IntPop(vStack);
        pObj = Gia_ManObj(p, Abc_Lit2Var(Lit));
        if ( Gia_ObjIsCi(pObj) )
        {
            Lit = Abc_Var2Lit(Gia_ObjCioId(pObj), !Abc_LitIsCompl(Lit));
            if ( Vec_IntFind(vCube, Abc_LitNot(Lit)) >= 0 ) goto finish;
            Vec_IntPushUnique(vCube, Lit);
            if ( Vec_IntSize(vCube) > 8 ) goto finish;
            if ( !Abc_LitIsCompl(Lit) ) fNonInit = 1;
        }
        else if ( Gia_ObjIsAnd(pObj) && Abc_LitIsCompl(Lit) && ++nOrs < 16 )
            Vec_IntPushTwo(vStack, Abc_LitNot(Gia_ObjFaninLit0p(p,pObj)), Abc_LitNot(Gia_ObjFaninLit1p(p,pObj)));
        else goto finish;
    }
    if ( !fNonInit ) goto finish;
    Vec_IntSort(vCube, 0);
    Vec_WecForEachLevel( vCubes, vOther, i )
        if ( Vec_IntEqual(vCube, vOther) ) goto finish;
    Vec_IntAppend(Vec_WecPushLevel(vCubes), vCube);
finish:
    Vec_IntFree(vStack);
    Vec_IntFree(vCube);
}

/**Function*************************************************************

  Synopsis    [Finds bounded clause factors of a concrete forward interpolant.]

  Description [The interpolant's inputs are the original registers.
  The recipient checks each candidate by relative induction.]

***********************************************************************/
void Imc_ManCollectHintCubes( Gia_Man_t * p, Vec_Wec_t * vCubes )
{
    Vec_Int_t * vStack;
    Gia_Obj_t * pObj;
    int Lit, nVisited = 0;
    if ( Vec_WecSize(vCubes) >= 1024 ) return;
    vStack = Vec_IntAlloc(16);
    Vec_IntPush(vStack, Gia_ObjFaninLit0p(p, Gia_ManCo(p, 0)));
    while ( Vec_IntSize(vStack) && ++nVisited < 2048 && Vec_WecSize(vCubes) < 1024 )
    {
        Lit = Vec_IntPop(vStack);
        pObj = Gia_ManObj(p, Abc_Lit2Var(Lit));
        if ( Gia_ObjIsAnd(pObj) && !Abc_LitIsCompl(Lit) )
            Vec_IntPushTwo(vStack, Gia_ObjFaninLit0p(p,pObj), Gia_ObjFaninLit1p(p,pObj));
        else Imc_ManCollectHintClause(p, Lit, vCubes);
    }
    Vec_IntFree(vStack);
}

// Simplify fanout-free cones under conditions implied by their enclosing
// ANDs. This implements the direct ODC identity in Cabodi et al., FMCAD
// 2016, Sec. III.A: a & g(a) = a & g(1). A complemented edge starts a new
// group. Shared nodes are always boundaries, never rewritten in context.
typedef struct Imc_Odc_t_
{
    Gia_Man_t * p, * pNew;
    int * pRefs;
    unsigned char * pValue;
    Vec_Int_t * vGroup, * vTrail;
} Imc_Odc_t;

/**Function*************************************************************

  Synopsis    [Collects shared inputs and complemented subgroups of an AND tree.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_OdcCollect( Imc_Odc_t * p, int Lit )
{
    int Id = Abc_Lit2Var(Lit);
    Gia_Obj_t * pObj = Gia_ManObj( p->p, Id );
    if ( p->pRefs[Id] != 1 )
        Vec_IntPush( p->vGroup, Lit );
    else if ( Abc_LitIsCompl(Lit) )
        Vec_IntPush( p->vGroup, -Id );
    else
    {
        Imc_OdcCollect( p, Gia_ObjFaninLit0(pObj, Id) );
        Imc_OdcCollect( p, Gia_ObjFaninLit1(pObj, Id) );
    }
}

/**Function*************************************************************

  Synopsis    [Rebuilds a conjunction under the enclosing groups' required literals.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_OdcGroup( Imc_Odc_t * p, int Id )
{
    Gia_Obj_t * pObj = Gia_ManObj( p->p, Id );
    int i, k, Lit, Var, nEnd, Result = 0;
    int Start = Vec_IntSize(p->vGroup), Trail = Vec_IntSize(p->vTrail);
    Imc_OdcCollect( p, Gia_ObjFaninLit0(pObj, Id) );
    Imc_OdcCollect( p, Gia_ObjFaninLit1(pObj, Id) );
    nEnd = Vec_IntSize(p->vGroup);
    // Apply all boundary literals before visiting any nested groups.
    for ( i = Start; i < nEnd; i++ )
    {
        Lit = Vec_IntEntry(p->vGroup, i);
        if ( Lit < 0 ) continue;
        Var = Abc_Lit2Var(Lit);
        if ( p->pValue[Var] )
        {
            if ( p->pValue[Var] != 1 + Abc_LitIsCompl(Lit) )
                goto finish;
            Vec_IntWriteEntry( p->vGroup, i, 1 );
            continue;
        }
        p->pValue[Var] = 1 + Abc_LitIsCompl(Lit);
        Vec_IntPush( p->vTrail, Var );
        Lit = Gia_ManObj(p->p, Var)->Value ^ Abc_LitIsCompl(Lit);
        Vec_IntWriteEntry( p->vGroup, i, Lit );
    }
    for ( i = Start; i < nEnd; i++ )
    {
        Lit = Vec_IntEntry(p->vGroup, i);
        if ( Lit >= 0 ) continue;
        Lit = Imc_OdcGroup( p, -Lit ) ^ 1;
        if ( !Lit ) goto finish;
        Vec_IntWriteEntry( p->vGroup, i, Lit );
    }
    // Pairwise reduction avoids creating deep chains in large groups.
    while ( nEnd > Start + 1 )
    {
        for ( i = k = Start; i < nEnd; i += 2 )
        {
            Lit = Vec_IntEntry(p->vGroup, i);
            if ( i + 1 < nEnd )
                Lit = Gia_ManHashAnd( p->pNew, Lit, Vec_IntEntry(p->vGroup, i+1) );
            Vec_IntWriteEntry( p->vGroup, k++, Lit );
        }
        nEnd = k;
    }
    Result = Vec_IntEntry(p->vGroup, Start);
finish:
    while ( Vec_IntSize(p->vTrail) > Trail )
        p->pValue[Vec_IntPop(p->vTrail)] = 0;
    Vec_IntShrink( p->vGroup, Start );
    return Result;
}

/**Function*************************************************************

  Synopsis    [Simplifies all output and next-state cones of a plain GIA.]

  Description [Implements direct ODC implication removal, following
  Cabodi et al., Logic Synthesis for Interpolant Circuit Compaction,
  Algorithm 1. All CO drivers are independent rewriting boundaries.]

  SideEffects [Overwrites the input object Value fields.]

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Imc_ManRewriteOdc( Gia_Man_t * pGia, abctime TimeStop )
{
    Imc_Odc_t Odc, * p = &Odc;
    Gia_Man_t * pResult = NULL;
    Gia_Obj_t * pObj;
    int i, Id0, Id1, h0, h1;
    if ( Imc_ManCheckStop(TimeStop) ) return NULL;
    p->p = pGia;
    p->pNew = Gia_ManStart( Gia_ManObjNum(pGia) );
    p->pRefs = ABC_CALLOC( int, Gia_ManObjNum(pGia) );
    p->pValue = ABC_CALLOC( unsigned char, Gia_ManObjNum(pGia) );
    p->vGroup = Vec_IntAlloc( 128 );
    p->vTrail = Vec_IntAlloc( 128 );
    Gia_ManHashStart( p->pNew );
    p->pRefs[0] = 2;
    Gia_ManConst0(pGia)->Value = 0;
    Gia_ManForEachCi( pGia, pObj, i )
    {
        p->pRefs[Gia_ObjId(pGia, pObj)] = 2;
        pObj->Value = Gia_ManAppendCi( p->pNew );
    }
    Gia_ManForEachAnd( pGia, pObj, i )
    {
        p->pRefs[Gia_ObjFaninId0(pObj, i)]++;
        p->pRefs[Gia_ObjFaninId1(pObj, i)]++;
    }
    Gia_ManForEachCo( pGia, pObj, i )
        p->pRefs[Gia_ObjFaninId0p(pGia, pObj)] = 2;
    Gia_ManForEachAnd( pGia, pObj, i )
    {
        if ( (i & 2047) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        // Internal nodes store a height, boundaries a mapped literal.
        // Split long paths to bound both recursive functions on any AIG.
        if ( p->pRefs[i] == 1 )
        {
            Id0 = Gia_ObjFaninId0(pObj, i);
            Id1 = Gia_ObjFaninId1(pObj, i);
            h0 = p->pRefs[Id0] == 1 ? Gia_ManObj(pGia, Id0)->Value : 0;
            h1 = p->pRefs[Id1] == 1 ? Gia_ManObj(pGia, Id1)->Value : 0;
            pObj->Value = Abc_MaxInt(h0, h1) + 1;
            if ( pObj->Value < 64 ) continue;
            p->pRefs[i] = 2;
        }
        pObj->Value = Imc_OdcGroup( p, i );
    }
    Gia_ManForEachCo( pGia, pObj, i )
        Gia_ManAppendCo( p->pNew, Gia_ObjFanin0Copy(pObj) );
    pResult = Gia_ManCleanup( p->pNew );
    pResult->pName = Abc_UtilStrsav( pGia->pName );
    pResult->pSpec = Abc_UtilStrsav( pGia->pSpec );
    Gia_ManSetRegNum( pResult, Gia_ManRegNum(pGia) );
    pResult->nConstrs = pGia->nConstrs;
    if ( pGia->vNamesIn )     pResult->vNamesIn     = Vec_PtrDupStr( pGia->vNamesIn );
    if ( pGia->vNamesOut )    pResult->vNamesOut    = Vec_PtrDupStr( pGia->vNamesOut );
    if ( pGia->vRegInits )    pResult->vRegInits    = Vec_IntDup( pGia->vRegInits );
    if ( pGia->vRegClasses )  pResult->vRegClasses  = Vec_IntDup( pGia->vRegClasses );
    if ( pGia->vFlopClasses ) pResult->vFlopClasses = Vec_IntDup( pGia->vFlopClasses );
    if ( pGia->vUserPiIds )   pResult->vUserPiIds   = Vec_IntDup( pGia->vUserPiIds );
    if ( pGia->vUserPoIds )   pResult->vUserPoIds   = Vec_IntDup( pGia->vUserPoIds );
    if ( pGia->vUserFfIds )   pResult->vUserFfIds   = Vec_IntDup( pGia->vUserFfIds );
    if ( pGia->vCoAttrs )     pResult->vCoAttrs     = Vec_IntDup( pGia->vCoAttrs );
finish:
    Gia_ManHashStop( p->pNew );
    Gia_ManStop( p->pNew );
    Vec_IntFree( p->vGroup );
    Vec_IntFree( p->vTrail );
    ABC_FREE( p->pRefs );
    ABC_FREE( p->pValue );
    return pResult;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
