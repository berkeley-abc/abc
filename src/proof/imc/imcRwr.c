/**CFile****************************************************************

  FileName    [imcRwr.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [ODC simplification of interpolants.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imcRwr.c,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

#include "imcInt.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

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
