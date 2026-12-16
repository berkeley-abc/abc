/**CFile****************************************************************

  FileName    [cecSuperReach.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Sequential verification orchestration.]

  Synopsis    [Exact traversal with state-dependent primary inputs.]

  Author      [ABC project]

  Date        [Ver. 1.0. Started - December 17, 2026.]

***********************************************************************/

#include "cecSuper.h"
#include "misc/util/utilTruth.h"
#include "misc/vec/vecMem.h"
#include <limits.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Cec_SuperReach_t_ Cec_SuperReach_t;
struct Cec_SuperReach_t_
{
    Gia_Man_t *  pGia;
    int          nWords, nStatesMax;
    abctime      Deadline;
    int          (*pStop)(void *);
    void *       pData;
    char *       pLive;
    Vec_Int_t *  vGates;
    Vec_Mem_t *  vStates;
    Vec_Int_t *  vParents;     // parent state and up to six asserted PIs per edge
    word *       pValues;      // one mask of known ones for each literal
    word *       pNext;
    word         uInputs[6];
    int          Inputs[6], nInputs;
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Checks both time and caller cancellation.]

***********************************************************************/
static int Cec_SuperReachStop( Cec_SuperReach_t * p )
{
    return (p->Deadline && Abc_Clock() >= p->Deadline) || (p->pStop && p->pStop(p->pData));
}

/**Function*************************************************************

  Synopsis    [Collects the transitive sequential cone of all properties.]

***********************************************************************/
static int Cec_SuperReachCone( Cec_SuperReach_t * p )
{
    Gia_Obj_t * pObj;
    Vec_Int_t * vStack = Vec_IntAlloc( 64 );
    int i, Id, nSteps = 0, fReady = 0;
    Gia_ManForEachPo( p->pGia, pObj, i )
        Vec_IntPush( vStack, Gia_ObjFaninId0p(p->pGia, pObj) );
    while ( Vec_IntSize(vStack) )
    {
        if ( !(nSteps++ & 1023) && Cec_SuperReachStop(p) ) goto finish;
        Id = Vec_IntPop(vStack);
        if ( p->pLive[Id] ) continue;
        p->pLive[Id] = 1;
        pObj = Gia_ManObj(p->pGia, Id);
        if ( Gia_ObjIsAnd(pObj) )
            Vec_IntPushTwo( vStack, Gia_ObjFaninId0p(p->pGia, pObj), Gia_ObjFaninId1p(p->pGia, pObj) );
        else if ( Gia_ObjIsRo(p->pGia, pObj) )
            Vec_IntPush( vStack, Gia_ObjFaninId0p(p->pGia, Gia_ObjRoToRi(p->pGia, pObj)) );
    }
    Gia_ManForEachAnd( p->pGia, pObj, i )
    {
        if ( !(i & 1023) && Cec_SuperReachStop(p) ) goto finish;
        if ( p->pLive[i] )
            Vec_IntPushThree( p->vGates, 2*i, Gia_ObjFaninLit0p(p->pGia, pObj), Gia_ObjFaninLit1p(p->pGia, pObj) );
    }
    fReady = 1;
finish:
    Vec_IntFree(vStack);
    return fReady;
}

/**Function*************************************************************

  Synopsis    [Simulates up to 64 state and input combinations using two masks per signal.]

***********************************************************************/
static int Cec_SuperReachSim( Cec_SuperReach_t * p, int Head, int nBatch, int nPatterns )
{
    Gia_Obj_t * pObj;
    word * pStates[64], Value, Mask = nPatterns == 64 ? ~(word)0 : (((word)1 << nPatterns) - 1);
    int i, k, j, Lit, Lit0, Lit1;
    for ( j = 0; j < nBatch; j++ ) pStates[j] = Vec_MemReadEntry(p->vStates, Head+j);
    Gia_ManForEachRo( p->pGia, pObj, i )
    {
        if ( !p->pLive[Gia_ObjId(p->pGia, pObj)] ) continue;
        Value = 0;
        for ( j = 0; j < nBatch; j++ )
            if ( Abc_TtGetBit(pStates[j], i) ) Value |= Mask << (j*nPatterns);
        Lit = Gia_Obj2Lit(p->pGia, pObj);
        p->pValues[Lit] = Value;
        p->pValues[Lit+1] = ~Value;
    }
    for ( k = 0; k < Vec_IntSize(p->vGates); k += 3 )
    {
        if ( !(k & 4095) && Cec_SuperReachStop(p) ) return 0;
        Lit = Vec_IntEntry(p->vGates, k);
        Lit0 = Vec_IntEntry(p->vGates, k+1);
        Lit1 = Vec_IntEntry(p->vGates, k+2);
        p->pValues[Lit] = p->pValues[Lit0] & p->pValues[Lit1];
        p->pValues[Lit+1] = p->pValues[Lit0^1] | p->pValues[Lit1^1];
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Finds a failing property or an unknown output that needs an input split.]

***********************************************************************/
static int Cec_SuperReachOutputs( Cec_SuperReach_t * p, word Active, int * pUnknown, int * pBit )
{
    Gia_Obj_t * pObj;
    int i, Lit;
    word Bits;
    *pUnknown = -1;
    Gia_ManForEachCo( p->pGia, pObj, i )
    {
        if ( i >= Gia_ManPoNum(p->pGia) && !p->pLive[Gia_ObjId(p->pGia, Gia_ObjRiToRo(p->pGia, pObj))] )
            continue;
        Lit = Gia_ObjFaninLit0p(p->pGia, pObj);
        if ( i < Gia_ManPoNum(p->pGia) && (Bits = Active & p->pValues[Lit]) )
        {
            *pBit = Abc_Tt6FirstBit(Bits);
            return i;
        }
        Bits = Active & ~(p->pValues[Lit] | p->pValues[Lit^1]);
        if ( Bits && *pUnknown < 0 )
        {
            *pUnknown = Lit;
            *pBit = Abc_Tt6FirstBit(Bits);
        }
    }
    return -1;
}

/**Function*************************************************************

  Synopsis    [Traces an unknown bit to an unassigned input.]

***********************************************************************/
static int Cec_SuperReachSelect( Cec_SuperReach_t * p, int Lit, int Bit )
{
    Gia_Obj_t * pObj;
    int Id = Abc_Lit2Var(Lit), Lit0, Lit1;
    word Mask = (word)1 << Bit;
    while ( Gia_ObjIsAnd(pObj = Gia_ManObj(p->pGia, Id)) )
    {
        Lit0 = Gia_ObjFaninLit0p(p->pGia, pObj);
        Lit1 = Gia_ObjFaninLit1p(p->pGia, pObj);
        if ( !(Mask & (p->pValues[Lit0] | p->pValues[Lit0^1])) ) Id = Abc_Lit2Var(Lit0);
        else if ( !(Mask & (p->pValues[Lit1] | p->pValues[Lit1^1])) ) Id = Abc_Lit2Var(Lit1);
        else return 0;
    }
    if ( !Gia_ObjIsPi(p->pGia, pObj) ) return 0;
    p->Inputs[p->nInputs] = Gia_ObjCioId(pObj);
    p->pValues[2*Id] = p->uInputs[p->nInputs];
    p->pValues[2*Id+1] = ~p->uInputs[p->nInputs];
    p->nInputs++;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Adds all distinct successors of a completely resolved batch.]

***********************************************************************/
static int Cec_SuperReachExpand( Cec_SuperReach_t * p, word Active, int Head, int nBatch, int nPatterns )
{
    Gia_Obj_t * pObj;
    int i, k, Pattern, Pos, Index, Before;
    word Bits;
    memset(p->pNext, 0, sizeof(word) * p->nWords * nBatch * nPatterns);
    Gia_ManForEachRi( p->pGia, pObj, i )
    {
        if ( !p->pLive[Gia_ObjId(p->pGia, Gia_ManRo(p->pGia, i))] ) continue;
        Bits = p->pValues[Gia_ObjFaninLit0p(p->pGia, pObj)] & Active;
        for ( ; Bits; Bits &= Bits-1 )
            Abc_TtSetBit(p->pNext + Abc_Tt6FirstBit(Bits)*p->nWords, i);
    }
    for ( Pos = 0; Pos < nBatch*nPatterns; Pos++ )
    {
        Before = Vec_MemEntryNum(p->vStates);
        Index = Vec_MemHashInsert(p->vStates, p->pNext + Pos*p->nWords);
        if ( Index < Before ) continue;
        if ( Index >= p->nStatesMax ) return 0;
        Pattern = Pos % nPatterns;
        Vec_IntPush(p->vParents, Head + Pos/nPatterns);
        for ( k = 0; k < 6; k++ )
            Vec_IntPush(p->vParents, ((Pattern >> k) & 1) ? p->Inputs[k] : -1);
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Rebuilds and checks one concrete path from the all-zero reset state.]

***********************************************************************/
static int Cec_SuperReachTrace( Cec_SuperReach_t * p, int State, int Pattern, int Output )
{
    int nPi = Gia_ManPiNum(p->pGia), nRegs = Gia_ManRegNum(p->pGia);
    int i, k, Id, Frame = 0;
    Abc_Cex_t * pCex;
    for ( i = State; i; i = Vec_IntEntry(p->vParents, 7*i) ) Frame++;
    if ( (ABC_INT64_T)(Frame+1)*nPi+nRegs > INT_MAX-64 ) return -1;
    pCex = Abc_CexAlloc(nRegs, nPi, Frame+1);
    pCex->iFrame = Frame;
    pCex->iPo = Output;
    for ( k = 0; k < p->nInputs; k++ )
        if ( (Pattern >> k) & 1 ) Abc_InfoSetBit(pCex->pData, nRegs+Frame*nPi+p->Inputs[k]);
    for ( i = State; i; i = Vec_IntEntry(p->vParents, 7*i) )
    {
        --Frame;
        for ( k = 1; k <= 6; k++ )
        {
            Id = Vec_IntEntry(p->vParents, 7*i+k);
            if ( Id >= 0 ) Abc_InfoSetBit(pCex->pData, nRegs+Frame*nPi+Id);
        }
    }
    if ( !Gia_ManVerifyCex(p->pGia, pCex, 0) ) { Abc_CexFree(pCex); return -1; }
    Abc_CexFreeP(&p->pGia->pCexSeq);
    p->pGia->pCexSeq = pCex;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Enumerates reachable projected states while quantifying unused inputs.]

  Description [Each word includes all assignments to up to six selected
  inputs in every queued state it represents. All other inputs are unknown.
  Only a resolved property and next state permit queue expansion. Previously
  expanded states remain complete when the selected inputs change. Closing
  the queue proves safety; a resource stop returns undecided.]

  SideEffects [Stores a replayed trace on a satisfiable result.]

***********************************************************************/
int Cec_GiaSuperReachInputs( Gia_Man_t * pGia, int nStatesMax, abctime Deadline,
                            int (*pStop)(void *), void * pData, int * pnVisited )
{
    Cec_SuperReach_t Man, * p = &Man;
    int i, k, nBatch, nPatterns, nBits, Head = 0, SingleHead = -1, Result = -1;
    int Unknown, Bit = 0, Output, Lit, nVisited = 0;
    word Active;
    if ( !pnVisited ) pnVisited = &nVisited;
    *pnVisited = 0;
    if ( !pGia || !Gia_ManPoNum(pGia) || !Gia_ManRegNum(pGia) || Gia_ManRegNum(pGia) > 4096 ||
         !Gia_ManPiNum(pGia) || Gia_ManPiNum(pGia) > 20000 || Gia_ManObjNum(pGia) > 160000 ||
         pGia->nConstrs || pGia->pMuxes || Gia_ManXorNum(pGia) || Gia_ManBufNum(pGia) || Gia_ManBoxNum(pGia) ||
         Gia_ManHasChoices(pGia) || nStatesMax < 1 || nStatesMax > 65536 || (pGia->vRegInits &&
         (Vec_IntSize(pGia->vRegInits) != Gia_ManRegNum(pGia) ||
          Vec_IntCountEntry(pGia->vRegInits, 0) != Gia_ManRegNum(pGia))) ) return -1;
    memset(p, 0, sizeof(*p));
    p->pGia = pGia;
    p->pData = pData;
    p->pStop = pStop;
    p->Deadline = Deadline;
    p->nStatesMax = nStatesMax;
    if ( Cec_SuperReachStop(p) ) return -1;
    p->nWords = Abc_Bit6WordNum(Gia_ManRegNum(pGia));
    p->vGates = Vec_IntAlloc(64);
    p->vParents = Vec_IntAlloc(64);
    p->vStates = Vec_MemAlloc(p->nWords, 6);
    Vec_MemHashAlloc(p->vStates, 127);
    p->pLive = ABC_CALLOC(char, Gia_ManObjNum(pGia));
    p->pValues = ABC_CALLOC(word, 2*Gia_ManObjNum(pGia));
    p->pNext = ABC_CALLOC(word, 64*p->nWords);
    p->pValues[1] = ~(word)0;
    if ( !Cec_SuperReachCone(p) ) goto finish;
    for ( i = 0; i < 6; i++ )
        for ( k = 0; k < 64; k++ )
            if ( (k >> i) & 1 ) p->uInputs[i] |= (word)1 << k;
    Vec_MemHashInsert(p->vStates, p->pNext);
    for ( k = 0; k < 7; k++ ) Vec_IntPush(p->vParents, -1);
    while ( Head < Vec_MemEntryNum(p->vStates) )
    {
        if ( Cec_SuperReachStop(p) ) goto finish;
        nPatterns = 1 << p->nInputs;
        nBatch = SingleHead == Head ? 1 : Abc_MinInt(64/nPatterns, Vec_MemEntryNum(p->vStates)-Head);
        nBits = nBatch*nPatterns;
        Active = nBits == 64 ? ~(word)0 : (((word)1 << nBits)-1);
        if ( !Cec_SuperReachSim(p, Head, nBatch, nPatterns) ) goto finish;
        Output = Cec_SuperReachOutputs(p, Active, &Unknown, &Bit);
        if ( Output >= 0 ) { Result = Cec_SuperReachTrace(p, Head+Bit/nPatterns, Bit%nPatterns, Output); goto finish; }
        if ( Unknown >= 0 )
        {
            if ( p->nInputs < 6 )
            {
                if ( !Cec_SuperReachSelect(p, Unknown, Bit) ) goto finish;
            }
            else
            {
                if ( SingleHead == Head ) goto finish;
                for ( k = 0; k < p->nInputs; k++ )
                {
                    Lit = Gia_ManCiLit(pGia, p->Inputs[k]);
                    p->pValues[Lit] = p->pValues[Lit^1] = 0;
                }
                p->nInputs = 0;
                SingleHead = Head;
            }
            continue;
        }
        *pnVisited += nBatch;
        if ( !Cec_SuperReachExpand(p, Active, Head, nBatch, nPatterns) ) goto finish;
        Head += nBatch;
    }
    Result = 1;
finish:
    Vec_MemHashFree(p->vStates);
    Vec_MemFree(p->vStates);
    Vec_IntFree(p->vGates);
    Vec_IntFree(p->vParents);
    ABC_FREE(p->pValues);
    ABC_FREE(p->pNext);
    ABC_FREE(p->pLive);
    return Result;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
