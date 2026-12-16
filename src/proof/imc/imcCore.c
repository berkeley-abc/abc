/**CFile****************************************************************

  FileName    [imcCore.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [McMillan reachability with frontier interpolation.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imcCore.c,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

// Acknowledgements: We thank Niklas Een for his interpolation-based model
// checker (,imc) in the ZZ/Bip framework. Its implementation was studied
// during the development of ABC's &int, especially the separation of
// frontier image computation from incremental induction checking and
// the organization of forward and backward interpolation. ZZ's ,imc
// also served as a comparison baseline in our benchmark experiments.
// ZZ project: https://github.com/berkeley-abc/abc-zz

#include "imcInt.h"
#include "proof/cec/cec.h"
#include "sat/bmc/bmc.h"
#include <limits.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Imc_Search_t_ Imc_Search_t;
struct Imc_Search_t_
{
    Imc_Man_t Man;
    Imc_Par_t Pars;
    Gia_Man_t * pFront, * pReached;
    int nFrames, nImages, iReached;
    int nRestarts;         // number of spurious chains
    struct Imc_Run_t_ * pBack; // retained backward context owned by the forward search
    abctime timeBack;      // cumulative time in backward search
    int Stage;             // 0: unroll, 1: containment, 2: image
    int fDone;             // terminal result or a non-budget failure
    int fFineFrames;
    int nSliceConflicts;   // adaptive allowance for a search with a pending query
};

typedef struct Imc_Phase_t_ Imc_Phase_t;
struct Imc_Phase_t_
{
    int fResume;           // retain concrete state across cooperative turns
    abctime TimeSliceStop; // local deadline for a retained turn
    int nProbeQueries, nProbeConflicts;
    word * pnConflicts;    // charge this turn to a bounded parent search
    int fFineRetry;        // separate forward MiniSat attempt
    int fDirect;           // use the direct forward unrolling
};

/**Function*************************************************************

  Synopsis    [Initializes the work limits of one search phase.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_ManPhaseSet( Imc_Phase_t * p, int nQueries, int nConflicts )
{
    memset( p, 0, sizeof(Imc_Phase_t) );
    p->nProbeQueries = nQueries;
    p->nProbeConflicts = nConflicts;
}

typedef struct Imc_Run_t_ Imc_Run_t;
struct Imc_Run_t_
{
    Gia_Man_t * pDelayed;   // cached one-cycle delay of an input-dependent bad
    int fBadInputs;
    Imc_Search_t * pSearch;
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Returns the frontier work limit for forward turns.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManFrontierWorkLimit( Gia_Man_t * pGia )
{
    return Abc_MaxInt( 2048, 16 * Abc_MinInt(1024, Gia_ManRegNum(pGia)) );
}

/**Function*************************************************************

  Synopsis    [Sets the default interpolation parameters.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Imc_ManSetDefaultParams( Imc_Par_t * p )
{
    memset( p, 0, sizeof(Imc_Par_t) );
    p->iFrame = -1;
}

static void Imc_ManSearchClear( Imc_Search_t * pSearch );

/**Function*************************************************************

  Synopsis    [Releases the search state of one run.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_ManClearRun( Imc_Run_t * pRun )
{
    if ( pRun->pSearch )
    {
        Imc_ManSearchClear( pRun->pSearch );
        ABC_FREE( pRun->pSearch );
    }
    Gia_ManStopP( &pRun->pDelayed );
}

/**Function*************************************************************

  Synopsis    [Copies a normalized GIA in ID order without structural hashing.]

  Description [Only used by the read-only transition mapper. No AND is
  created by lookup on this temporary AIG. Degenerate fanins fall back
  to the usual converter before the table-free copy is used.]

  SideEffects [Sets the same Value copies as Gia_ManToAigSimple.]

  SeeAlso     [Imc_ManPrepareTrans]

***********************************************************************/
static Aig_Man_t * Imc_ManCopyTrans( Gia_Man_t * pGia )
{
    Aig_Man_t * pNew = Aig_ManStart( Gia_ManObjNum(pGia) );
    Gia_Obj_t * pObj;
    int i;
    Aig_TableClear( pNew );
    pNew->pName = Abc_UtilStrsav( pGia->pName );
    pNew->pSpec = Abc_UtilStrsav( pGia->pSpec );
    pNew->nConstrs = pGia->nConstrs;
    Gia_ManForEachObj( pGia, pObj, i )
    {
        if ( Gia_ObjIsAnd(pObj) )
        {
            int a = Gia_ObjFaninId0(pObj, i), b = Gia_ObjFaninId1(pObj, i);
            Aig_Obj_t * p0, * p1;
            if ( !a || !b || a == b )
            {
                Aig_ManStop( pNew );
                return Gia_ManToAigSimple( pGia );
            }
            p0 = Aig_NotCond( Aig_ManObj(pNew, a), Gia_ObjFaninC0(pObj) );
            p1 = Aig_NotCond( Aig_ManObj(pNew, b), Gia_ObjFaninC1(pObj) );
            Aig_ObjCreate( pNew, Aig_ObjCreateGhost(pNew, p0, p1, AIG_OBJ_AND) );
        }
        else if ( Gia_ObjIsCi(pObj) )
            Aig_ObjCreateCi( pNew );
        else if ( Gia_ObjIsCo(pObj) )
        {
            int a = Gia_ObjFaninId0(pObj, i);
            Aig_ObjCreateCo( pNew, Aig_NotCond(Aig_ManObj(pNew, a), Gia_ObjFaninC0(pObj) ^ (a == 0)) );
        }
        else
            assert( i == 0 );
        assert( Aig_ManObjNumMax(pNew) == i + 1 );
        pObj->Value = Abc_Var2Lit( i, i == 0 );
    }
    Aig_ManSetRegNum( pNew, Gia_ManRegNum(pGia) );
    return pNew;
}

/**Function*************************************************************

  Synopsis    [Builds the transition CNF and its input and register maps.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_ManPrepareTrans( Imc_Man_t * p, Gia_Man_t * pGia, int fFast )
{
    int i;
    p->pAig = fFast ? Imc_ManCopyTrans( pGia ) : Gia_ManToAigSimple( pGia );
    Aig_ManSetRegNum( p->pAig, 0 );
    if ( fFast )
        p->pCnf = Cnf_DeriveFast( p->pAig, Aig_ManCoNum(p->pAig) );
    else
        p->pCnf = Cnf_Derive( p->pAig, Aig_ManCoNum(p->pAig) );
    Imc_CnfMap( p->pCnf, &p->vCnfStart, &p->vCnfCount );
    p->vPis = Vec_IntAlloc( Gia_ManPiNum(pGia) );
    p->vRos = Vec_IntAlloc( Gia_ManRegNum(pGia) );
    p->vRis = Vec_IntAlloc( Gia_ManRegNum(pGia) );
    for ( i = 0; i < Gia_ManPiNum(pGia); i++ )
        Vec_IntPush( p->vPis, p->pCnf->pVarNums[Aig_ManCi(p->pAig, i)->Id] );
    for ( i = 0; i < Gia_ManRegNum(pGia); i++ )
    {
        Vec_IntPush( p->vRos, p->pCnf->pVarNums[Aig_ManCi(p->pAig, Gia_ManPiNum(pGia)+i)->Id] );
        Vec_IntPush( p->vRis, p->pCnf->pVarNums[Aig_ManCo(p->pAig, i+1)->Id] );
    }
    p->iBad = p->pCnf->pVarNums[Aig_ManCo(p->pAig, 0)->Id];
}

/**Function*************************************************************

  Synopsis    [Builds the initial frontier for the selected search direction.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Imc_ManInitial( Gia_Man_t * pGia, int fBackward, int fRetain )
{
    int nRegs = Gia_ManRegNum(pGia);
    Gia_Man_t * p = Gia_ManStart( 2 * nRegs + 10 );
    Gia_Obj_t * pObj;
    int i, Lit;
    Gia_ManHashStart( p );
    if ( fBackward )
    {
        for ( i = 0; i < nRegs; i++ )
            Gia_ManAppendCi( p );
        Gia_ManConst0(pGia)->Value = 0;
        Gia_ManForEachPi( pGia, pObj, i )
            pObj->Value = 0;
        Gia_ManForEachRo( pGia, pObj, i )
            pObj->Value = Gia_Obj2Lit( p, Gia_ManCi(p, i) );
        Gia_ManForEachAnd( pGia, pObj, i )
            pObj->Value = Gia_ManHashAnd( p, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );
        Lit = Gia_ObjFanin0Copy( Gia_ManPo(pGia, 0) );
    }
    else if ( fRetain && nRegs <= 1024 )
    {
        Lit = 1;
        for ( i = 0; i < nRegs; i++ )
            Lit = Gia_ManHashAnd( p, Lit, Abc_LitNot(Gia_ManAppendCi(p)) );
    }
    else
    {
        Vec_Int_t * vLits = Vec_IntAlloc( nRegs );
        for ( i = 0; i < nRegs; i++ )
            Vec_IntPush( vLits, Abc_LitNot(Gia_ManAppendCi(p)) );
        Lit = nRegs ? Gia_ManHashAndMulti( p, vLits ) : 1;
        Vec_IntFree( vLits );
    }
    Gia_ManAppendCo( p, Lit );
    Gia_ManHashStop( p );
    {
        Gia_Man_t * pResult = Gia_ManCleanup( p );
        Gia_ManStop( p );
        return pResult;
    }
}

/**Function*************************************************************

  Synopsis    [Checks whether the bad output depends on primary inputs.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManBadHasInputs( Gia_Man_t * pGia )
{
    Gia_Obj_t * pObj;
    int i;
    Gia_ManConst0(pGia)->Value = 0;
    Gia_ManForEachPi( pGia, pObj, i )
        pObj->Value = 1;
    Gia_ManForEachRo( pGia, pObj, i )
        pObj->Value = 0;
    Gia_ManForEachAnd( pGia, pObj, i )
        pObj->Value = Gia_ObjFanin0(pObj)->Value | Gia_ObjFanin1(pObj)->Value;
    return Gia_ObjFanin0(Gia_ManPo(pGia, 0))->Value != 0;
}

// Keep the accumulated union hashed across images. Independent invariant
// checking needs its output only at closure; rebuilding the whole prefix
// after every image would copy the same nodes quadratically.
/**Function*************************************************************

  Synopsis    [Adds a frontier to the persistent hashed reached-state union.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Imc_ManAccumulate( Gia_Man_t * pReached, Gia_Man_t * pFront, int * pLit )
{
    Gia_Obj_t * pObj;
    int i;
    if ( pReached == NULL )
    {
        pReached = Gia_ManStart( Gia_ManObjNum(pFront) );
        Gia_ManHashStart( pReached );
        Gia_ManForEachCi( pFront, pObj, i )
            Gia_ManAppendCi( pReached );
        *pLit = 0;
    }
    Gia_ManConst0(pFront)->Value = 0;
    Gia_ManForEachCi( pFront, pObj, i )
        pObj->Value = Gia_Obj2Lit( pReached, Gia_ManCi(pReached, i) );
    Gia_ManForEachAnd( pFront, pObj, i )
        pObj->Value = Gia_ManHashAnd( pReached, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );
    *pLit = Gia_ManHashOr( pReached, *pLit, Gia_ObjFanin0Copy(Gia_ManCo(pFront, 0)) );
    return pReached;
}

/**Function*************************************************************

  Synopsis    [Searches the shallow property cone for a real trace.]

  Description [Use the circuit-aware BMC unroller before full mapping
  on giant inputs or after a spurious trace. Ignore bounded proofs.
  On a miss leave any existing interpolation state intact.]

  SideEffects [Stores a verified counterexample on success.]

  SeeAlso     [Imc_ManTryShort]

***********************************************************************/
static int Imc_ManBudgetPrefix( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStop, int nFrames, abctime Allotted, int Memory )
{
    Bmc_GiaPar_t Bmc;
    abctime Start = Abc_Clock(), Budget = 3 * (abctime)CLOCKS_PER_SEC;
    int Result;
    if ( Imc_ManCheckStop(TimeStop) ) return 0;
    if ( Allotted )
        Budget = TimeStop && TimeStop - Start < Allotted ? TimeStop - Start : Allotted;
    else if ( TimeStop && (TimeStop - Start) / 5 < Budget )
        Budget = (TimeStop - Start) / 5;
    if ( Budget <= 0 ) return 0;
    Bmc_GiaSetDefaultParams( &Bmc );
    Bmc.nFramesMax = pPars->nFrameMax && pPars->nFrameMax < nFrames - 1 ? pPars->nFrameMax + 1 : nFrames;
    Bmc.TimeToStop = Start + Budget;
    Bmc.fSilent = 1;
    Bmc.nMemoryLimit = Memory;
    Result = Bmc_GiaPerform( pGia, &Bmc );
    if ( pPars->fVerbose )
        Abc_Print( 1, "IMC: witness probe checked %d frames in %.4f s.\n",
            Bmc.nFramesDone, (double)(Abc_Clock()-Start)/CLOCKS_PER_SEC );
    if ( Result == 0 && pGia->pCexSeq && Gia_ManVerifyCex(pGia, pGia->pCexSeq, 0) )
    {
        pPars->iFrame = pGia->pCexSeq->iFrame;
        return 1;
    }
    Abc_CexFreeP( &pGia->pCexSeq );
    return 0;
}

static int Imc_ManPerformCore( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart,
    abctime TimeLimit, Imc_Run_t * pRun, const Imc_Phase_t * pPhase );

/**Function*************************************************************

  Synopsis    [Tries a bounded forward MiniSat interpolation pass.]

  Description [A pair of short spurious chains followed by a long chain
  at depth four can expose a useful intermediate bound. This pass uses
  the existing finer depth schedule and never calls itself. An unknown
  answer leaves the suspended search intact.]

  SideEffects [May install a checked witness.]

  SeeAlso     [Imc_ManResumeBackward]

***********************************************************************/
static int Imc_ManTryFine( Imc_Man_t * p )
{
    Imc_Par_t Pars;
    Imc_Phase_t Phase;
    Imc_Run_t Run;
    abctime Start = Abc_Clock(), Stop;
    abctime Limit = 24 * (Start - p->timeTotal);
    int Result;
    if ( Limit < 32 * (abctime)CLOCKS_PER_SEC ) Limit = 32 * (abctime)CLOCKS_PER_SEC;
    if ( Limit > 48 * (abctime)CLOCKS_PER_SEC ) Limit = 48 * (abctime)CLOCKS_PER_SEC;
    Stop = Start + Limit;
    if ( p->TimeStop && p->TimeStop < Stop ) Stop = p->TimeStop;
    if ( Imc_ManCheckStop(Stop) ) return -1;
    memset( &Run, 0, sizeof(Run) );
    Imc_ManPhaseSet( &Phase, 0, 0 );
    Phase.fFineRetry = 1;
    Phase.fDirect = 1;
    if ( p->nQueryConfLimit )
    {
        Phase.nProbeQueries = 128;
        Phase.nProbeConflicts = p->nQueryConfLimit;
        Phase.pnConflicts = &p->nConflicts;
    }
    Imc_ManSetDefaultParams( &Pars );
    Pars.fUseMiniSat = 1;
    Pars.fCheck = p->pPars->fCheck;
    Pars.fCheckInvariant = p->pPars->fCheckInvariant;
    Pars.fSilent = p->pPars->fSilent;
    Pars.fVerbose = p->pPars->fVerbose;
    Pars.nFrameMax = p->pPars->nFrameMax;
    if ( Pars.fVerbose ) Abc_Print( 1, "Fine retry after %.6f seconds.\n", (double)(Start - p->timeTotal) / CLOCKS_PER_SEC );
    Result = Imc_ManPerformCore( p->pGia, &Pars, Start, Stop, &Run, &Phase );
    Imc_ManClearRun( &Run );
    if ( Result >= 0 ) p->pPars->iFrame = Pars.iFrame;
    if ( Pars.fVerbose ) Abc_Print( 1, "Fine retry result %d time %.6f.\n", Result, (double)(Abc_Clock() - Start) / CLOCKS_PER_SEC );
    return Result;
}

/**Function*************************************************************

  Synopsis    [Funds retained backward search from elapsed forward work.]

  Description [All concrete and image work shares one clock. An interrupted
  backward SAT call keeps its solver, assumptions and proof stream.
  Charge setup, including any delayed bad register, against the same
  allowance. A local slice never changes the global deadline.]

  SideEffects [May install a checked counterexample.]

  SeeAlso     [Imc_ManChainImage]

***********************************************************************/
static int Imc_ManResumeBackward( Imc_Search_t * pSearch )
{
    Imc_Man_t * p = &pSearch->Man;
    Imc_Par_t Pars;
    Imc_Phase_t Phase;
    Imc_Run_t * pRun = pSearch->pBack;
    abctime Start = Abc_Clock(), Elapsed = Start - p->timeTotal;
    abctime Forward = Elapsed - pSearch->timeBack, Credit, Window;
    Imc_Man_t * pBack = pRun && pRun->pSearch ? &pRun->pSearch->Man : NULL;
    int Shift = pBack ? Abc_MaxInt(pBack->Ind.nTurnShift, pBack->Image.nTurnShift) : 0;
    int Result;
    if ( pRun && pRun->pSearch && pRun->pSearch->fDone )
        return -1;
    if ( !pRun && !p->Image.fPending &&
         !(p->nBrief >= 3 && pSearch->nImages == 1) &&
         (word)pSearch->nImages <= 2 * (word)pSearch->nFrames + 8 )
        return -1;
    // Allocate up to 40% of the total search time to backward work.
    Credit = Forward * 2 / 3 - pSearch->timeBack;
    // Some platforms define CLOCKS_PER_SEC as unsigned. Keep a
    // negative balance signed after indivisible setup or proof work.
    // Reapplying assumptions can itself take longer than a short turn.
    // Save credit for a longer attempt instead of replaying the same
    // propagation prefix until the global timeout.
    Window = ((abctime)CLOCKS_PER_SEC / 4) << Shift;
    if ( pSearch->nFrames >= 16 && pSearch->nImages == 1 && p->nBrief >= 3 &&
         Window < (abctime)CLOCKS_PER_SEC * 2 )
        Window = (abctime)CLOCKS_PER_SEC * 2;
    if ( Credit < (Shift ? Window / 2 : (abctime)CLOCKS_PER_SEC / 100) )
        return -1;
    if ( !pRun )
        pRun = pSearch->pBack = ABC_CALLOC( Imc_Run_t, 1 );
    Imc_ManSetDefaultParams( &Pars );
    Pars.fBackward = 1;
    Pars.fCheck = p->pPars->fCheck;
    Pars.fCheckInvariant = p->pPars->fCheckInvariant;
    Pars.fVerbose = p->pPars->fVerbose;
    Pars.fSilent = p->pPars->fSilent;
    Pars.nFrameMax = p->pPars->nFrameMax;
    Imc_ManPhaseSet( &Phase, 128, p->nQueryConfLimit ? p->nQueryConfLimit : 1000000 );
    if ( p->nQueryConfLimit ) Phase.pnConflicts = &p->nConflicts;
    Phase.fResume = 1;
    Phase.TimeSliceStop = Start + Abc_MinWord( Credit, Window );
    if ( p->TimeStop && p->TimeStop < Phase.TimeSliceStop )
        Phase.TimeSliceStop = p->TimeStop;
    Result = Imc_ManPerformCore( p->pGia, &Pars, p->timeTotal, p->TimeStop, pRun, &Phase );
    pSearch->timeBack += Abc_Clock() - Start;
    if ( Pars.fVerbose )
        Abc_Print( 1, "IMC: backward turn at %d/%d, total %.6f s, elapsed %.6f s, result %d.\n",
            pSearch->nFrames, pSearch->nImages, (double)pSearch->timeBack / CLOCKS_PER_SEC,
            (double)(Abc_Clock() - p->timeTotal) / CLOCKS_PER_SEC, Result );
    if ( Result >= 0 ) p->pPars->iFrame = Pars.iFrame;
    return Result;
}

/**Function*************************************************************

  Synopsis    [Allows a stalled noninitial SAT query to yield to the other direction.]

  Description [A suspended image is retried with the same assumptions.
  Leave the initial query uninterrupted.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Imc_ManChainImage( Imc_Search_t * pSearch, int * pStatus )
{
    Imc_Man_t * p = &pSearch->Man;
    Gia_Man_t * pNext;
    // A short chain after a spurious trace often ends before a second
    // solver could pay for its setup. A conflict-bounded probe already
    // has a stopping rule. Split it only on evidence of a long chain.
    int fRestart = !p->nQueryConfLimit && pSearch->nRestarts && pSearch->nImages >= 4;
    int fSplit = p->fAdaptive && pSearch->nImages &&
        (fRestart || (word)pSearch->nImages > 2 * (word)pSearch->nFrames + 8);
    if ( p->fAdaptive && (word)Gia_ManAndNum(p->pGia) >= 512 * (word)Gia_ManRegNum(p->pGia) &&
         pSearch->nFrames == 1 && pSearch->nImages == 1 && !p->fAlarm )
    {
        abctime Now = Abc_Clock();
        p->fAlarm = 1;
        if ( !p->nQueryConfLimit )
            p->nQueryConfLimit = INT_MAX / 2;
        p->TimeSliceStop = Now + 4 * (Now - p->timeTotal);
        fSplit = 1;
    }
    else if ( fSplit )
    {
        if ( !p->nQueryConfLimit || p->nQueryConfLimit > 4096 )
            p->nQueryConfLimit = 4096;
        p->TimeSliceStop = Abc_Clock() + ((abctime)CLOCKS_PER_SEC << p->Image.nTurnShift);
    }
    pNext = Imc_ManImage( p, pSearch->nFrames, pSearch->nImages == 0, pStatus );
    if ( fSplit ) p->TimeSliceStop = 0;
    return pNext;
}

/**Function*************************************************************

  Synopsis    [Chooses the next bounded depth without exceeding its limit.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManSearchNextFrame( Imc_Search_t * pSearch )
{
    Imc_Par_t * pPars = &pSearch->Pars;
    int Frame = pSearch->nFrames, Step = Abc_MaxInt(1, pSearch->nImages);
    if ( Frame > INT_MAX / 2 || (pPars->nFrameMax && Frame >= pPars->nFrameMax) )
        return 0;
    if ( !pPars->fBackward )
    {
        if ( !pSearch->fFineFrames ) Step = Frame;
        else if ( Frame >= 8 ) Step = Abc_MaxInt((Frame + 3) / 4, Abc_MinInt(Frame, Step));
    }
    Frame += Abc_MinInt(Frame, Step);
    return pPars->nFrameMax ? Abc_MinInt(Frame, pPars->nFrameMax) : Frame;
}

/**Function*************************************************************

  Synopsis    [Grows a suspended query's conflict budget with saturation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManSearchGrowBudget( int Limit )
{
    if ( Limit <= 0 ) return 4096;
    return Limit >= INT_MAX / 2 ? INT_MAX : 2 * Limit;
}

/**Function*************************************************************

  Synopsis    [Tries a bounded last-frame search or restores the full target.]

  Description [Retain the transition mapping and global deadline.]

  SideEffects [Drops both image histories.]

  SeeAlso     []

***********************************************************************/
static void Imc_ManRetryTarget( Imc_Search_t * pSearch, int fShift )
{
    Imc_Man_t * p = &pSearch->Man;
    if ( p->pPars->fVerbose )
        Abc_Print( 1, "IMC: %s restart at depth %d, image %d, size %d.\n",
            fShift ? "last-frame" : "aggregate", pSearch->nFrames, pSearch->nImages,
            pSearch->pFront ? Gia_ManAndNum(pSearch->pFront) : 0 );
    Imc_ManImageStop( p );
    if ( pSearch->pBack )
    {
        Imc_ManClearRun( pSearch->pBack );
        ABC_FREE( pSearch->pBack );
    }
    p->fShift = fShift;
    p->fAggregate = !fShift;
    p->nImageCalls = pSearch->nRestarts = 0;
    pSearch->nFrames = 1;
    pSearch->Stage = 0;
}

/**Function*************************************************************

  Synopsis    [Returns 1 if proved, 0 with a checked CEX, or -1 if unknown.]

  Description [Forward frontiers overapproximate successors of Init;
  backward frontiers overapproximate predecessors of Bad. Their union
  closes by containment.
  A satisfiable image query is a real CEX only for the starting frontier;
  otherwise the bounded part is extended and interpolation restarts.]

  SideEffects [Stores a counterexample in pGia->pCexSeq.]

  SeeAlso     []

***********************************************************************/
// Suspend only between complete encoding operations, or inside a SAT query
// whose exact assumptions and proof stream are retained. No local wall clock
// discards an unfinished image chain in this cooperative search.
static int Imc_ManSearchRun( Imc_Search_t * pSearch, int nQueries, int nConflicts )
{
    Imc_Man_t * p = &pSearch->Man;
    Imc_Par_t * pPars = p->pPars;
    Gia_Man_t * pNext;
    int fCheckInvariant = pPars->fCheck || pPars->fCheckInvariant;
    int Status, NextFrame, Queries = 0, Result = -1;
    word ConfStart = p->nConflicts;
    if ( pSearch->fDone ) return -1;
    for ( ; ; )
    {
        if ( Imc_ManCheckStop(p->TimeStop) )
            break;
        if ( pPars->nFrameMax && pSearch->nFrames > pPars->nFrameMax )
            break;
        if ( (p->TimeSliceStop && Abc_Clock() >= p->TimeSliceStop) ||
             (nQueries && Queries >= nQueries) ||
             (nConflicts && p->nConflicts - ConfStart >= (word)nConflicts) )
            return -1;
        p->nQueryConfLimit = nConflicts ? nConflicts - (int)(p->nConflicts - ConfStart) : 0;
        if ( pSearch->Stage == 0 )
        {
            if ( p->fShift && pSearch->nFrames > 8 )
            {
                Imc_ManRetryTarget( pSearch, 0 );
                continue;
            }
            if ( p->fAdaptive && pSearch->nFrames == 1 ) p->tChain = Abc_Clock();
            if ( !Imc_ManBuildSuffix(p, pSearch->nFrames) )
                break;
            Imc_ManIndStart( p );
            Gia_ManStopP( &pSearch->pReached );
            Gia_ManStopP( &pSearch->pFront );
            pSearch->pFront = Imc_ManInitial( p->pGia, pPars->fBackward, pPars->fUseMiniSat && !p->fDirect );
            pSearch->nImages = 0;
            pSearch->Stage = 1;
        }
        if ( pSearch->Stage == 1 )
        {
            if ( !p->fIndPending ) Imc_ManSetFront( p, pSearch->pFront );
            Status = Imc_ManIndCheck( p );
            Queries++;
            if ( Status == l_Undef )
            {
                if ( p->fIndPending ) return -1;
                break;
            }
            if ( fCheckInvariant || p->fShift )
                pSearch->pReached = Imc_ManAccumulate( pSearch->pReached, pSearch->pFront, &pSearch->iReached );
            if ( Status == l_False )
            {
                if ( pSearch->pReached )
                {
                    Gia_ManAppendCo( pSearch->pReached, pSearch->iReached );
                    Gia_ManHashStop( pSearch->pReached );
                    pNext = Gia_ManCleanup( pSearch->pReached );
                    Gia_ManStop( pSearch->pReached );
                    pSearch->pReached = pNext;
                }
                if ( p->fShift )
                {
                    if ( !Imc_ManCheckShift(p, pSearch->pReached, pSearch->nFrames) )
                    {
                        Imc_ManRetryTarget( pSearch, 0 );
                        continue;
                    }
                    Result = 1;
                }
                else
                    Result = !fCheckInvariant || Imc_ManCheckInvariant(p, pSearch->pReached) ? 1 : -1;
                break;
            }
            pSearch->Stage = 2;
            continue;
        }
        if ( p->fAdaptive && !p->fShift && !p->fTriedStep && pSearch->nImages >= 1 &&
             pSearch->nFrames >= 2 && pSearch->nFrames <= 4 &&
             !pPars->fBackward )
        {
            int k = pSearch->nFrames, Count = pSearch->nImages;
            if ( (k == 2 && Count == 4) || p->Image.fPending )
            {
                p->fTriedStep = 1;
                if ( Imc_ManTryStep(p, k) )
                {
                    pPars->iFrame = k;
                    Result = 1;
                    if ( pPars->fCheck )
                    {
                        Cec_ParKind_t K;
                        Cec_ManKindSetDefaultParams( &K );
                        K.nFramesMax = k;
                        K.nTimeOutMs = K.nAndMax = K.nConfLimit = 0;
                        K.TimeToStop = p->TimeStop;
                        K.fVerbose = pPars->fVerbose;
                        if ( Cec_GiaKind(p->pGia, &K) != 1 ) Result = -1;
                        if ( pPars->fVerbose )
                            Abc_Print( 1, "IMC: independent step and base check = %d.\n", Result );
                    }
                    break;
                }
                // Recompute the remaining allowance after an unsuccessful step.
                if ( nConflicts ) continue;
            }
        }
        if ( p->fAdaptive && !p->fTriedFine && !p->fShift && !p->Image.fPending &&
             pSearch->nFrames == 4 && pSearch->nImages == 2 * pSearch->nFrames + 1 && p->nBrief >= 2 &&
             (word)Gia_ManAndNum(p->pGia) > 32 * (word)Gia_ManRegNum(p->pGia) )
        {
            p->fTriedFine = 1;
            Result = Imc_ManTryFine( p );
            if ( Result >= 0 || Imc_ManCheckStop(p->TimeStop) ) break;
            if ( nConflicts ) continue;
        }
        if ( p->fAdaptive && pSearch->nImages )
        {
            Result = Imc_ManResumeBackward( pSearch );
            if ( Result >= 0 || Imc_ManCheckStop(p->TimeStop) ) break;
            if ( nConflicts )
            {
                if ( p->nConflicts - ConfStart >= (word)nConflicts ) return -1;
                p->nQueryConfLimit = nConflicts - (int)(p->nConflicts - ConfStart);
            }
        }
        {
            word Before = p->nConflicts;
            // In a bounded probe, do not let the first approximate
            // successor after a cheap restart consume the entire budget.
            int fTrial = p->fAdaptive && pSearch->nRestarts == 1 && pSearch->nImages == 1 &&
                Before < 4096 && p->nQueryConfLimit > 4096;
            if ( fTrial ) p->nQueryConfLimit = 4096;
            pNext = Imc_ManChainImage( pSearch, &Status );
            if ( fTrial && Status == l_Undef && !pNext )
                break;
            if ( p->fAlarm == 1 )
            {
                p->fAlarm = 2;
                // A stalled SAT call may be searching an unreachable state.
                // If conflicts are cheap, leave the proof search alone.
                if ( Status == l_Undef && p->Image.fPending && !pNext && p->nConflicts - Before <= 256 )
                {
                    abctime Budget = Abc_Clock() - p->tChain;
                    if ( Budget < 2 * (abctime)CLOCKS_PER_SEC )
                        Budget = 2 * (abctime)CLOCKS_PER_SEC;
                    if ( Imc_ManBudgetPrefix(p->pGia, pPars, p->TimeStop, 3, Budget, 1536) )
                    {
                        Result = 0;
                        break;
                    }
                }
            }
        }
        Queries++;
        if ( Status == l_Undef && p->Image.fPending )
        {
            if ( p->fAdaptive ) continue;
            return -1;
        }
        if ( pPars->fVerbose )
        {
            Abc_Print( 1, "IMC: frame = %d  image = %d  ands = %d  ", pSearch->nFrames, pSearch->nImages, pNext ? Gia_ManAndNum(pNext) : 0 );
            Abc_PrintTime( 1, "Time", Abc_Clock() - p->timeTotal );
        }
        Gia_ManStopP( &pSearch->pFront );
        pSearch->pFront = pNext;
        if ( Status == l_Undef )
            break;
        if ( Status == l_True )
        {
            if ( pSearch->nImages == 0 )
            {
                Result = 0;
                break;
            }
            pSearch->nRestarts++;
            p->nBrief = pSearch->nImages == 1 ? p->nBrief + 1 : 0;
            NextFrame = Imc_ManSearchNextFrame( pSearch );
            if ( NextFrame == 0 )
                break;
            if ( p->fAdaptive && !p->fCompact && pSearch->nFrames == 1 &&
                 pSearch->nImages == 1 && Gia_ManRegNum(p->pGia) >= 256 &&
                 Vec_IntSize(p->vSharedUsed) < Gia_ManRegNum(p->pGia) / 2 &&
                 (word)Gia_ManAndNum(p->pGia) <= 32 * (word)Gia_ManRegNum(p->pGia) )
            {
                abctime Start = Abc_Clock();
                int Hit;
                p->fCompact = 1;
                Hit = Imc_ManBudgetPrefix( p->pGia, pPars, p->TimeStop, 64, 7 * (abctime)CLOCKS_PER_SEC, 2500 );
                if ( pPars->fVerbose )
                    Abc_Print( 1, "Compact prefix result %d time %.6f.\n",
                        Hit, (double)(Abc_Clock() - Start) / CLOCKS_PER_SEC );
                if ( Hit )
                {
                    Result = 0;
                    break;
                }
            }
            pSearch->nFrames = NextFrame;
            pSearch->Stage = 0;
            continue;
        }
        pPars->iFrame = Abc_MaxInt( pPars->iFrame, pSearch->nFrames + pSearch->nImages );
        pSearch->nImages++;
        pSearch->Stage = 1;
        if ( p->fShift && pSearch->nImages > 2 * pSearch->nFrames + 8 )
        {
            Imc_ManRetryTarget( pSearch, 0 );
            continue;
        }
        if ( (word)Gia_ManAndNum(pNext) >= 3 * (word)Gia_ManAndNum(p->pGia) &&
             !p->fShift && p->fProbed && !p->fAggregate && pSearch->nFrames >= 4 && pSearch->nFrames <= 8 &&
             Gia_ManAndNum(pNext) >= 8192 )
            Imc_ManRetryTarget( pSearch, Gia_ManAndNum(p->pGia) <= 32768 );
    }
    pSearch->fDone = 1;
    Imc_ManSearchClear( pSearch );
    return Result;
}

// Keep only the terminal result and diagnostic counters until the run ends.
/**Function*************************************************************

  Synopsis    [Releases the heavy state owned by a retained search.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_ManSearchClear( Imc_Search_t * pSearch )
{
    Imc_Man_t * p = &pSearch->Man;
    if ( pSearch->pBack )
    {
        Imc_ManClearRun( pSearch->pBack );
        ABC_FREE( pSearch->pBack );
    }
    Imc_ManUnrollStop( p );
    Vec_IntFreeP( &p->vSuffixClauses );
    Vec_IntFreeP( &p->vSuffixMap );
    Gia_ManStopP( &pSearch->pReached );
    Gia_ManStopP( &pSearch->pFront );
    Imc_ManImageStop( p );
    if ( p->Ind.pSat )
        sat_solver_delete( p->Ind.pSat );
    p->Ind.pSat = NULL;
    p->fIndPending = 0;
    Vec_IntFreeP( &p->vMapB );
    Vec_IntFreeP( &p->vFrontVars );
    Vec_IntFreeP( &p->vFrontUsed );
    Vec_IntFreeP( &p->vSharedUsed );
    Vec_IntFreeP( &p->vCnfStartB );
    Vec_IntFreeP( &p->vCnfCountB );
    Vec_IntFreeP( &p->vPrefix );
    Vec_IntFreeP( &p->vResets );
    Vec_IntFreeP( &p->vStates );
    if ( p->pCnfF )
        Cnf_DataFree( p->pCnfF );
    p->pCnfF = NULL;
    Vec_IntFreeP( &p->vImagePis );
    Vec_IntFreeP( &p->vImageBad );
    if ( p->pCnfB )
        Cnf_DataFree( p->pCnfB );
    p->pCnfB = NULL;
    if ( p->pCnf ) Cnf_DataFree( p->pCnf );
    p->pCnf = NULL;
    if ( p->pAig ) Aig_ManStop( p->pAig );
    p->pAig = NULL;
    Vec_IntFreeP( &p->vCnfStart );
    Vec_IntFreeP( &p->vCnfCount );
    Vec_IntFreeP( &p->vPis );
    Vec_IntFreeP( &p->vRos );
    Vec_IntFreeP( &p->vRis );
}

// Initialize a search once. Return 2 when its image loop is ready, or a
// terminal result from initial-state checking.
/**Function*************************************************************

  Synopsis    [Prepares a search and handles initial-state checks.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManSearchStart( Imc_Search_t * pSearch, Gia_Man_t * pGia, Imc_Par_t * pPars,
    abctime TimeStart, abctime TimeLimit, const Imc_Phase_t * pPhase )
{
    Imc_Man_t * p = &pSearch->Man;
    int Status, Result = -1;
    abctime TimeSetup = Abc_Clock();
    pSearch->nSliceConflicts = 4096;
    pSearch->Pars = *pPars;
    pPars = &pSearch->Pars;
    pSearch->nFrames = 1;
    p->pGia = pGia;
    // Chunked mapping pays off for larger transitions.
    // Compact unrollings retain whole-cone mapping across depth changes.
    p->fExtendUnroll = Gia_ManAndNum(pGia) >= 16384;
    p->pPars = pPars;
    p->timeTotal = TimeStart;
    p->TimeStop = pPars->nTimeOut ? p->timeTotal + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC : 0;
    if ( TimeLimit && (!p->TimeStop || TimeLimit < p->TimeStop) )
        p->TimeStop = TimeLimit;
    pPars->iFrame = -1;
    Abc_CexFreeP( &pGia->pCexSeq );
    if ( Gia_ManPoNum(pGia) != 1 || pGia->nConstrs )
    {
        Abc_Print( -1, "IMC requires one property with folded constraints.\n" );
        return Result;
    }
    if ( pPars->fVerbose )
        Abc_Print( 1, "IMC: Engine = %s %s.\n",
            pPars->fBackward ? "backward" : "forward", pPars->fUseMiniSat ? "MiniSat" : "CaDiCaL" );
    p->fDirect = pPhase->fDirect;
    p->fAdaptive = pPhase->fDirect && !pPhase->fFineRetry;
    pSearch->fFineFrames = pPhase->fFineRetry;
    Imc_ManPrepareTrans( p, pGia, p->fAdaptive );
    TimeSetup = Abc_Clock() - TimeSetup;
    if ( pPars->fVerbose )
        Abc_Print( 1, "IMC: Setup wall = %.6f s.\n", (double)TimeSetup / CLOCKS_PER_SEC );
    Status = Imc_ManCheckInitial( p );
    if ( Status == l_True )
    {
        pPars->iFrame = 0;
        Result = 0;
        return Result;
    }
    if ( Status == l_Undef )
        return Result;
    pPars->iFrame = 0;
    if ( Gia_ManRegNum(pGia) == 0 )
    {
        Result = 1;
        return Result;
    }
    return 2;
}

/**Function*************************************************************

  Synopsis    [Starts or resumes interpolation within the current phase limits.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManPerformInt( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart,
    abctime TimeLimit, Imc_Run_t * pRun, const Imc_Phase_t * pPhase )
{
    Imc_Search_t * pSearch = pRun->pSearch;
    Imc_Par_t * pReport = pPars;
    Imc_Man_t * p;
    int Result = 2, fSearched = 0, nSliceQueries = 4;
    if ( pSearch == NULL )
    {
        pRun->pSearch = pSearch = ABC_CALLOC( Imc_Search_t, 1 );
        Result = Imc_ManSearchStart(pSearch, pGia, pPars, TimeStart, TimeLimit, pPhase);
    }
    else if ( pPars->fVerbose )
        Abc_Print( 1, "IMC: Resuming %s at depth %d, image %d, stage %d.\n",
            pPars->fBackward ? "backward" : "forward", pSearch->nFrames, pSearch->nImages, pSearch->Stage );
    p = &pSearch->Man;
    pPars = &pSearch->Pars;
    pPars->fVerbose = pReport->fVerbose;
    p->TimeSliceStop = pPhase->TimeSliceStop;
    if ( Result == 2 )
    {
        word Before = p->nConflicts;
        fSearched = 1;
        if ( !pPars->fBackward && pSearch->nImages >= 8 &&
             pSearch->pFront && Gia_ManAndNum(pSearch->pFront) <= Imc_ManFrontierWorkLimit(pGia) )
            nSliceQueries = 16;
        Result = Imc_ManSearchRun( pSearch, pPhase->nProbeQueries ? pPhase->nProbeQueries :
            pPhase->fResume ? nSliceQueries : 0,
            pPhase->nProbeQueries ? pPhase->nProbeConflicts : pPhase->fResume ? pSearch->nSliceConflicts : 0 );
        if ( pPhase->pnConflicts )
            *pPhase->pnConflicts += p->nConflicts - Before;
    }
    pReport->iFrame = pPars->iFrame;
    if ( pPars->fVerbose )
    {
        Abc_PrintTime( 1, "Image SAT cumulative", p->timeSat );
        Abc_PrintTime( 1, "Interpolation cumulative", p->timeItp );
        Abc_PrintTime( 1, "Induction cumulative", p->timeInd );
        Abc_Print( 1, "IMC: Cumulative conflicts = %llu; MiniSat visits = %llu; raw interpolant nodes = %llu.\n",
            (unsigned long long)p->nConflicts, (unsigned long long)p->nSatVisits, (unsigned long long)p->nItpNodes );
    }
    if ( pPhase->fResume )
    {
        int fPending = p->Image.fPending || p->fIndPending;
        if ( !fSearched )
        {
            pSearch->fDone = 1;
            Imc_ManSearchClear( pSearch );
        }
        if ( !fPending ) pSearch->nSliceConflicts = 4096;
        else if ( !pPhase->nProbeQueries )
            pSearch->nSliceConflicts = Imc_ManSearchGrowBudget( pSearch->nSliceConflicts );
    }
    return Result;
}

/**Function*************************************************************

  Synopsis    [Makes bad a state predicate and checks the original CEX.]

  Description [Backward images start from a state set. A fresh register
  delays the property by one cycle, allowing arbitrary input-dependent
  bad outputs without existential quantification or a change in safety.]

  SideEffects [Stores a counterexample in pGia->pCexSeq.]

  SeeAlso     []

***********************************************************************/
static int Imc_ManPerformCoreRun( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart, abctime TimeLimit, Imc_Run_t * pRun, const Imc_Phase_t * pPhase )
{
    Gia_Man_t * pNew;
    Gia_Obj_t * pObj;
    Abc_Cex_t * pCex;
    int i, iBad, Result, nBits;
    Abc_CexFreeP( &pGia->pCexSeq );
    pPars->iFrame = -1;
    if ( Imc_ManCheckStop(TimeLimit) )
        return -1;
    if ( !pRun->pSearch && pPars->fBackward )
        pRun->fBadInputs = Imc_ManBadHasInputs( pGia );
    if ( !pRun->fBadInputs )
        return Imc_ManPerformInt( pGia, pPars, TimeStart, TimeLimit, pRun, pPhase );
    pNew = pRun->pDelayed;
    if ( pNew == NULL )
    {
        pNew = Gia_ManStart( Gia_ManObjNum(pGia) + 2 );
        Gia_ManConst0(pGia)->Value = 0;
        Gia_ManForEachCi( pGia, pObj, i )
            pObj->Value = Gia_ManAppendCi( pNew );
        iBad = Gia_ManAppendCi( pNew );
        Gia_ManForEachAnd( pGia, pObj, i )
            pObj->Value = Gia_ManAppendAnd( pNew, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );
        Gia_ManAppendCo( pNew, iBad );
        Gia_ManForEachRi( pGia, pObj, i )
            Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(pObj) );
        Gia_ManAppendCo( pNew, Gia_ObjFanin0Copy(Gia_ManPo(pGia, 0)) );
        Gia_ManSetRegNum( pNew, Gia_ManRegNum(pGia) + 1 );
        pRun->pDelayed = pNew;
    }
    Result = Imc_ManPerformInt( pNew, pPars, TimeStart, TimeLimit, pRun, pPhase );
    if ( Result == 0 )
    {
        assert( pNew->pCexSeq && pNew->pCexSeq->iFrame > 0 );
        pCex = Abc_CexAlloc( Gia_ManRegNum(pGia), Gia_ManPiNum(pGia), pNew->pCexSeq->iFrame );
        pCex->iPo = 0;
        pCex->iFrame = pNew->pCexSeq->iFrame - 1;
        nBits = pNew->pCexSeq->iFrame * pCex->nPis;
        for ( i = 0; i < nBits; i++ )
            if ( Imc_CexHasBit(pNew->pCexSeq->pData, pNew->pCexSeq->nRegs + i) )
                Imc_CexSetBit( pCex->pData, pCex->nRegs + i );
        if ( Gia_ManVerifyCex(pGia, pCex, 0) )
            pGia->pCexSeq = pCex;
        else
        {
            Abc_Print( -1, "IMC: Original counterexample verification failed.\n" );
            Abc_CexFree( pCex );
            Result = -1;
        }
    }
    pPars->iFrame = Abc_MaxInt( -1, pPars->iFrame - 1 );
    return Result;
}

// Each phase owns its local frame counter, including a possible delayed
// bad register. Publish the maximum after mapping back to original frames.
/**Function*************************************************************

  Synopsis    [Runs a phase while preserving the maximum checked frame.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ManPerformCore( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart, abctime TimeLimit, Imc_Run_t * pRun, const Imc_Phase_t * pPhase )
{
    int iFrame = pPars->iFrame;
    int Result = Imc_ManPerformCoreRun( pGia, pPars, TimeStart, TimeLimit, pRun, pPhase );
    pPars->iFrame = Abc_MaxInt( iFrame, pPars->iFrame );
    return Result;
}

/**Function*************************************************************

  Synopsis    [Checks the six-frame prefix of an input-heavy transition.]

  Description [The probe accepts only replayed witnesses.]

  SideEffects [May install a checked witness.]

  SeeAlso     [Imc_ManBudgetPrefix]

***********************************************************************/
static int Imc_ManTryShort( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime Stop )
{
    Saig_ParBmc_t Bmc;
    Aig_Man_t * pAig;
    abctime Start = Abc_Clock();
    int Result;
    if ( !Gia_ManRegNum(pGia) || (word)Gia_ManPiNum(pGia) <= 4 * (word)Gia_ManRegNum(pGia) ||
         (word)Gia_ManAndNum(pGia) >= 12 * (word)Gia_ManPiNum(pGia) ||
         Imc_ManCheckStop(Stop) || (Stop && Stop - Start < (abctime)CLOCKS_PER_SEC * 2) )
        return 0;
    pAig = Gia_ManToAigSimple( pGia );
    Saig_ParBmcSetDefaultParams( &Bmc );
    Bmc.nFramesMax = pPars->nFrameMax && pPars->nFrameMax < 5 ? pPars->nFrameMax + 1 : 6;
    Bmc.nTimeOut = 2;
    Bmc.nConfLimit = 1000;
    Bmc.fSilent = 1;
    if ( Imc_ManStopActive() ) Bmc.pFuncStop = Imc_ManStopId;
    Result = Saig_ManBmcScalable( pAig, &Bmc );
    if ( pPars->fVerbose )
        Abc_Print( 1, "IMC: short prefix result %d after %.6f s.\n", Result, (double)(Abc_Clock()-Start) / CLOCKS_PER_SEC );
    if ( Result == 0 && pAig->pSeqModel && Gia_ManVerifyCex(pGia, pAig->pSeqModel, 0) )
    {
        Abc_CexFreeP( &pGia->pCexSeq );
        pGia->pCexSeq = pAig->pSeqModel;
        pAig->pSeqModel = NULL;
        pPars->iFrame = pGia->pCexSeq->iFrame;
    }
    Aig_ManStop( pAig );
    return pGia->pCexSeq != NULL;
}

/**Function*************************************************************

  Synopsis    [Runs forward interpolation within the caller's limits.]

  Description [Returns 1 for a proof, 0 for a checked counterexample and -1
  for an inconclusive search. The checked MiniSat mode retains its search
  state between image queries.]

  SideEffects [Updates the frame count and replaces the counterexample.]

  SeeAlso     [Imc_ManPerform2]

***********************************************************************/
static int Imc_ManPerform2Entry( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeLimit, int nConfLimit )
{
    Imc_Run_t Run;
    Imc_Phase_t Phase;
    Imc_Par_t Pars;
    abctime Start = Abc_Clock();
    abctime Stop = pPars->nTimeOut ? Start + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC : 0;
    int fRetain = pPars->fUseMiniSat && pPars->fCheckInvariant && !nConfLimit;
    int Result;
    if ( TimeLimit && (!Stop || TimeLimit < Stop) )
        Stop = TimeLimit;
    memset( &Run, 0, sizeof(Run) );
    Imc_ManPhaseSet( &Phase, nConfLimit > 0 ? 128 : 0, nConfLimit );
    Phase.fDirect = !fRetain;
    Phase.fFineRetry = Phase.fResume = fRetain;
    Imc_ManSetDefaultParams( &Pars );
    Pars.nTimeOut = pPars->nTimeOut;
    Pars.nFrameMax = pPars->nFrameMax;
    Pars.fSilent = pPars->fSilent;
    Pars.fCheck = pPars->fCheck;
    Pars.fCheckInvariant = pPars->fCheckInvariant;
    Pars.fVerbose = pPars->fVerbose;
    pPars->iFrame = -1;
    Abc_CexFreeP( &pGia->pCexSeq );
    Pars.fUseMiniSat = fRetain;
    if ( Gia_ManPoNum(pGia) != 1 || pGia->nConstrs || Gia_ManXorNum(pGia) ||
         Gia_ManMuxNum(pGia) || Gia_ManBufNum(pGia) )
    {
        Abc_Print( -1, "IMC requires a standard single-property AIG and concrete forward search.\n" );
        return -1;
    }
    if ( Imc_ManSimulateFrames(pGia, &Pars, Start, 0, 4) || Imc_ManTryShort(pGia, &Pars, Stop) ||
         (Gia_ManObjNum(pGia) > 2000000 && Imc_ManBudgetPrefix(pGia, &Pars, Stop, 4, 0, 1536)) )
        Result = 0;
    else
    {
        do
            Result = Imc_ManPerformCore( pGia, &Pars, Start, Stop, &Run, &Phase );
        while ( fRetain && Result < 0 && Run.pSearch && !Run.pSearch->fDone && !Imc_ManCheckStop(Stop) );
    }
    pPars->iFrame = Pars.iFrame;
    Imc_ManClearRun( &Run );
    if ( !pPars->fSilent )
    {
        Abc_Print( 1, "IMC: %s.  ", Result == 1 ? "Property proved" :
            Result == 0 ? "Property disproved" : "Undecided" );
        Abc_PrintTime( 1, "Time", Abc_Clock() - Start );
    }
    return Result;
}

/**Function*************************************************************

  Synopsis    [Runs incremental interpolation with its own time limit.]

  Description []

  SideEffects [Updates the verification result and counterexample.]

  SeeAlso     [Imc_ManPerform2WithStop]

***********************************************************************/
int Imc_ManPerform2( Gia_Man_t * pGia, Imc_Par_t * pPars )
{
    return Imc_ManPerform2Entry( pGia, pPars, 0, 0 );
}

typedef struct Imc_Stop_t_ Imc_Stop_t;
struct Imc_Stop_t_
{
    int (*pFuncStop)(void *);
    void * pData;
    int fStopped;
};
#if ABC_HAS_THREAD_LOCAL
static ABC_THREAD_LOCAL Imc_Stop_t * s_pImcStop = NULL;
#endif

/**Function*************************************************************

  Synopsis    [Checks a local deadline and an optional scoped cancellation.]

  Description [The callback is latched for one invocation.]

  SideEffects []

  SeeAlso     [Imc_ManPerform2WithStop]

***********************************************************************/
int Imc_ManCheckStop( abctime TimeStop )
{
    int Stop = TimeStop && Abc_Clock() >= TimeStop;
#if ABC_HAS_THREAD_LOCAL
    if ( s_pImcStop )
    {
        if ( !s_pImcStop->fStopped && s_pImcStop->pFuncStop )
            s_pImcStop->fStopped = s_pImcStop->pFuncStop( s_pImcStop->pData );
        Stop |= s_pImcStop->fStopped;
    }
#endif
    return Stop;
}

/**Function*************************************************************

  Synopsis    [Tests whether this invocation requested a SAT callback.]

  Description []

  SideEffects []

  SeeAlso     [Imc_ManStopId]

***********************************************************************/
int Imc_ManStopActive( void )
{
#if ABC_HAS_THREAD_LOCAL
    return s_pImcStop && s_pImcStop->pFuncStop;
#else
    return 0;
#endif
}

/**Function*************************************************************

  Synopsis    [Adapts scoped cancellation to the classic SAT interface.]

  Description []

  SideEffects []

  SeeAlso     [Imc_ManCheckStop]

***********************************************************************/
int Imc_ManStopId( int RunId )
{
    (void)RunId;
    return Imc_ManCheckStop( 0 );
}

/**Function*************************************************************

  Synopsis    [Runs interpolation with invocation-local cancellation.]

  Description [Nested invocations restore the previous thread-local scope.
  A platform without thread-local storage rejects an optional callback.]

  SideEffects [Updates the verification result and counterexample.]

  SeeAlso     [Imc_ManPerform2]

***********************************************************************/
int Imc_ManPerform2WithStop( Gia_Man_t * pGia, Imc_Par_t * pPars,
    abctime TimeLimit, int (*pFuncStop)(void *), void * pStopData )
{
    int Result;
#if ABC_HAS_THREAD_LOCAL
    Imc_Stop_t Stop = { pFuncStop, pStopData, 0 }, * pPrevious = s_pImcStop;
    s_pImcStop = &Stop;
    if ( Imc_ManCheckStop(TimeLimit) )
#else
    (void)pStopData;
    if ( pFuncStop || Imc_ManCheckStop(TimeLimit) )
#endif
    {
        if ( pGia ) Abc_CexFreeP( &pGia->pCexSeq );
        pPars->iFrame = -1;
        Result = -1;
    }
    else
        Result = Imc_ManPerform2Entry( pGia, pPars, TimeLimit, pPars->nConfLimit );
#if ABC_HAS_THREAD_LOCAL
    s_pImcStop = pPrevious;
#endif
    return Result;
}

/**Function*************************************************************

  Synopsis    [Searches for a concrete counterexample by simulation or a bounded walk.]

  Description []

***********************************************************************/
int Imc_ManFindCexWithStop( Gia_Man_t * pGia, Imc_Par_t * pPars,
    abctime Budget, int Mode, int (*pFuncStop)(void *), void * pStopData )
{
    int Result = 0;
    abctime Start = Abc_Clock(), Deadline = Start + Budget;
#if ABC_HAS_THREAD_LOCAL
    Imc_Stop_t Stop = { pFuncStop, pStopData, 0 }, * pPrevious = s_pImcStop;
    s_pImcStop = &Stop;
#else
    (void)pStopData;
    if ( pFuncStop ) return 0;
#endif
    Abc_CexFreeP(&pGia->pCexSeq);
    if ( Budget > 0 && !Imc_ManCheckStop(Deadline) && (Mode & 1) )
    {
        abctime Slice = (Mode & 2) ? Budget/4 : Budget;
        if ( (Mode & 2) && Slice > CLOCKS_PER_SEC/10 ) Slice = CLOCKS_PER_SEC/10;
        if ( Slice > 0 ) Result = Imc_ManSimulateFrames(pGia, pPars, Start, Slice, 0);
    }
    if ( !Result && !Imc_ManCheckStop(Deadline) && (Mode & 2) )
        Result = Imc_ManWalk(pGia, pPars, Start, Deadline-Abc_Clock());
#if ABC_HAS_THREAD_LOCAL
    s_pImcStop = pPrevious;
#endif
    return Result;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
