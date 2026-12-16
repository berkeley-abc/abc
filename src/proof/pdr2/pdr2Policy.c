/**CFile****************************************************************

  FileName    [pdr2Policy.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Property directed reachability, second implementation.]

  Synopsis    [Selects and runs PDR strategies using the property and transition relation.]

  Author      [ABC contributors]

  Date        [Started November 2026.]

***********************************************************************/

#include <limits.h>
#include "pdr2Int.h"
#include "aig/gia/giaAig.h"
#include "proof/ssw/ssw.h"
#include "proof/imc/imc.h"
#include "sat/bmc/bmc.h"
#include "sat/bsat/satSolver.h"
#include "misc/vec/vecHsh.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

enum { PDR2_STAGE_UNCHECKED = -1, PDR2_STAGE_DIRECT, PDR2_STAGE_WITNESS, PDR2_STAGE_STRIDE,
       PDR2_STAGE_RESET, PDR2_STAGE_SEARCH, PDR2_STAGE_TERNARY };
typedef struct Pdr2_PolicyStage_t_ Pdr2_PolicyStage_t;
typedef struct Pdr2_Policy_t_ Pdr2_Policy_t;
struct Pdr2_PolicyStage_t_
{
    const char * pName, * pFlags, * pCommand;
    int nSeconds, nOptions, Checked;
    const char * pKeys[32];
    char Values[32][32];
};
struct Pdr2_Policy_t_
{
    int nStages;
    Pdr2_PolicyStage_t Stages[32];
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Follows register transitions to normalize a time-indexed literal.]

  Description []

***********************************************************************/
// Follow at most two next-state edges. A term retains its time coordinate:
// the same input at different steps represents different Boolean variables.
static void Pdr2_PolicyNormalize( Aig_Man_t * pAig, int * pFrame, int * pLit )
{
    int nPis = Saig_ManPiNum(pAig);
    Aig_Obj_t * pObj;
    while ( *pFrame )
    {
        pObj = Aig_ManObj(pAig, Abc_Lit2Var(*pLit));
        if ( !Aig_ObjIsCi(pObj) || Aig_ObjCioId(pObj) < nPis ) break;
        *pLit = Aig_ObjToLit(Aig_ObjChild0(Saig_ManLi(pAig, Aig_ObjCioId(pObj) - nPis))) ^ Abc_LitIsCompl(*pLit);
        --*pFrame;
    }
}

/**Function*************************************************************

  Synopsis    [Collects bounded conjunction or disjunction leaves at a specified time.]

  Description []

***********************************************************************/
static int Pdr2_PolicyFlatten( Aig_Man_t * pAig, int Frame, int Lit, int Polarity,
                             int * pSeen, int Stamp, Vec_Int_t * vWork, Vec_Int_t * vLeaves )
{
    int nObjs = Aig_ManObjNumMax(pAig), nSeen = 0, Key;
    Aig_Obj_t * pObj;
    Vec_IntClear(vWork);
    Vec_IntClear(vLeaves);
    Vec_IntPushTwo(vWork, Frame, Lit);
    while ( Vec_IntSize(vWork) && nSeen < 4096 )
    {
        Lit = Vec_IntPop(vWork);
        Frame = Vec_IntPop(vWork);
        Pdr2_PolicyNormalize(pAig, &Frame, &Lit);
        Key = 2 * nObjs * Frame + Lit;
        assert( Key >= 0 && Key < 6 * nObjs );
        if ( pSeen[Key] == Stamp ) continue;
        pSeen[Key] = Stamp;
        nSeen++;
        pObj = Aig_ManObj(pAig, Abc_Lit2Var(Lit));
        if ( Abc_LitIsCompl(Lit) == Polarity && Aig_ObjIsNode(pObj) )
        {
            int Lit0 = Aig_ObjToLit(Aig_ObjChild0(pObj));
            int Lit1 = Aig_ObjToLit(Aig_ObjChild1(pObj));
            // Binary AIGER puts the larger fanin first. Canonical traversal
            // keeps the bounded measurements stable after native hashing.
            Vec_IntPushTwo(vWork, Frame, Abc_MaxInt(Lit0, Lit1) ^ Polarity);
            Vec_IntPushTwo(vWork, Frame, Abc_MinInt(Lit0, Lit1) ^ Polarity);
        }
        else
            Vec_IntPushTwo(vLeaves, Frame, Lit);
    }
    return Vec_IntSize(vWork) != 0;
}

static const char * const Pdr2_PolicyFeatureNames[12] = {
    "inputs", "flops", "ands", "cone0_flops", "cone0_inputs", "cone0_ands",
    "look0_terms", "look0_max_or", "look0_capped", "look2_terms", "look2_max_or", "look2_capped" };

/**Function*************************************************************

  Synopsis    [Measures the input, register and property cones used for stage selection.]

  Description []

***********************************************************************/
static int Pdr2_PolicyFeatures( Aig_Man_t * pAig, int * Features )
{
    int nObjs = Aig_ManObjNumMax(pAig), * pSeen;
    int i, d, k, Id, Stamp = 1, Bad, Width;
    Vec_Int_t * vWork, * vTerms, * vLeaves;
    Aig_Obj_t * pObj;
    if ( Saig_ManPoNum(pAig) != 1 || Saig_ManConstrNum(pAig) || Aig_ManBufNum(pAig) || Aig_ManExorNum(pAig) ||
         nObjs > INT_MAX / 6 || (size_t)nObjs > (size_t)-1 / (6 * sizeof(int)) )
        return 0;
    memset(Features, 0, 12 * sizeof(int));
    Features[0] = Saig_ManPiNum(pAig);
    Features[1] = Aig_ManRegNum(pAig);
    Features[2] = Aig_ManNodeNum(pAig);
    pSeen = ABC_CALLOC(int, (size_t)6 * nObjs);
    vWork = Vec_IntAlloc(256);
    vTerms = Vec_IntAlloc(256);
    vLeaves = Vec_IntAlloc(256);
    Bad = Aig_ObjToLit(Aig_ObjChild0(Aig_ManCo(pAig, 0)));
    Vec_IntPush(vWork, Abc_Lit2Var(Bad));
    while ( Vec_IntSize(vWork) )
    {
        Id = Vec_IntPop(vWork);
        if ( pSeen[Id] == Stamp ) continue;
        pSeen[Id] = Stamp;
        pObj = Aig_ManObj(pAig, Id);
        if ( Aig_ObjIsNode(pObj) )
        {
            Features[5]++;
            Vec_IntPush(vWork, Aig_ObjFaninId0(pObj));
            Vec_IntPush(vWork, Aig_ObjFaninId1(pObj));
        }
        else if ( Aig_ObjIsCi(pObj) )
            Features[Aig_ObjCioId(pObj) < Features[0] ? 4 : 3]++;
    }
    for ( d = 0; d <= 2; d += 2 )
    {
        k = 6 + 3 * (d / 2);
        Features[k+2] = Pdr2_PolicyFlatten(pAig, d, Bad, 0, pSeen, ++Stamp, vWork, vTerms);
        Features[k] = Vec_IntSize(vTerms) / 2;
        for ( i = 0; i < Vec_IntSize(vTerms); i += 2 )
        {
            Pdr2_PolicyFlatten(pAig, Vec_IntEntry(vTerms,i), Vec_IntEntry(vTerms,i+1),
                              1, pSeen, ++Stamp, vWork, vLeaves);
            Width = Vec_IntSize(vLeaves) / 2;
            Features[k+1] = Abc_MaxInt(Features[k+1], Width);
        }
    }
    ABC_FREE(pSeen);
    Vec_IntFree(vWork);
    Vec_IntFree(vTerms);
    Vec_IntFree(vLeaves);
    return 1;
}

/**Function*************************************************************

  Synopsis    [Writes the structural measurements as a JSON object.]

  Description []

***********************************************************************/
static void Pdr2_PolicyPrintFeatures( int * Features )
{
    int i;
    if ( Features == NULL ) { Abc_Print(1, "null"); return; }
    Abc_Print(1, "{");
    for ( i = 0; i < 12; i++ )
        Abc_Print(1, "%s\"%s\":%d", i ? "," : "", Pdr2_PolicyFeatureNames[i], Features[i]);
    Abc_Print(1, "}");
}

/**Function*************************************************************

  Synopsis    [Prints the feature record for the current safety property.]

  Description []

***********************************************************************/
void Pdr2_ManPrintFeatures( Aig_Man_t * pAig )
{
    int Features[12], fValid = Pdr2_PolicyFeatures(pAig, Features);
    Abc_Print(1, "PDR2_FEATURES ");
    Pdr2_PolicyPrintFeatures(fValid ? Features : NULL);
    Abc_Print(1, "\n");
}

/**Function*************************************************************

  Synopsis    [Sets a numeric option in a policy stage.]

  Description []

***********************************************************************/
static void Pdr2_PolicyOption( Pdr2_PolicyStage_t * p, const char * pKey, int Value )
{
    int i;
    for ( i = 0; i < p->nOptions; i++ ) if ( !strcmp(p->pKeys[i], pKey) ) break;
    assert(i < 32);
    if ( i == p->nOptions ) p->pKeys[p->nOptions++] = pKey;
    snprintf(p->Values[i], sizeof(p->Values[i]), "%d", Value);
}

/**Function*************************************************************

  Synopsis    [Appends a stage with its name, time budget and PDR flags.]

  Description []

***********************************************************************/
static Pdr2_PolicyStage_t * Pdr2_PolicyAdd( Pdr2_Policy_t * p, const char * pName, int Seconds, const char * pFlags )
{
    Pdr2_PolicyStage_t * s;
    assert(p->nStages < 32);
    s = &p->Stages[p->nStages++];
    s->pName = pName; s->nSeconds = Seconds; s->pFlags = pFlags ? pFlags : "-g -B 0";
    Pdr2_PolicyOption(s, "PDR2_COMPACT", 1);
    return s;
}

/**Function*************************************************************

  Synopsis    [Chooses a preliminary check for the beginning of the schedule.]

  Description [Try a bounded forward search before reverse PDR or BMC
  when the next stage would use the same forward search anyway.
  When a broad property narrows after two steps, give ordinary
  PDR a small propagation allowance before paying for interpolation.
  Otherwise look for a reset certificate if a latch records failure.]

  SideEffects [Updates the stage list.]

  SeeAlso     [Pdr2_PolicyBuild]

***********************************************************************/
static void Pdr2_PolicyPrecheck( Pdr2_Policy_t * p, Aig_Man_t * pAig, int * pFeatures )
{
    Aig_Obj_t * pObj, * pBad = Aig_ObjChild0(Aig_ManCo(pAig, 0));
    Pdr2_PolicyStage_t First, * s;
    int i;
    // Try the next forward strategy briefly. Keep both original stages
    // so an inconclusive probe does not take away the full forward run.
    if ( p->nStages >= 2 && p->nStages < 32 &&
         ((!strcmp(p->Stages[0].pName, "reverse") && !strcmp(p->Stages[1].pName, "ordinary")) ||
          (!strcmp(p->Stages[0].pName, "bounded-witness") && !strcmp(p->Stages[1].pName, "input-search"))) )
    {
        int fInputs = !strcmp(p->Stages[1].pName, "input-search");
        First = p->Stages[1];
        First.pName = fInputs ? "input-search-probe" : "ordinary-probe";
        First.nSeconds = fInputs ? p->Stages[0].nSeconds : 2;
        memmove(p->Stages + 1, p->Stages, p->nStages * sizeof(First));
        p->Stages[0] = First;
        p->nStages++;
        return;
    }
    if ( p->nStages != 1 || strcmp(p->Stages[0].pName, "ordinary") ||
         Aig_ManRegNum(pAig) > 8192 || Aig_ManObjNumMax(pAig) > 150000 ) return;
    if ( pFeatures[3] > pFeatures[1]/2 && pFeatures[9] <= 2 && pFeatures[10] <= 4 )
    {
        Pdr2_PolicyAdd(p, "interpolation", 32, NULL)->pCommand = "imc";
        *Pdr2_PolicyAdd(p, "ordinary", 900, NULL) = p->Stages[0];
        p->Stages[0].pName = "ordinary-probe";
        p->Stages[0].nSeconds = 2;
        return;
    }
    Saig_ManForEachLi( pAig, pObj, i )
        if ( Aig_ObjChild0(pObj) == pBad ) break;
    if ( i == Aig_ManRegNum(pAig) ) return;
    s = Pdr2_PolicyAdd(p, "reset-certificate", 8, NULL);
    s->pCommand = "tail";
    Pdr2_PolicyOption(s, "PDR2_TAIL_DEPTH", 4);
    Pdr2_PolicyOption(s, "PDR2_TAIL_GUARD_ONLY", 1);
    First = p->Stages[1];
    p->Stages[1] = p->Stages[0];
    p->Stages[0] = First;
}

/**Function*************************************************************

  Synopsis    [Prepends a bounded CTG search in the alternative multiplexer encoding.]

***********************************************************************/
static void Pdr2_PolicyMuxFirst( Pdr2_Policy_t * p, Aig_Man_t * pAig, Pdr2_Par_t * pPars, abctime Stop )
{
    const char * pValue = Gip_OptionGet("PDR2_JOINT_MUX");
    Pdr2_PolicyStage_t First, * s;
    int Seconds = pValue ? Abc_MinInt(60, atoi(pValue)) : 0;
    if ( Seconds <= 0 || p->nStages >= 32 || !Pdr2_ManHasMuxReduction(pAig, pPars, Stop) ) return;
    s = Pdr2_PolicyAdd(p, "mux-encoding", Seconds, "-g -B 0 -S 1");
    Pdr2_PolicyOption(s, "PDR2_MUX_PHASE", 1);
    Pdr2_PolicyOption(s, "PDR2_COI", 1);
    Pdr2_PolicyOption(s, "PDR2_BMC", 0);
    First = *s;
    memmove(p->Stages + 1, p->Stages, (p->nStages - 1) * sizeof(First));
    p->Stages[0] = First;
}

/**Function*************************************************************

  Synopsis    [Schedules a bounded search for a concrete witness.]

  Description []

***********************************************************************/
static void Pdr2_PolicyBmc( Pdr2_Policy_t * p, int Seconds )
{
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd(p, "bounded-witness", Seconds, NULL);
    s->Checked = PDR2_STAGE_WITNESS;
    Pdr2_PolicyOption(s, "PDR2_BMCFIRST", Seconds);
    Pdr2_PolicyOption(s, "PDR2_BMC_CONFS", 5000);
    Pdr2_PolicyOption(s, "PDR2_BMC_FRAMES", 64);
    Pdr2_PolicyOption(s, "PDR2_BMC_ONLY", 1);
}

/**Function*************************************************************

  Synopsis    [Schedules grouped transitions with a shared 180-second budget.]

  Description []

***********************************************************************/
static void Pdr2_PolicyStride( Pdr2_Policy_t * p, int Stride, int fRetry )
{
    Pdr2_PolicyStage_t * s;
    int i, Budgets[2] = { 180, 160 };
    if ( fRetry ) Budgets[0] = 20;
    for ( i = 0; i <= fRetry; i++ )
    {
        s = Pdr2_PolicyAdd(p, i ? "stride-retry" : "temporal-stride", Budgets[i], NULL);
        s->Checked = PDR2_STAGE_STRIDE;
        Pdr2_PolicyOption(s, "PDR2_STRIDE", Stride);
        Pdr2_PolicyOption(s, "PDR2_STRIDE_TIME", Budgets[i]);
        Pdr2_PolicyOption(s, "PDR2_STRIDE_ONLY", 1);
    }
}

/**Function*************************************************************

  Synopsis    [Searches at one bounded depth and leaves earlier depths to PDR.]

***********************************************************************/
static void Pdr2_PolicyTarget( Pdr2_PolicyStage_t * s, int Seconds, int Depth )
{
    s->Checked = PDR2_STAGE_WITNESS;
    Pdr2_PolicyOption(s, "PDR2_BMCFIRST", Seconds);
    Pdr2_PolicyOption(s, "PDR2_BMC_HORIZON", Depth);
    Pdr2_PolicyOption(s, "PDR2_BMC_ONLY", 1);
    if ( Gip_OptionGet("PDR2_JOINT_TERMS") )
        Pdr2_PolicyOption(s, "PDR2_BMC_TERMS", Abc_MaxInt(1, Abc_MinInt(64, atoi(Gip_OptionGet("PDR2_JOINT_TERMS")))));
    if ( Gip_OptionGet("PDR2_JOINT_LIVE") )
        Pdr2_PolicyOption(s, "PDR2_BMC_WINDOW", Abc_MaxInt(0, Abc_MinInt(2, atoi(Gip_OptionGet("PDR2_JOINT_LIVE")))));
    if ( Gip_OptionGet("PDR2_JOINT_POLAR") )
        Pdr2_PolicyOption(s, "PDR2_BMC_POLAR", 1);
}

/**Function*************************************************************

  Synopsis    [Adds a bounded witness stage on the concrete machine.]

***********************************************************************/
static void Pdr2_PolicyHorizon( Pdr2_Policy_t * p, int Seconds, int Depth )
{
    Pdr2_PolicyTarget(Pdr2_PolicyAdd(p, "fixed-depth-witness", Seconds, NULL), Seconds, Depth);
}

/**Function*************************************************************

  Synopsis    [Selects the PDR search used on a post-reset transition relation.]

***********************************************************************/
static void Pdr2_PolicyTail( Pdr2_Policy_t * p, int Seconds, int Depth, int fRefine, int Style )
{
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd(p, "post-reset", Seconds, NULL);
    s->pCommand = "tail";
    s->Checked = PDR2_STAGE_RESET;
    Pdr2_PolicyOption(s, "PDR2_TAIL_DEPTH", Depth);
    if ( fRefine ) Pdr2_PolicyOption(s, "PDR2_TAIL_REFINE", 1);
    if ( Style == 1 || Style == 5 || Style == 6 ) Pdr2_PolicyOption(s, "PDR2_DROP_HISTORY", 3);
    if ( Style == 2 )
    {
        Pdr2_PolicyOption(s, "PDR2_STRIDE", 2);
        Pdr2_PolicyOption(s, "PDR2_STRIDE_TIME", Seconds);
        Pdr2_PolicyOption(s, "PDR2_STRIDE_ONLY", 1);
    }
    if ( Style == 3 )
    {
        Pdr2_PolicyOption(s, "PDR2_INPUT_DECISIONS", 1);
        Pdr2_PolicyOption(s, "PDR2_CNFJUST", 1);
        Pdr2_PolicyOption(s, "PDR2_VERIFY_POLICY", 1);
    }
    if ( Style == 4 ) Pdr2_PolicyOption(s, "PDR2_MIC_GROUP", 4);
    if ( Style == 5 ) s->pFlags = "-g -B 0 -U 1";
    if ( Style == 6 ) Pdr2_PolicyOption(s, "PDR2_MICFAIL", 1);
    if ( Style == 7 ) s->pFlags = "-t -g";
    if ( Style == 8 ) s->pFlags = "-g -B 0 -H 1 -i -K 2 -U 1";
    if ( Style == 9 || Style == 10 ) Pdr2_PolicyOption(s, "PDR2_MIC_GROUP", Style-2);
    if ( Gip_OptionGet("PDR2_JOINT_TAIL_CUT") )
        Pdr2_PolicyOption(s, "PDR2_SAMPLE", Abc_MaxInt(2, Abc_MinInt(64, atoi(Gip_OptionGet("PDR2_JOINT_TAIL_CUT")))));
    if ( Style )
    {
        Pdr2_PolicyOption(s, "PDR2_WATCH_PACK", 1);
        Pdr2_PolicyOption(s, "PDR2_WATCH_AHEAD", 4);
    }
}

/**Function*************************************************************

  Synopsis    [Schedules property decomposition with optional lookahead and isomorphism checks.]

  Description []

***********************************************************************/
static void Pdr2_PolicySplit( Pdr2_Policy_t * p, int Seconds, int Depth, int Width, int Maximum, int fIso )
{
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd(p, "decompose", Seconds, NULL);
    s->Checked = PDR2_STAGE_UNCHECKED;
    Pdr2_PolicyOption(s, "PDR2_SPLIT", Seconds);
    Pdr2_PolicyOption(s, "PDR2_SPLIT_MAX", Maximum);
    Pdr2_PolicyOption(s, "PDR2_SPLIT_WIDTH", Width);
    Pdr2_PolicyOption(s, "PDR2_SPLIT_ORDER", 1);
    Pdr2_PolicyOption(s, "PDR2_SPLIT_ONLY", 1);
    if ( Depth )
    {
        Pdr2_PolicyOption(s, "PDR2_SHIFT", Seconds);
        Pdr2_PolicyOption(s, "PDR2_SHIFT_DEPTH", Depth);
        Pdr2_PolicyOption(s, "PDR2_SHIFT_INIT", 2000);
        Pdr2_PolicyOption(s, "PDR2_SHIFT_ONLY", 1);
    }
    if ( fIso ) Pdr2_PolicyOption(s, "PDR2_ISOREDUCE", 20);
}

/**Function*************************************************************

  Synopsis    [Schedules input-guided SAT search and CNF justification.]

  Description []

***********************************************************************/
static void Pdr2_PolicyInputs( Pdr2_Policy_t * p, int Seconds, int fShared )
{
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd(p, "input-search", Seconds, NULL);
    Pdr2_PolicyOption(s, "PDR2_INPUT_DECISIONS", 1);
    Pdr2_PolicyOption(s, "PDR2_CNFJUST", 1);
    Pdr2_PolicyOption(s, "PDR2_VERIFY_POLICY", 1);
    if ( fShared ) Pdr2_PolicyOption(s, "PDR2_SHARED", 4);
}

/**Function*************************************************************

  Synopsis    [Schedules a PDR abstraction stage.]

  Description []

***********************************************************************/
static void Pdr2_PolicyAbs( Pdr2_Policy_t * p, int Seconds, int fDynamic )
{
    Pdr2_PolicyAdd(p, fDynamic ? "dynamic-abstraction" : "abstraction", Seconds,
                     fDynamic ? "-t -D 0 -S 0" : "-t -g");
}

/**Function*************************************************************

  Synopsis    [Schedules PDR with zero-biased initial SAT phases.]

  Description []

***********************************************************************/
static void Pdr2_PolicyZero( Pdr2_Policy_t * p, int Seconds )
{
    Pdr2_PolicyOption(Pdr2_PolicyAdd(p, "zero-phases", Seconds, NULL), "PDR2_PHASESIM", 2);
}

/**Function*************************************************************

  Synopsis    [Adds an all-state safety query on the combinational property cone.]

***********************************************************************/
static void Pdr2_PolicyCombSafe( Pdr2_Policy_t * p, int Sweep, int Width, int fCadical, int DefaultConfs )
{
    int Confs = Gip_OptionGet("PDR2_JOINT_CSAFE_CONFS") ?
        Abc_MaxInt(1, atoi(Gip_OptionGet("PDR2_JOINT_CSAFE_CONFS"))) : DefaultConfs;
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd( p, "combinational-sweep", 90, NULL );
    s->pCommand = Width ? "comb-projection" : "comb-safe";
    if ( Width )
        Pdr2_PolicyOption( s, "PDR2_PROJECT", Width );
    if ( Sweep > 0 )
        Pdr2_PolicyOption( s, "PDR2_CSAFE_CEC", Abc_MinInt(10000, Sweep) );
    if ( Gip_OptionGet("PDR2_JOINT_KISSAT") && atoi(Gip_OptionGet("PDR2_JOINT_KISSAT")) )
        Pdr2_PolicyOption( s, "PDR2_CSAFE_KISSAT", 1 );
    else if ( fCadical )
        Pdr2_PolicyOption( s, "PDR2_CSAFE_CADICAL", 1 );
    if ( Gip_OptionGet("PDR2_JOINT_CTRACE") )
        Pdr2_PolicyOption( s, "PDR2_CSAFE_TRACE", atoi(Gip_OptionGet("PDR2_JOINT_CTRACE")) );
    Pdr2_PolicyOption( s, "PDR2_CSAFE", Confs );
    Pdr2_PolicyOption( s, "PDR2_CSAFE_TIME", 90 );
}

/**Function*************************************************************

  Synopsis    [Adds a binary encoding stage for large mutually exclusive groups.]

***********************************************************************/
static void Pdr2_PolicyMutex( Pdr2_Policy_t * p, int Seconds, int Minimum )
{
    Pdr2_PolicyStage_t * s = Pdr2_PolicyAdd(p, "mutex-recoding", Seconds, "-g -B 0");
    s->pCommand = "mutex";
    Pdr2_PolicyOption(s, "PDR2_MUTEX_MIN", Minimum);
}

/**Function*************************************************************

  Synopsis    [Uses cut-mapped SAT for expensive bad-state and certificate queries.]

***********************************************************************/
static void Pdr2_PolicyMappedBad( Pdr2_PolicyStage_t * s, int fReuse )
{
    Pdr2_PolicyOption(s, "PDR2_BMC", 0);
    Pdr2_PolicyOption(s, "PDR2_COI", 0);
    Pdr2_PolicyOption(s, "PDR2_VERIFY_BATCH", 3);
    Pdr2_PolicyOption(s, "PDR2_BAD_MAPPED_SECS", 40);
    Pdr2_PolicyOption(s, "PDR2_BAD_MAPPED_CONFS", 512);
    if ( fReuse ) Pdr2_PolicyOption(s, "PDR2_BAD_REUSE_SECS", 2);
}

/**Function*************************************************************

  Synopsis    [Tests a numeric policy switch.]

***********************************************************************/
static int Pdr2_PolicyEnabled( const char * pName )
{
    const char * pValue = Gip_OptionGet(pName);
    return pValue && atoi(pValue) != 0;
}

/**Function*************************************************************

  Synopsis    [Selects sparse circuits with similar input and register counts.]

  Description []

  SideEffects []

  SeeAlso     [Pdr2_ManBurstGia Pdr2_ManBurstBmc]

***********************************************************************/
static inline int Pdr2_PolicyBurstShape( int nPis, int nRegs, int nAnds )
{
    return nRegs >= 64 && .75*nRegs <= nPis && nPis <= 2*nRegs && nAnds <= 24*nRegs;
}

/**Function*************************************************************

  Synopsis    [Applies the size limits of the PDR simulation stage.]

***********************************************************************/
static int Pdr2_PolicyUseBurst( int nPis, int nRegs, int nAnds )
{
    return nRegs <= 16384 && nAnds <= 150000 && Pdr2_PolicyBurstShape(nPis, nRegs, nAnds);
}

/**Function*************************************************************

  Synopsis    [Selects sequential verification stages from structural measurements.]

  Description []

  SideEffects [Fills in the policy stages.]

  SeeAlso     [Pdr2_ManSolvePolicy]

***********************************************************************/
static void Pdr2_PolicyBuild( Pdr2_Policy_t * p, int * pFeatures, int fTuned, int fAmpdr )
{
    double nPis = 0, nRegs = 0, nConeRegs = 0, nTerms0 = 0, nTerms2 = 0;
    double nAnds = 0, nWidth0 = 0, nWidth2 = 0;
    int i, iProbe = -1, fProject = 0;
    Pdr2_PolicyStage_t * s;
    if ( pFeatures )
    {
        nPis = pFeatures[0];
        nRegs = pFeatures[1];
        nAnds = pFeatures[2];
        nConeRegs = pFeatures[3];
        nTerms0 = pFeatures[6];
        nWidth0 = pFeatures[7];
        nTerms2 = pFeatures[9];
        nWidth2 = pFeatures[10];
        fProject = fTuned && 1000 <= nRegs && nRegs <= 10000 && 0 < nConeRegs &&
                   32*nConeRegs <= nRegs && nPis <= 4*nRegs;
    }
    if ( Gip_OptionGet("PDR2_JOINT_MUTEX") && pFeatures && pFeatures[1] )
    {
        Pdr2_PolicyMutex(p, 180, Abc_MaxInt(2, atoi(Gip_OptionGet("PDR2_JOINT_MUTEX"))));
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_MUTEX_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_INPUT_LATCHES") && pFeatures && pFeatures[1] )
    {
        Pdr2_PolicyAdd(p, "private-input-latches", 180, NULL)->pCommand = "input-latches";
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_INPUT_LATCHES_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_CEC") )
    {
        int Width = Gip_OptionGet("PDR2_JOINT_PROJECT") ?
            Abc_MaxInt(1, Abc_MinInt(8, atoi(Gip_OptionGet("PDR2_JOINT_PROJECT")))) : 0;
        Pdr2_PolicyCombSafe( p, atoi(Gip_OptionGet("PDR2_JOINT_CEC")), Width,
            Gip_OptionGet("PDR2_JOINT_CADICAL") && atoi(Gip_OptionGet("PDR2_JOINT_CADICAL")), 500000 );
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_CEC_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_CUT") && pFeatures && pFeatures[1] )
    {
        s = Pdr2_PolicyAdd(p, "sampled-property", 180, NULL);
        s->pCommand = "sample";
        Pdr2_PolicyOption(s, "PDR2_SAMPLE", Abc_MaxInt(2, Abc_MinInt(64, atoi(Gip_OptionGet("PDR2_JOINT_CUT")))));
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_CUT_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_HORIZON") )
    {
        Pdr2_PolicyHorizon(p, 90, atoi(Gip_OptionGet("PDR2_JOINT_HORIZON")));
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_HORIZON_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_GATES") && pFeatures )
    {
        s = Pdr2_PolicyAdd(p, "gate-refinement", 180, NULL);
        s->pCommand = "gates";
        Pdr2_PolicyOption(s, "PDR2_GATE_LAYERS", Abc_MaxInt(1, Abc_MinInt(16, atoi(Gip_OptionGet("PDR2_JOINT_GATES")))));
        if ( Gip_OptionGet("PDR2_JOINT_GATE_FLOPS") ) Pdr2_PolicyOption(s, "PDR2_GATE_FLOPS", 1);
        if ( Gip_OptionGet("PDR2_JOINT_GATE_HORIZON") )
            Pdr2_PolicyTarget(s, 180, Abc_MaxInt(0, Abc_MinInt(256, atoi(Gip_OptionGet("PDR2_JOINT_GATE_HORIZON")))));
        if ( Gip_OptionGet("PDR2_JOINT_GATE_SHARE") )
        {
            Pdr2_PolicyOption(s, "PDR2_GATE_SHARE", 1);
            Pdr2_PolicyOption(s, "PDR2_PART_SHARE", Abc_MaxInt(1, Abc_MinInt(30, atoi(Gip_OptionGet("PDR2_JOINT_GATE_SHARE")))));
        }
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_GATES_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_TAIL") && pFeatures && pFeatures[1] )
    {
        int Style = Gip_OptionGet("PDR2_JOINT_TAIL_STYLE") ? atoi(Gip_OptionGet("PDR2_JOINT_TAIL_STYLE")) : 0;
        Pdr2_PolicyTail(p, 140, Abc_MaxInt(1, Abc_MinInt(32, atoi(Gip_OptionGet("PDR2_JOINT_TAIL")))),
                       Gip_OptionGet("PDR2_JOINT_TAIL_REFINE") != NULL, Style);
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_TAIL_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_WINDOW") )
    {
        s = Pdr2_PolicyAdd(p, "window-bmc", 90, NULL);
        s->pCommand = "window";
        Pdr2_PolicyOption(s, "PDR2_WINDOW", Abc_MaxInt(1, Abc_MinInt(256, atoi(Gip_OptionGet("PDR2_JOINT_WINDOW")))));
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_WINDOW_ONLY") ) goto adjust;
    }
    if ( Gip_OptionGet("PDR2_JOINT_INPUTS") && pFeatures )
    {
        int Width = atoi(Gip_OptionGet("PDR2_JOINT_INPUTS"));
        if ( Width >= 2 && pFeatures[0] >= Width )
        {
            s = Pdr2_PolicyAdd(p, "correlated-input-witness", 60, "-g -B 0 -q -P 3");
            s->pCommand = "input-probe";
            Pdr2_PolicyOption(s, "PDR2_INPUT_WIDTH", Abc_MinInt(Width, 256));
            Pdr2_PolicyOption(s, "PDR2_INPUT_BOUNDED", Gip_OptionGet("PDR2_JOINT_INPUT_BMC") != NULL);
            if ( Gip_OptionGet("PDR2_JOINT_INPUT_LANES") )
                Pdr2_PolicyOption(s, "PDR2_INPUT_LANES", Abc_MinInt(2, atoi(Gip_OptionGet("PDR2_JOINT_INPUT_LANES"))));
            if ( Gip_OptionGet("PDR2_JOINT_INPUT_DEPTH") )
            {
                Pdr2_PolicyOption(s, "PDR2_INPUT_BOUNDED", 0);
                Pdr2_PolicyOption(s, "PDR2_BMCFIRST", 60);
                Pdr2_PolicyOption(s, "PDR2_BMC_HORIZON", atoi(Gip_OptionGet("PDR2_JOINT_INPUT_DEPTH")));
                Pdr2_PolicyOption(s, "PDR2_BMC_ONLY", 1);
                s->pFlags = "-g -B 0";
            }
        }
        if ( Pdr2_PolicyEnabled("PDR2_JOINT_INPUT_ONLY") ) goto adjust;
    }
    if ( pFeatures == NULL ) goto ordinary;
    if ( fTuned )
    {
        // Try concrete control bursts before unrolling a dense data path.
        if ( fAmpdr && Pdr2_PolicyUseBurst(nPis, nRegs, nAnds) && 3 <= nTerms0 && nTerms0 <= 64 )
            Pdr2_PolicyAdd(p, "control-simulation", 1, NULL)->pCommand = "burst";
        // Interpolation is useful for a wide input interface and either a
        // small control cone or a property spanning most of the state.
        // Allow more time for a chain of cheap images on the small cone.
        // The conflict and query limits apply in both cases.
        if ( fAmpdr && nPis > 1.5*nRegs &&
             ((nAnds > 100*nRegs && nConeRegs < .1*nRegs) ||
              (nRegs >= 1000 && nConeRegs > .75*nRegs)) )
            Pdr2_PolicyAdd(p, "interpolation", nConeRegs > .75*nRegs ? 12 : 64, NULL)->pCommand = "imc";
        if ( 8 <= nRegs && nRegs <= 1024 && .75*nRegs <= nPis && nPis <= 1.25*nRegs &&
             nConeRegs >= .9*nRegs && pFeatures[5] >= .8*nAnds && nTerms0 >= 32 )
        {
            // Registered inputs can encode a sparse graph of legal states.
            // A wide queue instead favors blocking from cores with few
            // additional literal-deletion queries.
            if ( fAmpdr && nRegs == nPis+1 && nRegs <= 512 )
            {
                Pdr2_PolicyAdd(p, "state-enumeration", 32, NULL)->pCommand = "queue";
                s = Pdr2_PolicyAdd(p, "conflict-cores", 60, "-g -B 0");
                Pdr2_PolicyOption(s, "PDR2_COMPACT", 0);
                Pdr2_PolicyOption(s, "PDR2_DROP_HISTORY", 4);
                Pdr2_PolicyOption(s, "PDR2_MIC_CORE_ONLY", 1);
            }
            s = Pdr2_PolicyAdd(p, "ternary-generalization", fAmpdr ? 90 : 65, "-g -B 0 -U 2 -H 1 -i");
            s->Checked = PDR2_STAGE_TERNARY;
            if ( fAmpdr ) Pdr2_PolicyOption(s, "PDR2_MIC_GAP", 2);
            Pdr2_PolicyOption(s, "PDR2_COMPACT", 0);
            Pdr2_PolicyOption(s, "PDR2_DROP_HISTORY", 4);
        }
        if ( nRegs >= 64 && nAnds <= 30000 && nAnds <= 16*nRegs )
            iProbe = p->nStages;
        // When most gates feed the property, an all-state proof can avoid
        // rediscovering the same combinational contradiction in PDR frames.
        if ( !Gip_OptionGet("PDR2_JOINT_CEC") && nAnds >= 15000 &&
             pFeatures[5] >= .95*nAnds && nTerms0 <= 8 )
        {
            int Width = nRegs <= 32 && nConeRegs <= 8 ? 8 : 0;
            Pdr2_PolicyCombSafe(p, 0, Width, 1, Width ? 5000000 : 500000);
            // When the unrestricted check leaves a possible bad state, try
            // blocking it in PDR with a mapped solver for expensive queries.
            if ( nRegs > 0 )
                Pdr2_PolicyMappedBad(Pdr2_PolicyAdd(p, "mapped-bad-states", 300, NULL), 1);
        }
        if ( !Gip_OptionGet("PDR2_JOINT_MUTEX") && 96 <= nRegs && nRegs <= 1024 &&
             nPis >= 96 && nConeRegs >= .75*nRegs && nAnds >= 3*nRegs )
            Pdr2_PolicyMutex(p, 90, 96);
        // Dense property cones with several wide terms can admit many witnesses
        // at one depth even when proving each earlier bound is expensive.
        if ( nAnds < 150000 && ((.8*nRegs <= nPis && nPis <= 1.5*nRegs &&
               nConeRegs > .8*nRegs && 10 <= nTerms2 && nTerms2 <= 64 && nWidth2 >= 10) ||
               (32 <= nRegs && nRegs <= 192 && nPis > 8*nRegs && nTerms2 <= 2 && nWidth2 >= 8)) )
            Pdr2_PolicyHorizon(p, 12, 48);
        // Judge the reset reduction on the resulting model. The propagation
        // budgets for the two searches share a wall-clock backstop.
        if ( 64 < nRegs && nRegs <= 512 && nPis <= 128 && nAnds < 30000 &&
             nConeRegs > .72*nRegs && nTerms2 <= 2 )
        {
            if ( fAmpdr && nWidth2 <= 16 )
            {
                Pdr2_PolicyTail(p, 240, 1, 1, 8);
                Pdr2_PolicyOption(&p->Stages[p->nStages-1], "PDR2_TAIL_RETRY", 100);
            }
            else if ( nWidth2 <= 4 )
                Pdr2_PolicyTail(p, 45, 1, 0, 0);
            if ( nWidth2 <= 4 )
            {
                s = Pdr2_PolicyAdd(p, "limited-generalization", 100, NULL);
                Pdr2_PolicyOption(s, "PDR2_MICFAIL", 1);
            }
        }
        if ( nRegs >= 20000 && nPis > 1.7*nRegs && nConeRegs <= 128 )
        {
            s = Pdr2_PolicyAdd(p, "gate-refinement", 8, NULL);
            s->pCommand = "gates";
            Pdr2_PolicyOption(s, "PDR2_GATE_LAYERS", 1);
            Pdr2_PolicyOption(s, "PDR2_GATE_FLOPS", 1);
            if ( !fAmpdr ) Pdr2_PolicyInputs(p, 60, 0);
            Pdr2_PolicyTail(p, 75, 1, 0, 0);
            if ( fAmpdr ) Pdr2_PolicyInputs(p, 60, 0);
        }
        if ( 1000 <= nRegs && nRegs <= 3000 && .8*nRegs <= nPis &&
             nPis <= 1.5*nRegs && nConeRegs > nRegs/2 && nTerms2 <= 3 )
        {
            int Seconds = nConeRegs >= .85*nRegs ? 90 : 160;
            if ( Gip_OptionGet("PDR2_JOINT_TAIL_TIME") )
                Seconds = Abc_MaxInt(1, Abc_MinInt(900, atoi(Gip_OptionGet("PDR2_JOINT_TAIL_TIME"))));
            Pdr2_PolicyTail(p, Seconds, 1, 1, 8);
        }
    }
    if ( 0 < nRegs && nRegs <= 64 && nAnds < 30000 )
    {
        s = Pdr2_PolicyAdd(p, "bdd-square", 2, NULL);
        s->Checked = PDR2_STAGE_UNCHECKED;
        Pdr2_PolicyOption(s, "PDR2_BDDSQUARE", 2); Pdr2_PolicyOption(s, "PDR2_BDD_ONLY", 1);
        if ( nConeRegs >= .8*nRegs && nTerms0 >= 64 ) Pdr2_PolicySplit(p, 80, 0, 2, 1024, 1);
    }
    if ( nRegs >= 20000 )
    {
        if ( !fTuned || !(nPis > 1.7*nRegs && nConeRegs <= 128) )
        {
            Pdr2_PolicyBmc(p, 15);
            if ( fAmpdr && nConeRegs <= 8 && nWidth2 <= 2 ) goto ordinary;
            if ( nWidth2 <= 2 || nConeRegs > 8 ) Pdr2_PolicyInputs(p, 45, 0);
        }
        if ( nConeRegs <= 8 ) Pdr2_PolicyAbs(p, 900, 0);
        goto ordinary;
    }
    if ( nRegs >= 64 && nAnds > 100*nRegs && nTerms0 >= 100 ) Pdr2_PolicyBmc(p, 40);
    else if ( nRegs >= 10000 || (nRegs >= 1000 && nAnds > 100*nRegs) ) Pdr2_PolicyBmc(p, 12);
    if ( nRegs && nAnds > 500*nRegs && nTerms2 <= 8 )
    {
        if ( nPis < 8*nRegs ) Pdr2_PolicySplit(p, 25, 2, 1, 4, 0);
        s = Pdr2_PolicyAdd(p, "treb-generalization", 850, "-g -B 0 -H 1");
        Pdr2_PolicyOption(s, "PDR2_MICFAIL", 1);
    }
    if ( nRegs >= 256 && .8*nRegs <= nPis && nPis <= 1.5*nRegs && 10 <= nTerms2 && nTerms2 <= 64 && nWidth2 >= 10 )
    {
        if ( nRegs < 1024 && nConeRegs >= nRegs/2 && nWidth2 <= 16 ) Pdr2_PolicySplit(p, 90, 0, 2, 1024, 1);
        else if ( !(nRegs < 2000 && nConeRegs < 64 && 16 < nWidth2 && nWidth2 <= 20) )
            Pdr2_PolicySplit(p, 120, nWidth2 <= 32 ? 1 : 2, nRegs <= 4096 && nConeRegs >= nRegs/2 && nWidth2 <= 16 && nTerms2 >= 40 ? 2 : 1, 1024, 0);
    }
    if ( 256 < nRegs && nRegs <= 1024 && nPis > 256 && nTerms2 >= 64 && nConeRegs < nRegs/2 )
    {
        s = Pdr2_PolicyAdd(p, "induction-prefix", 3, NULL);
        s->Checked = PDR2_STAGE_UNCHECKED;
        Pdr2_PolicyOption(s, "PDR2_KIND_PREFIX", 3); Pdr2_PolicyOption(s, "PDR2_KIND_DEPTH", 64);
        Pdr2_PolicyOption(s, "PDR2_KIND_ONLY", 1);
    }
    if ( 32 < nRegs && nRegs <= 1024 && nAnds <= 200000 && !(nPis <= 64 && nTerms2 <= 2 && nWidth2 <= 4) &&
         ((nConeRegs <= 8 && nWidth0 <= 2) || (nWidth0 == 1 && nTerms0 >= .8*nRegs) || (nRegs <= 64 && nPis >= 32)) )
    {
        s = Pdr2_PolicyAdd(p, "reverse", 45, NULL);
        s->Checked = PDR2_STAGE_UNCHECKED;
        Pdr2_PolicyOption(s, "PDR2_REVERSE", 45); Pdr2_PolicyOption(s, "PDR2_REVERSE_INIT", 1);
        Pdr2_PolicyOption(s, "PDR2_REVERSE_SEED", 2); Pdr2_PolicyOption(s, "PDR2_REVERSE_ONLY", 1);
        if ( (nConeRegs <= 4 && nTerms2 > 16) || nRegs <= 64 )
        {
            Pdr2_PolicyOption(s, "PDR2_REVERSE_WITNESS", 1); Pdr2_PolicyOption(s, "PDR2_STRIDE_REVERSE", 1);
            Pdr2_PolicyOption(s, "PDR2_STRIDE", 2); Pdr2_PolicyOption(s, "PDR2_STRIDE_TIME", 45);
            Pdr2_PolicyOption(s, "PDR2_STRIDE_ONLY", 1);
        }
    }
    if ( 64 < nRegs && nRegs <= 512 && nPis <= 128 && nTerms2 <= 2 && nWidth2 <= 4 && nAnds < 30000 )
    {
        s = Pdr2_PolicyAdd(p, "partitioned-reachability", 180, NULL);
        s->Checked = PDR2_STAGE_UNCHECKED;
        Pdr2_PolicyOption(s, "PDR2_PARTBDD", 180); Pdr2_PolicyOption(s, "PDR2_PARTBDD_ONLY", 1);
        Pdr2_PolicyOption(s, "PDR2_PARTBDD_MEM", 512); Pdr2_PolicyOption(s, "PDR2_PARTBDD_REGS", 512);
        Pdr2_PolicyOption(s, "PDR2_PARTBDD_PIS", 1024);
        if ( nPis <= 8 && nRegs <= 128 )
        {
            Pdr2_PolicyOption(s, "PDR2_STRIDE", 4); Pdr2_PolicyOption(s, "PDR2_STRIDE_TIME", 180);
            Pdr2_PolicyOption(s, "PDR2_STRIDE_ONLY", 1); Pdr2_PolicyOption(s, "PDR2_PARTBDD_PART", 1);
        }
    }
    if ( nPis <= 64 && nRegs >= 64 && nConeRegs <= 4 && nTerms2 <= 64 ) Pdr2_PolicySplit(p, 60, 2, 1, 1024, 0);
    if ( 1000 <= nRegs && nRegs <= 2000 && nPis <= nRegs/4 && nTerms2 >= 16 && nWidth2 >= 64 )
        Pdr2_PolicyAdd(p, "random-witness", 20, NULL)->pCommand = "sim3";
    if ( nRegs >= 64 && nTerms0 >= 1024 )
    {
        if ( nWidth0 <= 8 || nAnds < 50*nRegs ) Pdr2_PolicyAdd(p, "treb", 700, "-g -B 0 -S 0 -H 1 -i -K 2 -U 1");
        Pdr2_PolicyAbs(p, 900, 1);
    }
    else if ( 64 < nRegs && nRegs <= 256 && nPis > 8*nRegs && nTerms0 == 1 && nTerms2 == 1 )
        Pdr2_PolicyAdd(p, "treb-ternary", 700, "-g -B 0 -S 0 -H 1 -i -K 2 -U 2");
    else if ( nWidth0 == 1 && nConeRegs >= .8*nRegs && nTerms0 >= .8*nRegs && nRegs > 64 )
    {
        if ( nRegs <= 192 && nWidth2 <= 2 ) Pdr2_PolicyAdd(p, "treb-cube", 700, "-g -B 0 -S 0 -H 1 -i -K 2 -U 1");
        else Pdr2_PolicyAbs(p, 900, nRegs <= 128);
    }
    else if ( nRegs >= 2000 && nPis < nRegs && nTerms2 <= 8 && nConeRegs <= 32 )
    {
        Pdr2_PolicyAbs(p, 200, 0); Pdr2_PolicyAbs(p, 900, 1);
    }
    if ( 1000 <= nRegs && nRegs <= 2000 && nAnds > 100*nRegs && nPis >= 4*nRegs )
    {
        s = Pdr2_PolicyAdd(p, "rewrite", 850, NULL);
        s->Checked = PDR2_STAGE_UNCHECKED;
        Pdr2_PolicyOption(s, "PDR2_REWRITE", 5);
    }
    if ( 1000 <= nRegs && nRegs <= 2000 && nPis > 4*nRegs && nAnds < 100*nRegs && nTerms2 <= 8 ) Pdr2_PolicyZero(p, 900);
    if ( 64 <= nRegs && nRegs < 256 && nPis > 4*nRegs && nTerms2 >= 64 ) Pdr2_PolicyZero(p, 900);
    if ( 128 <= nRegs && nRegs <= 1024 && 1.5*nRegs <= nPis && nPis <= 4*nRegs )
    {
        if ( nAnds > 100*nRegs && nTerms2 <= 8 ) Pdr2_PolicyZero(p, 900);
        else if ( nAnds < 50*nRegs )
        {
            if ( nTerms2 >= 128 ) Pdr2_PolicyAbs(p, 900, 1);
            else if ( nTerms2 <= 4 ) Pdr2_PolicyOption(Pdr2_PolicyAdd(p, "elimination", 900, NULL), "PDR2_BVE", 3);
            else if ( nWidth0 == 2 && nWidth2 >= 64 ) Pdr2_PolicyAbs(p, 900, 0);
        }
    }
    if ( 128 <= nRegs && nRegs <= 256 && .8*nRegs <= nPis && nPis <= 1.5*nRegs && nConeRegs <= 8 && 3 <= nWidth0 && nTerms2 <= 8 )
    {
        Pdr2_PolicyStride(p, 8, fProject);
    }
    if ( 1024 <= nRegs && nRegs <= 2000 && 1.5*nRegs <= nPis && nPis <= 4*nRegs && nTerms2 <= 8 && nConeRegs <= 32 ) Pdr2_PolicyAbs(p, 900, 0);
    if ( nPis <= 64 && nRegs >= 64 )
    {
        if ( nRegs <= 256 && nTerms0 == 2 && nTerms2 <= 2 && nWidth2 >= 16 ) Pdr2_PolicyAbs(p, 900, 1);
        Pdr2_PolicyAdd(p, "correspondence", 600, "-g -B 0 -q -P 30")->Checked = PDR2_STAGE_UNCHECKED;
    }
    if ( 5000 <= nRegs && nRegs < 10000 )
    {
        if ( nConeRegs >= nRegs/2 ) Pdr2_PolicyInputs(p, 60, 1);
        else if ( nPis >= 4*nRegs && nConeRegs <= 128 )
        {
            if ( fAmpdr || nPis > 8*nRegs )
                Pdr2_PolicyStride(p, 2, fProject);
            if ( nWidth2 > 16 ) Pdr2_PolicyAbs(p, 900, 0);
            else if ( nConeRegs >= 80 ) { Pdr2_PolicyInputs(p, 60, 0); Pdr2_PolicyZero(p, 300); }
            else { Pdr2_PolicyAbs(p, 30, 0); Pdr2_PolicyInputs(p, 20, 0); Pdr2_PolicyZero(p, 40); }
        }
        else if ( nPis < nRegs && nAnds >= 65000 )
        {
            // Grouping two transitions also shortens proofs in designs with
            // compact interfaces. Leave the remaining budget for ordinary PDR.
            Pdr2_PolicyStride(p, 2, fProject);
            goto ordinary;
        }
        else if ( nPis <= 1.5*nRegs && nTerms2 <= 2 && nAnds > 15*nRegs && nConeRegs < nRegs/5 ) Pdr2_PolicyAbs(p, 900, 1);
        else if ( nPis >= 1.5*nRegs || nAnds < 65000 ) Pdr2_PolicyInputs(p, 45, 0);
    }
ordinary:
    Pdr2_PolicyAdd(p, "ordinary", 900, NULL);
adjust:
    if ( !p->nStages ) goto ordinary;
    if ( iProbe >= 0 && iProbe < p->nStages && p->nStages < 32 )
    {
        const char * pNext = p->Stages[iProbe].pName;
        const char * pLimit = Gip_OptionGet("PDR2_DIRECT_PROBE");
        int fFewInputs = 4*nPis <= nRegs;
        int Seconds = fFewInputs ? 8 : 0;
        if ( !strcmp(pNext, "reverse") ) Seconds = fFewInputs ? (fAmpdr ? 8 : 40) : 2;
        if ( !strcmp(pNext, "ordinary") ) Seconds = fFewInputs ? 16 : fProject ? 8 : 0;
        if ( pLimit ) Seconds = Abc_MaxInt(0, Abc_MinInt(60, atoi(pLimit)));
        if ( Seconds )
        {
            Pdr2_PolicyStage_t Probe;
            s = Pdr2_PolicyAdd(p, "direct-probe", Seconds, "");
            Pdr2_PolicyOption(s, "PDR2_BMC", 2);
            Probe = *s;
            memmove(p->Stages + iProbe + 1, p->Stages + iProbe, (p->nStages - iProbe - 1) * sizeof(Probe));
            p->Stages[iProbe] = Probe;
        }
    }
    if ( fAmpdr && p->nStages >= 2 && !strcmp(p->Stages[0].pName, "interpolation") )
    {
        Pdr2_PolicyStage_t Probe;
        if ( !strcmp(p->Stages[1].pName, "input-search") && p->nStages < 32 )
        {
            // Try the end of the six-frame prefix directly. This can find
            // a witness without proving all shorter prefixes in order.
            Pdr2_PolicyHorizon(p, 12, 5);
            Probe = p->Stages[p->nStages-1];
            Pdr2_PolicyOption(&Probe, "PDR2_BMC_CONFS", 8192);
            memmove(p->Stages + 1, p->Stages, (p->nStages - 1) * sizeof(Probe));
            p->Stages[0] = Probe;
        }
        // Put the existing bounded search first on dense transitions
        // where interpolation does not run its own short BMC prefix.
        else if ( !strcmp(p->Stages[1].pName, "bounded-witness") && (word)nAnds >= 12 * (word)nPis )
        {
            Probe = p->Stages[1];
            p->Stages[1] = p->Stages[0];
            p->Stages[0] = Probe;
        }
    }
    if ( fTuned && pFeatures )
        for ( i = 0; i < p->nStages; ++i )
        {
            s = &p->Stages[i];
            if ( !strcmp(s->pName, "elimination") )
                s->Checked = PDR2_STAGE_SEARCH;
            Pdr2_PolicyOption(s, "PDR2_WATCH_PACK", 1);
            Pdr2_PolicyOption(s, "PDR2_WATCH_AHEAD", 4);
            // Seeding both an initial search and its fallback can repeat the
            // same expensive proof obligations. Start retries without these clauses.
            if ( fProject && !s->pCommand && strcmp(s->pName, "direct-probe") &&
                 strcmp(s->pName, "stride-retry") && strcmp(s->pName, "dynamic-abstraction") )
                Pdr2_PolicyOption( s, "PDR2_PROJECT", 8 );
            if ( !strcmp(s->pName, "input-search") && s->nSeconds < 900 )
                s->nSeconds += Abc_MinInt(24, Abc_MaxInt(6, s->nSeconds / 3));
            if ( !strcmp(s->pName, "elimination") ) Pdr2_PolicyMappedBad(s, 1);
            if ( !strcmp(s->pName, "ordinary") ) Pdr2_PolicyOption(s, "PDR2_DROP_HISTORY", 4);
            if ( !strcmp(s->pName, "ordinary") && 1000 <= nRegs && nRegs <= 3000 &&
                 .8*nRegs <= nPis && nPis <= 1.5*nRegs && nConeRegs > nRegs/2 && nTerms2 <= 3 )
                Pdr2_PolicyOption(s, "PDR2_DROP_HISTORY", 3);
            if ( (!strcmp(s->pName, "input-search") &&
                  (nRegs < 16000 && nTerms0 <= 4 && nConeRegs >= nRegs/8)) ||
                 !strcmp(s->pName, "reverse") )
                Pdr2_PolicyOption(s, "PDR2_MIC_GROUP", 4);
            if ( nTerms0 >= 1024 && (!strcmp(s->pName, "treb") || !strcmp(s->pName, "dynamic-abstraction")) )
                Pdr2_PolicyOption(s, "PDR2_MIC_GROUP", 2);
        }
    if ( Gip_OptionGet("PDR2_JOINT_PART_HOLD") )
    {
        int i, Width = Abc_MaxInt(2, Abc_MinInt(16, atoi(Gip_OptionGet("PDR2_JOINT_PART_HOLD"))));
        int Pattern = Gip_OptionGet("PDR2_JOINT_PATTERN") ? atoi(Gip_OptionGet("PDR2_JOINT_PATTERN")) : 1;
        for ( i = 0; i < p->nStages; i++ )
            if ( !strcmp(p->Stages[i].pName, "decompose") )
            {
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRIDE", Width);
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRIDE_PATTERN", Abc_MaxInt(1, Abc_MinInt(5, Pattern)));
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRIDE_PART", 1);
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRIDE_TIME", 6);
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRIDE_BOUNDED", 1);
            }
    }
    if ( Gip_OptionGet("PDR2_JOINT_PART_WINDOW") )
    {
        int i, Width = atoi(Gip_OptionGet("PDR2_JOINT_PART_WINDOW"));
        for ( i = 0; i < p->nStages; ++i )
            if ( !strcmp(p->Stages[i].pName, "decompose") )
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_PART_WINDOW", Width);
    }
    if ( Gip_OptionGet("PDR2_JOINT_WATCH") )
    {
        int i, Mode = atoi(Gip_OptionGet("PDR2_JOINT_WATCH"));
        for ( i = 0; i < p->nStages; ++i )
        {
            if ( Mode & 1 ) Pdr2_PolicyOption(&p->Stages[i], "PDR2_WATCH_PACK", 1);
            if ( Mode > 1 ) Pdr2_PolicyOption(&p->Stages[i], "PDR2_WATCH_AHEAD", Mode >> 1);
        }
    }
    if ( Gip_OptionGet("PDR2_JOINT_BINARY") )
        for ( i = 0; i < p->nStages; ++i ) Pdr2_PolicyOption(&p->Stages[i], "PDR2_WATCH_BINARY", 1);
    if ( Gip_OptionGet("PDR2_JOINT_WATCH_STATE") )
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption( &p->Stages[i], "PDR2_WATCH_STATE", atoi(Gip_OptionGet("PDR2_JOINT_WATCH_STATE")) );
    if ( Gip_OptionGet("PDR2_JOINT_JOIN") )
    {
        int i, Mode = atoi(Gip_OptionGet("PDR2_JOINT_JOIN"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_JOIN_PUSH", Mode);
    }
    if ( Gip_OptionGet("PDR2_JOINT_HISTORY") )
    {
        int i, Mode = atoi(Gip_OptionGet("PDR2_JOINT_HISTORY"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_DROP_HISTORY", Mode);
    }
    if ( Gip_OptionGet("PDR2_JOINT_DRIVER") )
    {
        int i;
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_LI_DRIVER", 1);
    }
    if ( Gip_OptionGet("PDR2_JOINT_LATE") )
    {
        int i, Width = atoi(Gip_OptionGet("PDR2_JOINT_LATE"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_STRENGTHEN_LATE", Width);
    }
    if ( Gip_OptionGet("PDR2_JOINT_GUARD") )
    {
        int i, Mode = atoi(Gip_OptionGet("PDR2_JOINT_GUARD"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_TRACE_GUARD", Mode);
    }
    if ( Gip_OptionGet("PDR2_JOINT_MIC_CONFS") )
    {
        int i, Limit = atoi(Gip_OptionGet("PDR2_JOINT_MIC_CONFS"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption( &p->Stages[i], "PDR2_MIC_CONFS", Limit );
    }
    if ( Gip_OptionGet("PDR2_JOINT_GROUP") )
    {
        int i, Mode = atoi(Gip_OptionGet("PDR2_JOINT_GROUP"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_MIC_GROUP", Mode);
    }
    if ( Gip_OptionGet("PDR2_JOINT_RESOLVE") )
    {
        int Count = atoi(Gip_OptionGet("PDR2_JOINT_RESOLVE"));
        for ( i = 0; i < p->nStages; ++i )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_RESOLVE", Count);
    }
    if ( Gip_OptionGet("PDR2_JOINT_DOWN") )
    {
        int Mode = atoi(Gip_OptionGet("PDR2_JOINT_DOWN"));
        for ( i = 0; i < p->nStages; i++ )
            if ( !strcmp(p->Stages[i].pName, "abstraction") || !strcmp(p->Stages[i].pName, "dynamic-abstraction") )
                Pdr2_PolicyOption(&p->Stages[i], "PDR2_DOWN_TRIES", Mode);
    }
    if ( Gip_OptionGet("PDR2_JOINT_PROJECT") )
        for ( i = 0; i < p->nStages; i++ )
            Pdr2_PolicyOption(&p->Stages[i], "PDR2_PROJECT", Abc_MaxInt(1, Abc_MinInt(8, atoi(Gip_OptionGet("PDR2_JOINT_PROJECT")))));
    if ( Gip_OptionGet("PDR2_JOINT_RESET_COI") )
        for ( i = 0; i < p->nStages; i++ )
            Pdr2_PolicyOption(&p->Stages[i], atoi(Gip_OptionGet("PDR2_JOINT_RESET_COI")) ? "PDR2_RESET_COI" : "PDR2_COI", 1);
}

/**Function*************************************************************

  Synopsis    [Cofactors latches that record the preceding bad output.]

  Description [On a shortest counterexample every earlier bad output was
  zero. A register whose input is the bad output or its complement thus has
  a known value before and including the failing step, provided its initial
  value agrees. Keep the original interface for concrete witness replay.]

***********************************************************************/
static Aig_Man_t * Pdr2_PolicyFirstFail( Aig_Man_t * pAig, Vec_Int_t * vInit, int * pCount )
{
    int i, Value, nRegs = Aig_ManRegNum(pAig);
    Aig_Obj_t * pObj, * pCi, * pBad, * pNext;
    Aig_Man_t * pNew = NULL;
    char * pKnown;
    *pCount = 0;
    if ( !nRegs || Saig_ManPoNum(pAig) != 1 || Saig_ManConstrNum(pAig) ||
         Aig_ManBufNum(pAig) || Aig_ManExorNum(pAig) || (vInit && Vec_IntSize(vInit) != nRegs) ) return NULL;
    pKnown = ABC_ALLOC(char, nRegs);
    memset(pKnown, 2, nRegs);
    pBad = Aig_ObjChild0(Aig_ManCo(pAig, 0));
    Saig_ManForEachLi( pAig, pObj, i )
    {
        pNext = Aig_ObjChild0(pObj);
        if ( Aig_Regular(pBad) != Aig_Regular(pNext) ) continue;
        Value = Aig_IsComplement(pBad) ^ Aig_IsComplement(pNext);
        if ( Value != (vInit ? Vec_IntEntry(vInit, i) : 0) ) continue;
        pKnown[i] = Value;
        ++*pCount;
    }
    if ( !*pCount ) goto done;
    pNew = Aig_ManStart(Aig_ManNodeNum(pAig));
    pNew->pName = Abc_UtilStrsav(pAig->pName);
    Aig_ManConst1(pAig)->pData = Aig_ManConst1(pNew);
    Saig_ManForEachPi( pAig, pObj, i ) pObj->pData = Aig_ObjCreateCi(pNew);
    Saig_ManForEachLo( pAig, pObj, i )
    {
        pCi = Aig_ObjCreateCi(pNew);
        pObj->pData = pKnown[i] == 2 ? pCi : Aig_NotCond(Aig_ManConst1(pNew), !pKnown[i]);
    }
    Aig_ManForEachNode( pAig, pObj, i )
        pObj->pData = Aig_And(pNew, Aig_ObjChild0Copy(pObj), Aig_ObjChild1Copy(pObj));
    Aig_ObjCreateCo(pNew, Aig_ObjChild0Copy(Aig_ManCo(pAig, 0)));
    Saig_ManForEachLi( pAig, pObj, i )
        Aig_ObjCreateCo(pNew, pKnown[i] == 2 ? Aig_ObjChild0Copy(pObj) : Aig_NotCond(Aig_ManConst1(pNew), !pKnown[i]));
    Aig_ManSetRegNum(pNew, nRegs);
    Aig_ManSetCioIds(pNew);
    Aig_ManCleanup(pNew);
done:
    ABC_FREE(pKnown);
    return pNew;
}

/**Function*************************************************************

  Synopsis    [Keeps native stages that can run with complete invariant checking.]

***********************************************************************/
static void Pdr2_PolicyKeepChecked( Pdr2_Policy_t * p )
{
    int i, n = 0;
    for ( i = 0; i < p->nStages; ++i )
    {
        Pdr2_PolicyStage_t * s = &p->Stages[i];
        if ( s->Checked == PDR2_STAGE_UNCHECKED ) continue;
        if ( s->pCommand && s->Checked == PDR2_STAGE_DIRECT && strcmp(s->pCommand, "imc") ) continue;
        if ( n != i ) p->Stages[n] = *s;
        n++;
    }
    p->nStages = n;
}

/**Function*************************************************************

  Synopsis    [Writes the measured features and selected stages as JSON.]

  Description []

  SideEffects []

  SeeAlso     [Pdr2_ManSolvePolicy]

***********************************************************************/
void Pdr2_ManPrintPolicy( Aig_Man_t * pAig, Vec_Int_t * vInit, Pdr2_Par_t * pPars )
{
    Pdr2_Policy_t * p = ABC_CALLOC(Pdr2_Policy_t, 1);
    int Schedule = pPars->iSchedule;
    int fFullChecked = Schedule == PDR2_SCHED_AMPDR && pPars->fVerify && pPars->fVerifyComplete;
    int Count, Mode = Gip_OptionGet("PDR2_JOINT_MONITOR") ? atoi(Gip_OptionGet("PDR2_JOINT_MONITOR")) : 0;
    Aig_Man_t * pFirst = Mode == 1 ? Pdr2_PolicyFirstFail(pAig, vInit, &Count) : NULL;
    int F[12], fValid = Pdr2_PolicyFeatures(pFirst ? pFirst : pAig, F), i, k;
    int fAmpdr = Schedule == PDR2_SCHED_AMPDR || Schedule == PDR2_SCHED_AMPDR_CHECKED;
    Pdr2_PolicyBuild(p, fValid ? F : NULL, fAmpdr || Schedule == PDR2_SCHED_TUNED, fAmpdr);
    if ( fValid && fAmpdr ) Pdr2_PolicyPrecheck(p, pFirst ? pFirst : pAig, F);
    if ( fValid && !fFullChecked ) Pdr2_PolicyMuxFirst(p, pFirst ? pFirst : pAig, NULL, 0);
    if ( fFullChecked ) Pdr2_PolicyKeepChecked(p);
    Abc_Print(1, "PDR2_PLAN {\"features\":");
    Pdr2_PolicyPrintFeatures(fValid ? F : NULL);
    Abc_Print(1, ",\"stages\":[");
    for ( i = 0; i < p->nStages; i++ )
    {
        Pdr2_PolicyStage_t * s = &p->Stages[i];
        Abc_Print(1, "%s{\"name\":\"%s\",\"seconds\":%d,\"flags\":\"%s\",\"env\":{",
                  i ? "," : "", s->pName, s->nSeconds, s->pFlags);
        for ( k = 0; k < s->nOptions; k++ )
            Abc_Print(1, "%s\"%s\":\"%s\"", k ? "," : "", s->pKeys[k], s->Values[k]);
        Abc_Print(1, "}");
        if ( s->pCommand ) Abc_Print(1, ",\"command\":\"%s\"", s->pCommand);
        if ( fAmpdr && !pPars->fVerifyComplete && s->pCommand && !strcmp(s->pCommand, "tail") )
            Abc_Print(1, ",\"reset_guards\":true");
        Abc_Print(1, "}");
    }
    Abc_Print(1, "]}\n");
    if ( pFirst ) Aig_ManStop(pFirst);
    ABC_FREE(p);
}

/**Function*************************************************************

  Synopsis    [Applies a stage's built-in option string to its private parameters.]

  Description []

***********************************************************************/
// These are the fixed internal plan flags, not an additional user command
// parser. Keep the mapping identical to Abc_CommandPdr2().
static int Pdr2_PolicySetFlags( Pdr2_Par_t * p, const char * s )
{
    char Option, * pEnd;
    int Value;
    while ( *s )
    {
        while ( *s == ' ' ) s++;
        if ( !*s ) break;
        if ( s[0] != '-' || !s[1] ) return 0;
        Option = s[1]; s += 2;
        switch ( Option )
        {
        case 'g': p->fDynamic ^= 1; continue;
        case 't': p->fUseAbs ^= 1; continue;
        case 'i': p->fBlockInduct ^= 1; continue;
        case 'q': p->fPreproc ^= 1; continue;
        }
        Value = (int)strtol(s, &pEnd, 10);
        if ( pEnd == s || Value < 0 ) return 0;
        s = pEnd;
        switch ( Option )
        {
        case 'B': p->nAbsRuns = Value; break;
        case 'D': p->nDynTime = Value; break;
        case 'S': p->nRandomSeed = Value; break;
        case 'H': p->nMicMode = Value; break;
        case 'K': p->nQueueOrder = Value; break;
        case 'U': p->nLiftSim = Value; break;
        case 'P': p->nPreprocTime = Value; break;
        default: return 0;
        }
    }
    // Abc_CommandPdr2 performs this after parsing all flags: explicit
    // abstraction enables relative induction, and -i toggles it back off.
    if ( p->fUseAbs ) p->fBlockInduct ^= 1;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Prints effective PDR parameters for comparison with the command parser.]

  Description []

***********************************************************************/
void Pdr2_ManPrintPolicyParams( Pdr2_Par_t * p )
{
    int First = 1;
    Abc_Print(1, "PDR2_PARAMS {");
#define PDR2_PRINT_PARAM(Field) do { Abc_Print(1, "%s\"" #Field "\":%d", First ? "" : ",", p->Field); First = 0; } while (0)
    PDR2_PRINT_PARAM(nRandomSeed); PDR2_PRINT_PARAM(fCtg); PDR2_PRINT_PARAM(fDynamic);
    PDR2_PRINT_PARAM(nDynLimitMax); PDR2_PRINT_PARAM(nDynAct); PDR2_PRINT_PARAM(nDynTime);
    PDR2_PRINT_PARAM(nCtgTime); PDR2_PRINT_PARAM(fDynFirst); PDR2_PRINT_PARAM(fShareInf);
    PDR2_PRINT_PARAM(nDynExplode); PDR2_PRINT_PARAM(nLevelRestart); PDR2_PRINT_PARAM(fTimeGen);
    PDR2_PRINT_PARAM(fSemContain); PDR2_PRINT_PARAM(fKeepObl); PDR2_PRINT_PARAM(nQueueOrder);
    PDR2_PRINT_PARAM(nCtgMax); PDR2_PRINT_PARAM(nCtgLimit); PDR2_PRINT_PARAM(fCtgMic);
    PDR2_PRINT_PARAM(fCtgLocal); PDR2_PRINT_PARAM(fDropPo); PDR2_PRINT_PARAM(nDropAct);
    PDR2_PRINT_PARAM(nDynDropAct); PDR2_PRINT_PARAM(fParentLemma); PDR2_PRINT_PARAM(fLift);
    PDR2_PRINT_PARAM(fPropHyp); PDR2_PRINT_PARAM(fBlockInduct); PDR2_PRINT_PARAM(nPrefix);
    PDR2_PRINT_PARAM(fCtiCache); PDR2_PRINT_PARAM(nCtpMax); PDR2_PRINT_PARAM(fUseAbs);
    PDR2_PRINT_PARAM(nAbsStart); PDR2_PRINT_PARAM(fAbsCleanup); PDR2_PRINT_PARAM(fAbsRefineAll);
    PDR2_PRINT_PARAM(fAbsReset); PDR2_PRINT_PARAM(fAbsRefineXsim); PDR2_PRINT_PARAM(nAbsRefineMode);
    PDR2_PRINT_PARAM(nAbsRuns); PDR2_PRINT_PARAM(fDynRun); PDR2_PRINT_PARAM(fSimRun);
    PDR2_PRINT_PARAM(nBmcTime); PDR2_PRINT_PARAM(nAbsTime); PDR2_PRINT_PARAM(fTopCtg);
    PDR2_PRINT_PARAM(fInfPromote); PDR2_PRINT_PARAM(nMicMode); PDR2_PRINT_PARAM(nMicFailLimit);
    PDR2_PRINT_PARAM(nDownCacheMode); PDR2_PRINT_PARAM(nCtgSmall); PDR2_PRINT_PARAM(nCtgMinRate);
    PDR2_PRINT_PARAM(nLiftIters); PDR2_PRINT_PARAM(fSparseLift); PDR2_PRINT_PARAM(fWarmStart);
    PDR2_PRINT_PARAM(nLiftSim); PDR2_PRINT_PARAM(nLiftSimOrder); PDR2_PRINT_PARAM(fPreproc);
    PDR2_PRINT_PARAM(nPreprocTime); PDR2_PRINT_PARAM(fVerify); PDR2_PRINT_PARAM(fVerifyComplete);
    PDR2_PRINT_PARAM(fDumpInv); PDR2_PRINT_PARAM(fVerbose); PDR2_PRINT_PARAM(fVeryVerbose);
    PDR2_PRINT_PARAM(fSilent);
#undef PDR2_PRINT_PARAM
    Abc_Print(1, "}\n");
}

/**Function*************************************************************

  Synopsis    [Adapts the caller's stop callback to rarity simulation.]

  Description []

***********************************************************************/
static int Pdr2_PolicySimStop( void * pData, int Kind, unsigned Frame )
{
    Pdr2_Par_t * pPars = (Pdr2_Par_t *)pData;
    (void)Kind;
    (void)Frame;
    return pPars->pFuncStop( pPars->RunId );
}

/**Function*************************************************************

  Synopsis    [Forwards cancellation from the bounded input search.]

  Description []

***********************************************************************/
static int Pdr2_PolicyBoundedStop( void * pData )
{
    Pdr2_Par_t * pPars = (Pdr2_Par_t *)pData;
    return pPars->pFuncStop(pPars->RunId);
}

/**Function*************************************************************

  Synopsis    [Searches for a concrete counterexample with manager-local rarity simulation.]

  Description []

***********************************************************************/
static int Pdr2_PolicySimulate( Aig_Man_t * pAig, Vec_Int_t * vInit, Pdr2_Par_t * pPars )
{
    Ssw_RarPars_t Pars;
    Gia_Man_t * pGia;
    int i;
    // Rarity simulation starts at the all-zero state.
    if ( !Aig_ManRegNum(pAig) || Saig_ManConstrNum(pAig) || Saig_ManPoNum(pAig) != 1 ) return -1;
    if ( vInit )
    {
        if ( Vec_IntSize(vInit) != Aig_ManRegNum(pAig) ) return -1;
        for ( i = 0; i < Vec_IntSize(vInit); i++ )
            if ( Vec_IntEntry(vInit, i) != 0 ) return -1;
    }
    Ssw_RarSetDefaultParams(&Pars);
    Pars.TimeOut = pPars->nTimeOut;
    Pars.fVerbose = pPars->fVerbose;
    Pars.fSilent = pPars->fSilent;
    Pars.pFuncProgress = pPars->pFuncStop ? Pdr2_PolicySimStop : NULL;
    Pars.pProgress = pPars;
    pGia = Gia_ManFromAigSimple( pAig );
    Abc_CexFreeP( &pAig->pSeqModel );
    pAig->pSeqModel = Ssw_RarFindCexGia( pGia, &Pars );
    Gia_ManStop( pGia );
    if ( pAig->pSeqModel == NULL )
        return -1;
    pPars->iFrame = pAig->pSeqModel->iFrame;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Runs incremental bounded search over groups of consecutive frames.]

  Description [Only returns a witness that replays on the supplied graph.]

  SideEffects []

***********************************************************************/
int Pdr2_ManWindowBmc( Aig_Man_t * pAig, Vec_Int_t * vInit, Pdr2_Par_t * pPars, int Seconds, int nGroup )
{
    Bmc_GiaPar_t Pars;
    Gia_Man_t * pGia;
    int i, Result = -1;
    if ( vInit )
        for ( i = 0; i < Vec_IntSize(vInit); ++i ) if ( Vec_IntEntry(vInit, i) ) return -1;
    Bmc_GiaSetDefaultParams(&Pars);
    Pars.nTimeOut = Seconds;
    Pars.nMemoryLimit = 1536;
    Pars.fSilent = 1;
    Pars.fVerbose = pPars->fVerbose && !pPars->fSilent;
    Pars.pFuncStop = pPars->pFuncStop ? Pdr2_PolicyBoundedStop : NULL;
    Pars.pStopData = pPars;
    pGia = Gia_ManFromAigSimple(pAig);
    if ( Bmc_GiaPerformWindow(pGia, &Pars, nGroup) == 0 && pGia->pCexSeq &&
         Saig_ManVerifyCex(pAig, pGia->pCexSeq) )
    {
        Abc_CexFreeP(&pAig->pSeqModel);
        pAig->pSeqModel = pGia->pCexSeq;
        pGia->pCexSeq = NULL;
        pPars->iFrame = pAig->pSeqModel->iFrame;
        Result = 0;
    }
    Gia_ManStop(pGia);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Searches for a witness with correlated primary inputs.]

  Description [Groups nearby low-fanout inputs while preserving independent
  controls. Every input trace of the reduced machine expands to a trace of
  the original. A proof of the reduced machine does not establish safety.]

  SideEffects [Returns a counterexample in the original input coordinates.]

***********************************************************************/
static int Pdr2_PolicyInputWitness( Aig_Man_t * pAig, Vec_Int_t * vInit, Pdr2_Par_t * pPars )
{
    int Width = atoi(Gip_OptionGet("PDR2_INPUT_WIDTH"));
    int Lanes = Gip_OptionGet("PDR2_INPUT_LANES") ? atoi(Gip_OptionGet("PDR2_INPUT_LANES")) : 0;
    int nPis = Saig_ManPiNum(pAig), nRegs = Aig_ManRegNum(pAig), nNew = 0, Shared = -1;
    int i, f, Ret = -1, * pMap = ABC_ALLOC(int, nPis);
    Vec_Int_t * vLanes = Lanes ? Vec_IntStartFull(Width) : NULL;
    Aig_Obj_t * pObj;
    Aig_Man_t * pNew = NULL;
    Abc_Cex_t * pSmall = NULL, * pBig;
    abctime Stop = Abc_Clock() + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC;
    Saig_ManForEachPi(pAig, pObj, i)
    {
        if ( i % Width == 0 ) Shared = -1;
        if ( Aig_ObjRefs(pObj) > 3 ) pMap[i] = Abc_Var2Lit(nNew++, 0);
        else if ( vLanes )
        {
            int Lane = i % Width, Var = Vec_IntEntry(vLanes, Lane);
            if ( Var < 0 ) Vec_IntWriteEntry(vLanes, Lane, (Var = nNew++));
            pMap[i] = Abc_Var2Lit(Var, Lanes == 2 && (((unsigned)i * 2654435761u) >> 31));
        }
        else
        {
            if ( Shared < 0 ) Shared = nNew++;
            pMap[i] = Abc_Var2Lit(Shared, 0);
        }
    }
    if ( nNew == nPis || Aig_ManBufNum(pAig) || Aig_ManExorNum(pAig) ) goto done;
    pNew = Aig_ManStart(Aig_ManNodeNum(pAig));
    pNew->pName = Abc_UtilStrsav(pAig->pName);
    Aig_ManConst1(pAig)->pData = Aig_ManConst1(pNew);
    for ( i = 0; i < nNew; ++i ) Aig_ObjCreateCi(pNew);
    Saig_ManForEachPi(pAig, pObj, i)
        pObj->pData = Aig_NotCond(Aig_ManCi(pNew, Abc_Lit2Var(pMap[i])), Abc_LitIsCompl(pMap[i]));
    Saig_ManForEachLo(pAig, pObj, i) pObj->pData = Aig_ObjCreateCi(pNew);
    Aig_ManForEachNode(pAig, pObj, i)
        pObj->pData = Aig_And(pNew, Aig_ObjChild0Copy(pObj), Aig_ObjChild1Copy(pObj));
    Aig_ManForEachCo(pAig, pObj, i) Aig_ObjCreateCo(pNew, Aig_ObjChild0Copy(pObj));
    Aig_ManSetRegNum(pNew, nRegs);
    Aig_ManCleanup(pNew);
    if ( pPars->fVerbose )
        Abc_Print(1, "Correlated input search: %d inputs reduced to %d, %d nodes.\n", nPis, nNew, Aig_ManNodeNum(pNew));
    if ( Aig_ObjChild0(Aig_ManCo(pNew, 0)) == Aig_ManConst0(pNew) ||
         (pPars->pFuncStop && pPars->pFuncStop(pPars->RunId)) ) goto done;
    if ( atoi(Gip_OptionGet("PDR2_INPUT_BOUNDED")) )
    {
        Bmc_GiaPar_t Pars;
        Gia_Man_t * pGia;
        if ( vInit )
            for ( i = 0; i < nRegs; ++i ) if ( Vec_IntEntry(vInit, i) ) goto done;
        pGia = Gia_ManFromAigSimple(pNew);
        Bmc_GiaSetDefaultParams(&Pars);
        Pars.TimeToStop = pPars->nTimeOut ? Stop : 0;
        Pars.nMemoryLimit = 1536;
        Pars.fSilent = 1;
        Pars.pFuncStop = pPars->pFuncStop ? Pdr2_PolicyBoundedStop : NULL;
        Pars.pStopData = pPars;
        if ( Bmc_GiaPerform(pGia, &Pars) == 0 )
        {
            pSmall = pGia->pCexSeq;
            pGia->pCexSeq = NULL;
        }
        Gia_ManStop(pGia);
    }
    else
    {
        Pdr2_Par_t Child = *pPars;
        if ( Child.nTimeOut )
        {
            if ( Stop - Abc_Clock() < CLOCKS_PER_SEC ) goto done;
            Child.nTimeOut = (int)((Stop - Abc_Clock()) / CLOCKS_PER_SEC);
        }
        if ( Pdr2_ManSolveInit(pNew, vInit, &Child) == 0 )
        {
            pSmall = pNew->pSeqModel;
            pNew->pSeqModel = NULL;
        }
    }
    if ( !pSmall || pSmall->iFrame < 0 || pSmall->nRegs != nRegs || pSmall->nPis != nNew ||
         ((ABC_INT64_T)pSmall->iFrame + 1) * nPis + nRegs >= INT_MAX ) goto done;
    pBig = Abc_CexAlloc(nRegs, nPis, pSmall->iFrame + 1);
    pBig->iPo = 0;
    pBig->iFrame = pSmall->iFrame;
    for ( i = 0; i < nRegs; ++i )
        if ( Abc_InfoHasBit(pSmall->pData, i) ) Abc_InfoSetBit(pBig->pData, i);
    for ( f = 0; f <= pSmall->iFrame; ++f )
        for ( i = 0; i < nPis; ++i )
            if ( Abc_InfoHasBit(pSmall->pData, nRegs + nNew*f + Abc_Lit2Var(pMap[i])) ^ Abc_LitIsCompl(pMap[i]) )
                Abc_InfoSetBit(pBig->pData, nRegs + nPis*f + i);
    // The caller checks the expanded trace, including the original reset.
    Abc_CexFreeP(&pAig->pSeqModel);
    pAig->pSeqModel = pBig;
    pPars->iFrame = pBig->iFrame;
    Ret = 0;
done:
    Abc_CexFreeP(&pSmall);
    Vec_IntFreeP(&vLanes);
    if ( pNew ) Aig_ManStop(pNew);
    ABC_FREE(pMap);
    return Ret;
}

/**Function*************************************************************

  Synopsis    [Checks the witness interface and initial state, then replays the original AIG.]

  Description []

***********************************************************************/
static int Pdr2_PolicyCheckCex( Aig_Man_t * pAig, Vec_Int_t * vInit, Abc_Cex_t * pCex, int fFirst )
{
    int i, Init;
    if ( !pCex || pCex->iPo != 0 || pCex->iFrame < 0 ||
         pCex->nRegs != Aig_ManRegNum(pAig) || pCex->nPis != Saig_ManPiNum(pAig) ||
         pCex->nBits != pCex->nRegs + ((ABC_INT64_T)pCex->iFrame + 1) * pCex->nPis )
        return 0;
    for ( i = 0; i < pCex->nRegs; i++ )
    {
        Init = vInit ? Vec_IntEntry(vInit, i) : 0;
        if ( Init != 2 && Init != Abc_InfoHasBit(pCex->pData, i) )
            return 0;
    }
    // A bounded query may choose a later bad frame. Trim the original trace before replay.
    if ( fFirst && !Pdr2_ManFirstBad(pAig, pCex) ) return 0;
    return Saig_ManVerifyCex(pAig, pCex);
}

/**Function*************************************************************

  Synopsis    [Adapts a PDR cancellation request to interpolation.]

  Description []

  SideEffects []

  SeeAlso     [Pdr2_PolicyInterpolate]

***********************************************************************/
static int Pdr2_PolicyStop( void * pData )
{
    Pdr2_Par_t * p = (Pdr2_Par_t *)pData;
    return p->pFuncStop(p->RunId);
}

/**Function*************************************************************

  Synopsis    [Collects up to 64 distinct terms of a conjunction on the GIA.]

  Description [Visits internal nodes as well, so a complemented register
  driver can be recognized even when the conjunction was flattened.]

  SideEffects [Marks visited literals and fills the leaf vector.]

  SeeAlso     [Pdr2_PolicyControls]

***********************************************************************/
static int Pdr2_PolicyTerms( Gia_Man_t * p, int Root, int Polarity, int * pSeen,
    int Stamp, Vec_Int_t * vWork, Vec_Int_t * vLeaves )
{
    int Lit;
    Vec_IntClear(vWork);
    Vec_IntClear(vLeaves);
    Vec_IntPush(vWork, Root);
    while ( Vec_IntSize(vWork) )
    {
        Gia_Obj_t * pObj;
        Lit = Vec_IntPop(vWork);
        if ( pSeen[Lit] == Stamp ) continue;
        pSeen[Lit] = Stamp;
        pObj = Gia_ManObj(p, Abc_Lit2Var(Lit));
        if ( Abc_LitIsCompl(Lit) == Polarity && Gia_ObjIsAnd(pObj) )
        {
            Vec_IntPush(vWork, Gia_ObjFaninLit1p(p, pObj) ^ Polarity);
            Vec_IntPush(vWork, Gia_ObjFaninLit0p(p, pObj) ^ Polarity);
        }
        else if ( Vec_IntSize(vLeaves) == 64 )
            return 0;
        else
            Vec_IntPush(vLeaves, Lit);
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Finds primary inputs that can steer simulation away from failure of a constraint.]

  Description [Look for a register whose driver is the negation of a
  conjunct of the property. Prefer inputs occurring in many clauses of
  this conjunct. The selected inputs are hints only.]

  SideEffects []

  SeeAlso     [Pdr2_PolicyBurst]

***********************************************************************/
static Vec_Int_t * Pdr2_PolicyControls( Gia_Man_t * p )
{
    int * pSeen = ABC_CALLOC(int, 2 * Gia_ManObjNum(p));
    int * pCount = ABC_CALLOC(int, Gia_ManObjNum(p));
    int Bad = Gia_ObjFaninLit0p(p, Gia_ManPo(p, 0));
    int i, k, Lit, Term, Root = -1, Stamp = 1, Pass, Best, Score, Max;
    Vec_Int_t * vWork = Vec_IntAlloc(64), * vTerms = Vec_IntAlloc(64);
    Vec_Int_t * vLeaves = Vec_IntAlloc(64), * vPairs = Vec_IntAlloc(32);
    Gia_Obj_t * pObj;
    if ( !Pdr2_PolicyTerms(p, Bad, 0, pSeen, Stamp, vWork, vTerms) || Vec_IntSize(vTerms) < 3 )
        goto done;
    Gia_ManForEachRi( p, pObj, i )
    {
        Lit = Abc_LitNot(Gia_ObjFaninLit0p(p, pObj));
        if ( Lit != Bad && pSeen[Lit] && !Abc_LitIsCompl(Lit) && Gia_ObjIsAnd(Gia_ObjFanin0(pObj)) )
        {
            Root = Lit;
            break;
        }
    }
    if ( Root < 0 || !Pdr2_PolicyTerms(p, Root, 0, pSeen, ++Stamp, vWork, vTerms) )
        goto done;
    for ( Pass = 0; Pass < 2; Pass++ )
        Vec_IntForEachEntry( vTerms, Term, i )
        {
            if ( !Pdr2_PolicyTerms(p, Term, 1, pSeen, ++Stamp, vWork, vLeaves) ) continue;
            Best = Max = -1;
            Vec_IntForEachEntry( vLeaves, Lit, k )
            {
                if ( !Gia_ObjIsPi(p, Gia_ManObj(p, Abc_Lit2Var(Lit))) ) continue;
                if ( !Pass ) pCount[Abc_Lit2Var(Lit)]++;
                else
                {
                    Score = pCount[Abc_Lit2Var(Lit)];
                    if ( Score > Max )
                        Best = Lit, Max = Score;
                }
            }
            if ( Best >= 0 ) Vec_IntPushTwo(vPairs, Term, Best);
        }
done:
    Vec_IntFree(vLeaves);
    Vec_IntFree(vTerms);
    Vec_IntFree(vWork);
    ABC_FREE(pCount);
    ABC_FREE(pSeen);
    return vPairs;
}

/**Function*************************************************************

  Synopsis    [Evaluates a list of AND gates in topological order.]

  Description []

  SideEffects [Updates the simulation words of the gates.]

  SeeAlso     [Pdr2_PolicyBurst]

***********************************************************************/
static inline void Pdr2_PolicyEvaluate( Vec_Int_t * vNodes, word * pValues )
{
    int * p = Vec_IntArray(vNodes), * pEnd = p + Vec_IntSize(vNodes);
    for ( ; p < pEnd; p += 3 )
    {
        word Value = pValues[p[1]] & pValues[p[2]];
        pValues[p[0]] = Value;
        pValues[p[0]+1] = ~Value;
    }
}

/**Function*************************************************************

  Synopsis    [Simulates bursts of input activity under feedback from the property.]

  Description [Hold different subsets of the control inputs active while
  varying the data. Then vary all inputs. Before taking a step, try to
  satisfy violated control clauses by changing the selected inputs. Always
  evaluate the full circuit with the resulting vector. No restriction on
  the input vectors is carried over to proof search.]

  SideEffects [Returns only a concrete witness for replay or undecided.]

  SeeAlso     [Pdr2_ManBurstGia]

***********************************************************************/
static int Pdr2_PolicyBurst( Gia_Man_t * p, Pdr2_Par_t * pPars, int nBurstFrames )
{
    int nPis = Gia_ManPiNum(p), nRegs = Gia_ManRegNum(p), nFrames, fPulse;
    int i, k, f, Lit, Term, Pass, Bit, nCtrl = 0, Bad = Gia_ObjFaninLit0p(p, Gia_ManPo(p, 0));
    Vec_Int_t * vPairs = Pdr2_PolicyControls(p), * vCheck, * vFull;
    word * pValues, * pTrace, * pControl, * pNext, Rand = ABC_CONST(0x9e3779b97f4a7c15);
    char * pMark;
    Gia_Obj_t * pObj;
    Abc_Cex_t * pCex = NULL;
    if ( Vec_IntSize(vPairs) < 4 )
    {
        Vec_IntFree(vPairs);
        return -1;
    }
    // With a few control clauses, try marking one data word at
    // the end of a burst, then reverse the controls.
    fPulse = Vec_IntSize(vPairs) <= 8;
    nFrames = fPulse ? 257 : nBurstFrames;
    vCheck = Vec_IntAlloc(256);
    vFull = Vec_IntAlloc(3 * Gia_ManAndNum(p));
    pMark = ABC_CALLOC(char, Gia_ManObjNum(p));
    pValues = ABC_CALLOC(word, 2 * Gia_ManObjNum(p));
    pTrace = ABC_ALLOC(word, nFrames * nPis);
    pControl = ABC_CALLOC(word, nPis);
    pNext = ABC_ALLOC(word, nRegs);
    for ( i = 0; i < Vec_IntSize(vPairs); i += 2 )
    {
        pMark[Abc_Lit2Var(Vec_IntEntry(vPairs, i))] = 1;
        pMark[Abc_Lit2Var(Vec_IntEntry(vPairs, i+1))] = 1;
    }
    Gia_ManForEachAndReverse( p, pObj, i )
        if ( pMark[i] )
            pMark[Gia_ObjFaninId0(pObj, i)] = pMark[Gia_ObjFaninId1(pObj, i)] = 1;
    Gia_ManForEachAnd( p, pObj, i )
    {
        int Lit0 = Gia_ObjFaninLit0p(p, pObj), Lit1 = Gia_ObjFaninLit1p(p, pObj);
        Vec_IntPushThree(vFull, Gia_Obj2Lit(p, pObj), Lit0, Lit1);
        if ( pMark[i] ) Vec_IntPushThree(vCheck, Gia_Obj2Lit(p, pObj), Lit0, Lit1);
    }
    memset(pMark, 0, Gia_ManObjNum(p));
    for ( i = 1; i < Vec_IntSize(vPairs); i += 2 )
        pMark[Abc_Lit2Var(Vec_IntEntry(vPairs, i))] = 1;
    pValues[1] = ~(word)0;
    Gia_ManForEachRo( p, pObj, i )
        pValues[Gia_Obj2Lit(p, pObj)+1] = ~(word)0;
    Gia_ManForEachPi( p, pObj, i )
        if ( pMark[Gia_ObjId(p, pObj)] )
        {
            word Value = Pdr2_SeedRandom(&Rand);
            // Enumerate small control interfaces in each group. Otherwise
            // bias half the random traces toward simultaneous assertions.
            if ( fPulse && nCtrl < 3 )
                Value = ~(word)0 / (((word)1 << (1 << nCtrl)) + 1);
            pControl[i] = fPulse ? Value : Value | (Value << 32);
            nCtrl++;
        }
    for ( f = 0; f < nFrames; f++ )
    {
        word Reverse = 0, Pulse = 0;
        if ( (pPars->timePolicyStop && Abc_Clock() >= pPars->timePolicyStop) ||
             (pPars->pFuncStop && pPars->pFuncStop(pPars->RunId)) ) break;
        // Use four groups of sixteen lanes with geometrically spaced
        // bursts. Only the last write carries random data.
        if ( fPulse )
            for ( k = 0; k < 4; k++ )
            {
                word Mask = (word)0xffff << (16*k);
                if ( f > (16 << k) ) Reverse |= Mask;
                if ( f == (16 << k) ) Pulse |= Mask;
            }
        Gia_ManForEachPi( p, pObj, i )
        {
            word Value = 0;
            if ( f && fPulse )
                Value = pControl[i] ? pControl[i] ^ Reverse : Pulse ? Pdr2_SeedRandom(&Rand) & Pulse : 0;
            else if ( f > 33 && f <= nFrames/2 + 1 && pControl[i] )
            {
                // Keep one half of the traces on the original 64-frame
                // schedule while the other half continues the long burst.
                word Mask = ABC_CONST(0xffffffff);
                Value = (Pdr2_SeedRandom(&Rand) & Mask) | (pControl[i] & ~Mask);
            }
            else if ( f )
                Value = f <= nFrames/2 + 1 && pControl[i] ? pControl[i] : Pdr2_SeedRandom(&Rand);
            Lit = Gia_Obj2Lit(p, pObj);
            pValues[Lit] = Value;
            pValues[Lit+1] = ~Value;
        }
        for ( Pass = 0; Pass < 2; Pass++ )
        {
            word Changed = 0;
            Pdr2_PolicyEvaluate(vCheck, pValues);
            for ( k = 0; k < Vec_IntSize(vPairs); k += 2 )
            {
                Term = Vec_IntEntry(vPairs, k);
                Lit = Vec_IntEntry(vPairs, k+1);
                Changed |= ~pValues[Term];
                pValues[Lit] |= ~pValues[Term];
                pValues[Abc_LitNot(Lit)] = ~pValues[Lit];
            }
            if ( !Changed ) break;
        }
        Pdr2_PolicyEvaluate(vFull, pValues);
        Gia_ManForEachPi( p, pObj, i )
            pTrace[f*nPis+i] = pValues[Gia_Obj2Lit(p, pObj)];
        if ( pValues[Bad] )
        {
            Bit = Abc_TtFindFirstBit2(pValues+Bad, 1);
            pCex = Abc_CexAlloc(nRegs, nPis, f+1);
            pCex->iFrame = f;
            for ( i = 0; i < (f+1)*nPis; i++ )
                pCex->pData[(nRegs+i)>>5] |= (unsigned)((pTrace[i] >> Bit) & 1) << ((nRegs+i) & 31);
            break;
        }
        Gia_ManForEachRi( p, pObj, i )
            pNext[i] = pValues[Gia_ObjFaninLit0p(p, pObj)];
        Gia_ManForEachRo( p, pObj, i )
        {
            Lit = Gia_Obj2Lit(p, pObj);
            pValues[Lit] = pNext[i];
            pValues[Lit+1] = ~pNext[i];
        }
    }
    if ( pPars->fVerbose && !pPars->fSilent )
        Abc_Print(1, "Control simulation: %d clauses, %d gates, %d frames, %s.\n",
            Vec_IntSize(vPairs)/2, Vec_IntSize(vCheck)/3, f + (pCex != NULL), pCex ? "witness" : "no witness");
    // Replay on the original GIA, independently of the compiled gate list.
    if ( pCex && !Gia_ManVerifyCex(p, pCex, 0) )
    {
        Abc_Print(-1, "Counterexample verification failed on the original GIA.\n");
        Abc_CexFreeP(&pCex);
    }
    ABC_FREE(pNext);
    ABC_FREE(pControl);
    ABC_FREE(pTrace);
    ABC_FREE(pValues);
    ABC_FREE(pMark);
    Vec_IntFree(vFull);
    Vec_IntFree(vCheck);
    Vec_IntFree(vPairs);
    p->pCexSeq = pCex;
    return pCex ? 0 : -1;
}

/**Function*************************************************************

  Synopsis    [Tries concrete witnesses before building the AIG used by PDR.]

  Description [A failed simulation leaves the subsequent proof search
  unrestricted. The counterexample is checked on the original circuit.]

  SideEffects [Stores a verified counterexample and its frame on success.]

  SeeAlso     [Pdr2_ManSolveGia]

***********************************************************************/
int Pdr2_ManBurstGia( Gia_Man_t * p, Pdr2_Par_t * pPars )
{
    Pdr2_Par_t Child = *pPars;
    abctime Start, Stop;
    int Result;
    if ( Gia_ManPoNum(p) != 1 || p->nConstrs || Gia_ManObjNum(p) > INT_MAX / 2 ||
         pPars->nFrameMax || pPars->nPropLimit || pPars->nInitLiReg || pPars->fDumpInv || pPars->fVerifyComplete ||
         !Pdr2_PolicyUseBurst(Gia_ManPiNum(p), Gia_ManRegNum(p), Gia_ManAndNum(p)) ||
         Gip_OptionGet("PDR2_PLAN") || Gip_OptionGet("PDR2_FEATURES") || Gip_OptionGet("PDR2_POLICY_PARAMS") )
        return -1;
    Start = Abc_Clock();
    Stop = Start + CLOCKS_PER_SEC;
    if ( Child.timePolicyStop <= 0 || Stop < Child.timePolicyStop ) Child.timePolicyStop = Stop;
    Result = Pdr2_PolicyBurst(p, &Child, 64);
    if ( pPars->fVerbose && !pPars->fSilent )
        Abc_Print(1, "POLICY_STAGE_DONE control-simulation seconds=%.3f result=%d\n",
                  (double)(Abc_Clock() - Start) / CLOCKS_PER_SEC, Result);
    if ( Result == 0 ) pPars->iFrame = p->pCexSeq->iFrame;
    return Result;
}

/**Function*************************************************************

  Synopsis    [Tries longer control bursts before the jumping BMC search.]

  Description [Allow one second per 250,000 objects within the worker's
  deadline. The short pulse patterns keep their original schedule.]

  SideEffects [Stores a replayed counterexample on success.]

  SeeAlso     [Pdr2_ManBurstGia]

***********************************************************************/
int Pdr2_ManBurstBmc( Gia_Man_t * p, abctime TimeStop, int (*pFuncStop)(int) )
{
    Pdr2_Par_t Pars;
    int nObjs = Gia_ManObjNum(p);
    if ( Gia_ManPoNum(p) != 1 || p->nConstrs || nObjs > 1000000 ||
         !Pdr2_PolicyBurstShape(Gia_ManPiNum(p), Gia_ManRegNum(p), Gia_ManAndNum(p)) )
        return -1;
    memset( &Pars, 0, sizeof(Pars) );
    Pars.pFuncStop = pFuncStop;
    Pars.timePolicyStop = Abc_Clock() + (abctime)((nObjs + 249999) / 250000) * CLOCKS_PER_SEC;
    if ( TimeStop > 0 && TimeStop < Pars.timePolicyStop ) Pars.timePolicyStop = TimeStop;
    return Pdr2_PolicyBurst( p, &Pars, 512 );
}

/**Function*************************************************************

  Synopsis    [Joins two paths meeting at the same latch assignment.]

  Description [Forward inputs lead from the parent to the node. Backward
  inputs lead to the parent, or cause failure at the last state. The two
  records of the meeting state therefore supply consecutive input vectors.]

  SideEffects []

  SeeAlso     [Pdr2_Enumerate]

***********************************************************************/
static Abc_Cex_t * Pdr2_QueueCex( int nRegs, int nPis, int * pParents, unsigned * pInputs, int Head, int Tail )
{
    int i, k, f, nFront = 0, nBack = 0;
    Abc_Cex_t * pCex;
    for ( i = Head; i; i = pParents[i] ) nFront++;
    for ( i = Tail; i >= 0; i = pParents[i] ) nBack++;
    pCex = Abc_CexAlloc(nRegs, nPis, nFront + nBack);
    pCex->iFrame = nFront + nBack - 1;
    for ( f = nFront, i = Tail; i >= 0; i = pParents[i], f++ )
        for ( k = 0; k < nPis; k++ )
            if ( Abc_InfoHasBit(pInputs, i*nPis + k) )
                Abc_InfoSetBit(pCex->pData, nRegs + f*nPis + k);
    for ( f = nFront, i = Head; i; i = pParents[i] )
    {
        f--;
        for ( k = 0; k < nPis; k++ )
            if ( Abc_InfoHasBit(pInputs, i*nPis + k) )
                Abc_InfoSetBit(pCex->pData, nRegs + f*nPis + k);
    }
    return pCex;
}

/**Function*************************************************************

  Synopsis    [Meets forward and backward searches at an exact state.]

  Description [The first backward query enumerates every state with a
  failing input. A solver blocks only its own discoveries, on the latch
  outputs for predecessors and the latch inputs for successors. Thus a
  repeated state in the shared hash connects the two paths. Exhaustion
  of either stack proves safety. Interruption never closes a frontier.]

  SideEffects [Stores a trace when the searches meet.]

  SeeAlso     [Pdr2_PolicyQueue Pdr2_QueueCex]

***********************************************************************/
static int Pdr2_Enumerate( Aig_Man_t * p, Pdr2_Par_t * pPars, int * pVars, sat_solver * pBad, sat_solver * pNext )
{
    enum { MaxStates = 16384, MaxPending = 768, MaxRegs = 512 };
    int nRegs = Aig_ManRegNum(p), nPis = Saig_ManPiNum(p), nWords = Abc_BitWordNum(nRegs);
    int k, Back, State, Known, Var, Value, Ret, Count = 0, Result = -1;
    int Expanded[2] = { 0, 0 };
    int Lits[MaxRegs], Block[MaxRegs], * pParents = ABC_ALLOC(int, MaxStates);
    unsigned * pInputs = ABC_CALLOC(unsigned, Abc_BitWordNum(MaxStates*nPis));
    Vec_Int_t * vStates = Vec_IntStart(nWords*MaxStates);
    Hsh_IntMan_t * pHash = Hsh_IntManStart(vStates, nWords, MaxStates);
    Vec_Int_t * vStack[2];
    sat_solver * pSat;
    Aig_Obj_t * pObj;
    double PropLimit = 4 * Pdr2_ManPropUnit(pPars);
    vStack[0] = Vec_IntAlloc(512);
    vStack[1] = Vec_IntAlloc(512);
    // State zero is the reset state. The negative index seeds the bad set.
    Vec_IntPush(vStack[0], Hsh_IntManAdd(pHash, Count));
    Count++;
    Vec_IntPush(vStack[1], -1);
    Saig_ManForEachLi( p, pObj, k )
        Block[k] = Abc_Var2Lit(pVars[Aig_ObjId(pObj)], 0);
    if ( !sat_solver_addclause(pNext, Block, Block+nRegs) ) goto done;
    for ( ; ; )
    {
        int nFwd = Vec_IntSize(vStack[0]);
        int nBack = Vec_IntSize(vStack[1]);
        if ( !nFwd || !nBack )
        {
            Result = 1;
            break;
        }
        // A backward query uses one time frame. A forward query also
        // checks the continuation. Favor backward search without starving
        // a small reachable set when the backward paths are very deep.
        Back = nBack <= 4 * nFwd && Expanded[1] <= 4 * (1 + Expanded[0]);
        Expanded[Back]++;
        pSat = Back ? pBad : pNext;
        State = Vec_IntPop(vStack[Back]);
        if ( State < 0 )
            Lits[0] = Abc_Var2Lit(pVars[Aig_ObjId(Aig_ManCo(p, 0))], 0);
        else for ( k = 0; k < nRegs; k++ )
        {
            pObj = Back ? Saig_ManLi(p, k) : Saig_ManLo(p, k);
            Value = Abc_InfoHasBit(Hsh_IntData(pHash, State), k);
            Lits[k] = Abc_Var2Lit(pVars[Aig_ObjId(pObj)], !Value);
        }
        for ( ; ; )
        {
            if ( pBad->stats.propagations + pNext->stats.propagations >= PropLimit ||
                 (pPars->pFuncStop && pPars->pFuncStop(pPars->RunId)) ||
                 (pPars->timePolicyStop > 0 && Abc_Clock() >= pPars->timePolicyStop) ) goto done;
            Ret = sat_solver_solve(pSat, Lits, Lits + (State < 0 ? 1 : nRegs), 10000, 0, 0, 0);
            if ( Ret == l_False ) break;
            if ( Ret != l_True || Count >= MaxStates ) goto done;
            pParents[Count] = State;
            Saig_ManForEachPi( p, pObj, k )
                if ( sat_solver_var_value(pSat, pVars[Aig_ObjId(pObj)]) )
                    Abc_InfoSetBit(pInputs, Count*nPis + k);
            for ( k = 0; k < nRegs; k++ )
            {
                pObj = Back ? Saig_ManLo(p, k) : Saig_ManLi(p, k);
                Var = pVars[Aig_ObjId(pObj)];
                Value = sat_solver_var_value(pSat, Var);
                if ( Value ) Abc_InfoSetBit(Hsh_IntData(pHash, Count), k);
                Block[k] = Abc_Var2Lit(Var, Value);
            }
            Known = Hsh_IntManAdd(pHash, Count);
            if ( Known != Count )
            {
                p->pSeqModel = Pdr2_QueueCex(nRegs, nPis, pParents, pInputs,
                                             Back ? Known : Count, Back ? Count : Known);
                Result = 0;
                goto done;
            }
            Vec_IntPush(vStack[Back], Count++);
            if ( Vec_IntSize(vStack[0]) + Vec_IntSize(vStack[1]) > MaxPending ) goto done;
            if ( !sat_solver_addclause(pSat, Block, Block + nRegs) ) goto done;
        }
    }
done:
    if ( pPars->fVerbose && !pPars->fSilent )
        Abc_Print(1, "State enumeration: %d states, %d pending forward, %d pending backward, result %d.\n",
            Count, Vec_IntSize(vStack[0]), Vec_IntSize(vStack[1]), Result);
    Hsh_IntManStop(pHash);
    Vec_IntFree(vStates);
    Vec_IntFree(vStack[0]);
    Vec_IntFree(vStack[1]);
    ABC_FREE(pParents);
    ABC_FREE(pInputs);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Checks a monitor before enumerating the graph from both ends.]

  Description [For a transition relation encoded using registered inputs,
  look for an absorbing monitor M. Prove M implies M' and bad implies !M'.
  Thus any bad trace keeps the monitor clear through the transition at
  its final frame. On such a trace each non-final state has a successor
  satisfying !M' and admitting a continuation with !M''. Conversely,
  every predecessor of a state that can reach bad has a clear monitor.
  This allows a two-frame forward filter and one-frame backward steps.]

  SideEffects [A wide frontier, a failed precondition or an inconclusive
  SAT call leaves the problem open for PDR.]

  SeeAlso     [Pdr2_Enumerate]

***********************************************************************/
static int Pdr2_PolicyQueue( Aig_Man_t * p, Pdr2_Par_t * pPars )
{
    int nPis = Saig_ManPiNum(p), nRegs = Aig_ManRegNum(p), Monitor = -1;
    int i, Var, Result = -1, * pVars, Lits[2];
    Aig_Obj_t * pObj;
    sat_solver * pBad = NULL, * pNext = NULL;
    Cnf_Dat_t * pCnf;
    Cnf_Man_t * pMan;
    if ( nRegs != nPis+1 || nRegs > 512 || !nPis || Aig_ManNodeNum(p) > 500000 ) return -1;
    Saig_ManForEachLi( p, pObj, i )
        if ( !Saig_ObjIsPi(p, Aig_ObjFanin0(pObj)) )
        {
            if ( Monitor >= 0 ) return -1;
            Monitor = i;
        }
    if ( Monitor < 0 ) return -1;
    // Map all outputs as free literals, including the property. Restore
    // the latch boundary before connecting the two frames.
    Aig_ManSetRegNum(p, 0);
    pMan = Cnf_ManStart();
    pCnf = Cnf_DeriveWithMan(pMan, p, Aig_ManCoNum(p));
    Cnf_ManStop(pMan);
    Aig_ManSetRegNum(p, nRegs);
    if ( !pCnf ) return -1;
    pVars = pCnf->pVarNums;
    Aig_ManForEachCi( p, pObj, i )
        if ( pVars[Aig_ObjId(pObj)] < 0 ) goto done;
    Aig_ManForEachCo( p, pObj, i )
        if ( pVars[Aig_ObjId(pObj)] < 0 ) goto done;
    pBad = (sat_solver *)Cnf_DataWriteIntoSolver(pCnf, 1, 0);
    pNext = (sat_solver *)Cnf_DataWriteIntoSolver(pCnf, 2, 0);
    if ( !pBad || !pNext ) goto done;
    for ( i = 0; i < 2; i++ )
    {
        sat_solver * pSat = i ? pNext : pBad;
        sat_solver_set_runid(pSat, pPars->RunId);
        sat_solver_set_stop_func(pSat, pPars->pFuncStop);
        sat_solver_set_runtime_limit(pSat, pPars->timePolicyStop);
    }
    Var = pVars[Aig_ObjId(Saig_ManLi(p, Monitor))];
    Lits[0] = Abc_Var2Lit(pVars[Aig_ObjId(Saig_ManLo(p, Monitor))], 0);
    Lits[1] = Abc_Var2Lit(Var, 1);
    if ( sat_solver_solve(pBad, Lits, Lits + 2, 10000, 0, 0, 0) != l_False ) goto done;
    Lits[0] = Abc_Var2Lit(pVars[Aig_ObjId(Aig_ManCo(p, 0))], 0);
    Lits[1] = Abc_Var2Lit(Var, 0);
    if ( sat_solver_solve(pBad, Lits, Lits + 2, 10000, 0, 0, 0) != l_False ) goto done;
    for ( i = 0; i < 2; i++ )
    {
        int Lit = Abc_Var2Lit(Var + i*pCnf->nVars, 1);
        if ( !sat_solver_addclause(pNext, &Lit, &Lit + 1) ) goto done;
    }
    Result = Pdr2_Enumerate( p, pPars, pVars, pBad, pNext );
done:
    if ( pNext ) sat_solver_delete(pNext);
    if ( pBad ) sat_solver_delete(pBad);
    Cnf_DataFree(pCnf);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Tries incremental interpolation within the current PDR stage.]

  Description [The structural policy only runs on zero-initialized AIGs.
  Pass the absolute stage deadline so conversion time is charged once.]

  SideEffects [Transfers a witness to the stage for the usual replay.]

  SeeAlso     [Imc_ManPerform2WithStop]

***********************************************************************/
static int Pdr2_PolicyInterpolate( Aig_Man_t * pAig, Pdr2_Par_t * pPars, Gia_Man_t * pOriginal )
{
    Imc_Par_t Pars;
    Gia_Man_t * pGia;
    int Result;
    if ( pPars->nPropLimit ) return -1;
    pGia = pOriginal ? pOriginal : Gia_ManFromAig(pAig);
    Imc_ManSetDefaultParams(&Pars);
    Pars.nTimeOut = pPars->nTimeOut;
    Pars.nConfLimit = 65536;
    Pars.fCheckInvariant = pPars->fVerifyComplete;
    Pars.fSilent = 1;
    Result = Imc_ManPerform2WithStop(pGia, &Pars, pPars->timePolicyStop,
        pPars->pFuncStop ? Pdr2_PolicyStop : NULL, pPars);
    pPars->iFrame = Pars.iFrame;
    if ( Result == 0 )
    {
        Abc_CexFreeP(&pAig->pSeqModel);
        pAig->pSeqModel = pGia->pCexSeq;
        pGia->pCexSeq = NULL;
    }
    if ( !pOriginal ) Gia_ManStop(pGia);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Runs the selected stages within a shared deadline and transfers checked results.]

  Description []

  SideEffects [Transfers a checked counterexample to the original AIG.]

  SeeAlso     [Pdr2_ManPrintPolicy]

***********************************************************************/
int Pdr2_ManSolvePolicy( Aig_Man_t * pAig, Vec_Int_t * vInit, Pdr2_Par_t * pPars, Gia_Man_t * pGia )
{
    Pdr2_Policy_t * p = ABC_CALLOC(Pdr2_Policy_t, 1);
    Pdr2_Par_t Child;
    Gip_Options_t Options;
    const char * Keys[40], * Values[40];
    const char * pJftrDefault = NULL;
    abctime Start = Abc_Clock(), Deadline = pPars->nTimeOut ? Start + (abctime)pPars->nTimeOut * CLOCKS_PER_SEC : 0;
    int fChecked = pPars->iSchedule == PDR2_SCHED_CHECKED || pPars->iSchedule == PDR2_SCHED_AMPDR_CHECKED;
    int fTried = 0;
    int Count, Mode = !fChecked && Gip_OptionGet("PDR2_JOINT_MONITOR") ? atoi(Gip_OptionGet("PDR2_JOINT_MONITOR")) : 0;
    Aig_Man_t * pFirst = Mode ? Pdr2_PolicyFirstFail(pAig, vInit, &Count) : NULL;
    Aig_Man_t * pModel = pFirst ? pFirst : pAig;
    int F[12], fValid = Pdr2_PolicyFeatures(Mode == 2 ? pAig : pModel, F), i, k, nOptions, Budget, Result = -1;
    int fPrintParams = Gip_OptionGet("PDR2_POLICY_PARAMS") != NULL;
    int fAmpdr = pPars->iSchedule == PDR2_SCHED_AMPDR || pPars->iSchedule == PDR2_SCHED_AMPDR_CHECKED;
    int fFullChecked = fAmpdr && !fChecked && pPars->fVerify && pPars->fVerifyComplete;
    int iOrdinary = 0;
    abctime PreludeStop = 0;
    Pdr2_PolicyBuild(p, fValid ? F : NULL, fAmpdr || fChecked || pPars->iSchedule == PDR2_SCHED_TUNED, fAmpdr);
    if ( pPars->timePolicyStop > 0 && (!Deadline || pPars->timePolicyStop < Deadline) )
        Deadline = pPars->timePolicyStop;
    if ( fValid && fAmpdr ) Pdr2_PolicyPrecheck(p, pModel, F);
    if ( fValid && !fChecked && !fFullChecked ) Pdr2_PolicyMuxFirst(p, Mode == 2 ? pAig : pModel, pPars, Deadline);
    if ( fFullChecked )
    {
        Pdr2_PolicyKeepChecked(p);
        if ( pPars->nPreludeTimeMax > 0 )
            for ( i = 0; i < p->nStages; ++i )
                if ( !strcmp(p->Stages[i].pName, "ordinary") )
                {
                    int Seconds = pPars->nPreludeTimeMax;
                    if ( i == 2 && p->Stages[0].nSeconds > 0 && p->Stages[0].Checked == PDR2_STAGE_STRIDE &&
                         p->Stages[1].Checked == PDR2_STAGE_STRIDE )
                        Seconds = Abc_MinInt( Seconds, p->Stages[0].nSeconds );
                    iOrdinary = i;
                    PreludeStop = Start + (abctime)Seconds * CLOCKS_PER_SEC;
                    break;
                }
    }
    if ( p->nStages && (fAmpdr || pPars->iSchedule == PDR2_SCHED_TUNED) )
    {
        // Skip preliminary stages that do not use JFTR.
        int First = 0;
        const char * pOpening;
        while ( First + 1 < p->nStages && (!strcmp(p->Stages[First].pName, "interpolation") ||
                !strcmp(p->Stages[First].pName, "control-simulation")) ) First++;
        pOpening = p->Stages[First].pName;
        pJftrDefault = (!strcmp(pOpening, "abstraction") || !strcmp(pOpening, "dynamic-abstraction")) ? "0" : "8";
    }
    if ( fAmpdr && pPars->fDisableJftr ) pJftrDefault = "0";
    if ( pFirst && fValid && pPars->fVerbose )
        Abc_Print(1, "First-failure cofactor: %d monitor flops, bad cone %d flops and %d nodes.\n", Count, F[3], F[5]);
    pPars->nPhasesRun = pPars->nRestartsRun = pPars->fBmcDecided = 0;
    if ( pPars->fVerbose )
        Abc_Print(1, "Native structural policy: one active engine, shared deadline, %d stages.\n", p->nStages);
    for ( i = 0; i < p->nStages; i++ )
    {
        Pdr2_PolicyStage_t * s = &p->Stages[i];
        Aig_Man_t * pWork;
        abctime StageStart = Abc_Clock(), StageStop, StageLimit = Deadline;
        int fLast = i == p->nStages - 1;
        // The GIA entry point already tried the simulation before conversion.
        if ( s->pCommand && !strcmp(s->pCommand, "burst") ) continue;
        if ( pPars->pFuncStop && pPars->pFuncStop(pPars->RunId) ) break;
        if ( fChecked && (s->Checked <= PDR2_STAGE_DIRECT || (pPars->nPropLimit &&
             (s->Checked == PDR2_STAGE_STRIDE || s->Checked == PDR2_STAGE_WITNESS))) ) continue;
        if ( fChecked && s->Checked == PDR2_STAGE_TERNARY && (pPars->fUseAbs || pPars->nLiftSim == 2) )
            continue;
        Budget = s->nSeconds;
        if ( i < iOrdinary )
        {
            if ( StageStart >= PreludeStop ) continue;
            if ( !StageLimit || PreludeStop < StageLimit ) StageLimit = PreludeStop;
        }
        if ( StageLimit )
        {
            abctime Left = StageLimit - StageStart;
            int Seconds;
            if ( Left <= 0 ) break;
            Seconds = 1 + (int)((Left - 1) / CLOCKS_PER_SEC);
            if ( fChecked ) Budget = Abc_MinInt(Budget, Abc_MaxInt(1, Seconds / 2));
            else Budget = fLast ? Seconds : Abc_MinInt(Budget, Seconds);
        }
        else if ( fLast && !fChecked ) Budget = 0;
        if ( fChecked ) Budget = Abc_MinInt(Budget, s->Checked == PDR2_STAGE_SEARCH ? 30 : 90);
        StageStop = Budget ? StageStart + (abctime)Budget * CLOCKS_PER_SEC : 0;
        if ( StageLimit && (!StageStop || StageStop > StageLimit) ) StageStop = StageLimit;
        // Stage values precede defaults, so an explicit scheduled BMC budget
        // overrides the common zero budget without touching the environment.
        nOptions = 0;
        assert( s->nOptions + 5 <= (int)(sizeof(Keys) / sizeof(Keys[0])) );
        for ( k = 0; k < s->nOptions; k++ )
        {
            Keys[nOptions] = s->pKeys[k]; Values[nOptions++] = s->Values[k];
        }
        Keys[nOptions] = "PDR2_BMC"; Values[nOptions++] = "0";
        Keys[nOptions] = "PDR2_ABS_EPOCH"; Values[nOptions++] = "0";
        Keys[nOptions] = "PDR2_ABS_SCRATCH"; Values[nOptions++] = "1";
        if ( pJftrDefault )
        {
            Keys[nOptions] = "PDR2_JFTR_CONFS";
            Values[nOptions++] = pJftrDefault;
        }
        if ( fAmpdr )
        {
            Keys[nOptions] = "PDR2_WATCH_BINARY";
            Values[nOptions++] = "1";
        }
        memset(&Options, 0, sizeof(Options));
        Options.nOptions = nOptions; Options.pKeys = Keys; Options.pValues = Values; Options.fIsolate = 1;
        Options.pOverrides = pPars->pOptions;
        Gip_OptionsPush(&Options);
        if ( i == 0 && pJftrDefault && pPars->fVerbose && !pPars->fSilent )
            Abc_Print( 1, "POLICY_JFTR conflicts=%s\n", Gip_OptionGet("PDR2_JFTR_CONFS") );
        Pdr2_ManSetDefaultParams(&Child);
        Child.iSchedule = fAmpdr ? PDR2_SCHED_AMPDR_DIRECT : PDR2_SCHED_DIRECT;
        Child.fDisableJftr = pPars->fDisableJftr;
        Child.nRandomSeed = pPars->nRandomSeed;
        Child.nTimeOut = Budget;
        Child.timePolicyStop = StageStop;
        Child.fVerbose = pPars->fVerbose; Child.fVeryVerbose = pPars->fVeryVerbose; Child.fSilent = pPars->fSilent;
        Child.fVerify = pPars->fVerify; Child.fVerifyComplete = pPars->fVerifyComplete;
        Child.fDumpInv = pPars->fDumpInv; Child.pInvFileName = pPars->pInvFileName;
        Child.RunId = pPars->RunId; Child.pFuncStop = pPars->pFuncStop;
        Child.nPropUnit = pPars->nPropUnit;
        Child.nPropLimit = pPars->nPropLimit;
        if ( fAmpdr && !strcmp(s->pName, "conflict-cores") )
            Child.nPropLimit = (ABC_INT64_T)(10 * Pdr2_ManPropUnit(&Child));
        if ( fAmpdr && !strcmp(s->pName, "input-search-probe") )
            Child.nPropLimit = (ABC_INT64_T)(Pdr2_ManPropUnit(&Child) / 8);
        if ( fAmpdr && !strcmp(s->pName, "ordinary-probe") )
            Child.nPropLimit = (ABC_INT64_T)(Pdr2_ManPropUnit(&Child) / 16);
        if ( !Pdr2_PolicySetFlags(&Child, s->pFlags) )
        {
            Gip_OptionsPop(&Options);
            Abc_Print(1, "Internal error: invalid structural policy flags.\n");
            break;
        }
        if ( fPrintParams )
        {
            Abc_Print(1, "POLICY_PARAMS_STAGE %s\n", s->pName);
            Pdr2_ManPrintPolicyParams(&Child);
            Gip_OptionsPop(&Options);
            continue;
        }
        if ( pPars->fVerbose ) Abc_Print(1, "POLICY_STAGE %s budget=%d\n", s->pName, Budget);
        fTried = 1;
        pWork = Aig_ManDupSimple(pModel);
        assert(Aig_ManCiNum(pWork) == Aig_ManCiNum(pAig) && Aig_ManCoNum(pWork) == Aig_ManCoNum(pAig));
        assert(Aig_ManRegNum(pWork) == Aig_ManRegNum(pAig));
        if ( (fChecked || (fAmpdr && pPars->fVerifyComplete)) &&
             (s->Checked == PDR2_STAGE_WITNESS || s->Checked == PDR2_STAGE_STRIDE) )
            Result = Pdr2_ManCheckedProbe(pWork, vInit, &Child, s->Checked == PDR2_STAGE_STRIDE);
        else if ( s->pCommand && !strcmp(s->pCommand, "queue") )
            Result = Pdr2_PolicyQueue(pWork, &Child);
        else if ( s->pCommand && !strcmp(s->pCommand, "imc") )
            Result = Pdr2_PolicyInterpolate(pWork, &Child, pFirst ? NULL : pGia);
        else if ( s->pCommand && !strcmp(s->pCommand, "input-latches") )
            Result = Pdr2_ManSolveInputLatches(pWork, vInit, &Child);
        else if ( s->pCommand && !strcmp(s->pCommand, "mutex") )
            Result = Pdr2_ManSolveMutex(pWork, vInit, &Child, atoi(Gip_OptionGet("PDR2_MUTEX_MIN")));
        else if ( s->pCommand && !strcmp(s->pCommand, "comb-safe") )
            Result = Pdr2_ManCombSafe(pWork, &Child, StageStop, pWork, vInit);
        else if ( s->pCommand && !strcmp(s->pCommand, "comb-projection") )
            Result = Pdr2_ManProjectedComb(pWork, vInit, &Child, StageStop, atoi(Gip_OptionGet("PDR2_PROJECT")));
        else if ( s->pCommand && !strcmp(s->pCommand, "gates") )
            Result = Pdr2_ManSolveGla(pWork, vInit, &Child, atoi(Gip_OptionGet("PDR2_GATE_LAYERS")));
        else if ( s->pCommand && !strcmp(s->pCommand, "sample") )
            Result = Pdr2_ManSampleProperty(pWork, vInit, &Child, atoi(Gip_OptionGet("PDR2_SAMPLE")));
        else if ( s->pCommand && !strcmp(s->pCommand, "tail") )
            Result = Pdr2_ManSolveTail(pWork, vInit, &Child, atoi(Gip_OptionGet("PDR2_TAIL_DEPTH")),
                                       fAmpdr && !pPars->fVerifyComplete);
        else if ( s->pCommand && !strcmp(s->pCommand, "window") )
            Result = Pdr2_ManWindowBmc(pWork, vInit, &Child, Budget, atoi(Gip_OptionGet("PDR2_WINDOW")));
        else if ( s->pCommand && !strcmp(s->pCommand, "input-probe") ) Result = Pdr2_PolicyInputWitness(pWork, vInit, &Child);
        else Result = s->pCommand ? Pdr2_PolicySimulate(pWork, vInit, &Child) : Pdr2_ManSolveInit(pWork, vInit, &Child);
        pPars->iFrame = Child.iFrame;
        pPars->nPhasesRun += Child.nPhasesRun; pPars->nRestartsRun += Child.nRestartsRun;
        pPars->fBmcDecided = Child.fBmcDecided;
        if ( Result == 0 )
        {
            if ( Pdr2_PolicyCheckCex(pAig, vInit, pWork->pSeqModel, Mode != 0) )
            {
                Abc_Cex_t * pCex = pWork->pSeqModel;
                pWork->pSeqModel = NULL;
                Abc_CexFreeP( &pAig->pSeqModel );
                pAig->pSeqModel = pCex;
                pPars->iFrame = pCex->iFrame;
            }
            else
            {
                Abc_CexFreeP( &pWork->pSeqModel );
                Abc_Print( 1, "Internal error: structural policy counterexample failed verification.\n" );
                Result = -1;
            }
        }
        Aig_ManStop(pWork);
        Gip_OptionsPop(&Options);
        if ( pPars->fVerbose )
            Abc_Print(1, "POLICY_STAGE_DONE %s seconds=%.3f result=%d\n", s->pName,
                      (double)(Abc_Clock() - StageStart) / CLOCKS_PER_SEC, Result);
        if ( Result != -1 || fChecked ) break;
    }
    if ( pPars->fVerbose )
        Abc_Print(1, "Native structural policy total wall seconds = %.3f\n", (double)(Abc_Clock() - Start) / CLOCKS_PER_SEC);
    if ( Result == -1 && Deadline && Deadline - Abc_Clock() < 11 * CLOCKS_PER_SEC / 10 &&
         !pPars->fSilent && (!fAmpdr || pPars->fVerbose) )
        Abc_Print(1, "Reached structural policy time limit (%d seconds).\n", pPars->nTimeOut);
    if ( pFirst ) Aig_ManStop(pFirst);
    ABC_FREE(p);
    return fChecked && !fTried ? -2 : Result;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
