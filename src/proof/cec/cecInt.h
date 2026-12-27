/**CFile****************************************************************

  FileName    [cecInt.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Combinational equivalence checking.]

  Synopsis    [External declarations.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: cecInt.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
 
#ifndef ABC__aig__cec__cecInt_h
#define ABC__aig__cec__cecInt_h


////////////////////////////////////////////////////////////////////////
///                          INCLUDES                                ///
////////////////////////////////////////////////////////////////////////

#include "sat/bsat/satSolver.h"
#include "sat/glucose2/AbcGlucose2.h"
#include "misc/bar/bar.h"
#include "aig/gia/gia.h"
#include "cec.h"

////////////////////////////////////////////////////////////////////////
///                         PARAMETERS                               ///
////////////////////////////////////////////////////////////////////////



ABC_NAMESPACE_HEADER_START


////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

// simulation pattern manager
typedef struct Cec_ManPat_t_ Cec_ManPat_t;
struct Cec_ManPat_t_
{
    Vec_Int_t *      vPattern1;      // pattern in terms of primary inputs
    Vec_Int_t *      vPattern2;      // pattern in terms of primary inputs
    Vec_Str_t *      vStorage;       // storage for compressed patterns
    int              iStart;         // position in the array where recent patterns begin
    int              nPats;          // total number of recent patterns
    int              nPatsAll;       // total number of all patterns
    int              nPatLits;       // total number of literals in recent patterns
    int              nPatLitsAll;    // total number of literals in all patterns
    int              nPatLitsMin;    // total number of literals in minimized recent patterns
    int              nPatLitsMinAll; // total number of literals in minimized all patterns
    int              nSeries;        // simulation series
    abctime          TimeToStop;     // optional deadline for a timed miter
    int              fVerbose;       // verbose stats
    // runtime statistics
    abctime          timeFind;       // detecting the pattern  
    abctime          timeShrink;     // minimizing the pattern
    abctime          timeVerify;     // verifying the result of minimisation
    abctime          timeSort;       // sorting literals 
    abctime          timePack;       // packing into sim info structures 
    abctime          timeTotal;      // total runtime  
    abctime          timeTotalSave;  // total runtime for saving  
};

// SAT solving manager
typedef struct Cec_ManSat_t_ Cec_ManSat_t;
struct Cec_ManSat_t_
{
    // parameters
    Cec_ParSat_t *   pPars;          
    // AIGs used in the package
    Gia_Man_t *      pAig;           // the AIG whose outputs are considered
    Vec_Int_t *      vStatus;        // status for each output
    // SAT solving
    sat_solver *     pSat;           // recyclable SAT solver (MiniSAT)
    bmcg2_sat_solver*pSat2;          // recyclable SAT solver (Glucose)
    int              nSatVars;       // the counter of SAT variables
    int *            pSatVars;       // mapping of each node into its SAT var
    Vec_Ptr_t *      vUsedNodes;     // nodes whose SAT vars are assigned
    int              nRecycles;      // the number of times SAT solver was recycled
    int              nCallsSince;    // the number of calls since the last recycle
    Vec_Ptr_t *      vFanins;        // fanins of the CNF node
    unsigned char *  pSuperMarks;    // visited polarities of each supergate node
    Vec_Int_t        vSuperStack;    // DFS stack of literals
    // counter-examples
    Vec_Int_t *      vCex;           // the latest counter-example
    Vec_Int_t *      vVisits;        // temporary array for visited nodes  
    // SAT calls statistics
    int              nSatUnsat;      // the number of proofs
    int              nSatSat;        // the number of failure
    int              nSatUndec;      // the number of timeouts
    int              nSatTotal;      // the number of calls
    int              nCexLits;
    // conflicts
    int              nConfUnsat;     // conflicts in unsat problems
    int              nConfSat;       // conflicts in sat problems
    int              nConfUndec;     // conflicts in undec problems
    // runtime stats
    int              timeSatUnsat;   // unsat
    int              timeSatSat;     // sat
    int              timeSatUndec;   // undecided
    int              timeTotal;      // total runtime
};

// combinational simulation manager
typedef struct Cec_ManSim_t_ Cec_ManSim_t;
struct Cec_ManSim_t_
{
    // parameters
    Gia_Man_t *      pAig;           // the AIG to be used for simulation
    Cec_ParSim_t *   pPars;          // simulation parameters 
    Cec_ParLimit_t * pLimits;        // optional limits for simulation rounds
    int              nWords;         // the number of simulation words
    // recycable memory
    int *            pSimInfo;       // simulation information offsets
    unsigned *       pMems;          // allocated simulaton memory
    int              nWordsAlloc;    // the number of allocated entries
    int              nMems;          // the number of used entries  
    int              nMemsMax;       // the max number of used entries 
    int              MemFree;        // next free entry
    int              nWordsOld;      // the number of simulation words after previous relink
    // internal simulation info
    Vec_Ptr_t *      vCiSimInfo;     // CI simulation info  
    Vec_Ptr_t *      vCoSimInfo;     // CO simulation info  
    // counter examples
    void **          pCexes;         // counter-examples for each output
    int              iOut;           // first failed output
    int              nOuts;          // the number of failed outputs
    Abc_Cex_t *      pCexComb;       // counter-example for the first failed output
    Abc_Cex_t *      pBestState;     // the state that led to most of the refinements
    // scoring simulation patterns
    int *            pScores;        // counters of refinement for each pattern
    // temporaries
    Vec_Int_t *      vClassOld;      // old class numbers
    Vec_Int_t *      vClassNew;      // new class numbers
    Vec_Int_t *      vClassTemp;     // temporary storage
    Vec_Int_t *      vRefinedC;      // refined const reprs
};

// combinational simulation manager
typedef struct Cec_ManFra_t_ Cec_ManFra_t;
struct Cec_ManFra_t_
{
    // parameters
    Gia_Man_t *      pAig;           // the AIG to be used for simulation
    Cec_ParFra_t *   pPars;          // SAT sweeping parameters
    // simulation patterns
    Vec_Int_t *      vXorNodes;      // nodes used in speculative reduction
    int              nAllProved;     // total number of proved nodes
    int              nAllDisproved;  // total number of disproved nodes
    int              nAllFailed;     // total number of failed nodes
    int              nAllProvedS;    // total number of proved nodes
    int              nAllDisprovedS; // total number of disproved nodes
    int              nAllFailedS;    // total number of failed nodes
    // runtime stats
    abctime          timeSim;        // unsat
    abctime          timePat;        // unsat
    abctime          timeSat;        // sat
    abctime          timeTotal;      // total runtime
};

// incremental active-list manager for &scorr -i
typedef struct Cec_IncrMgr_t_ Cec_IncrMgr_t;
struct Cec_IncrMgr_t_
{
    Gia_Man_t *  pAig;            // host AIG (immutable across iterations)
    int          nFrames;         // unrolling depth used by the SRM builder
    int          nObjs;           // cached Gia_ManObjNum(pAig)
    Vec_Int_t *  vReprPrev;       // snapshot of pReprs from previous round
    Vec_Int_t *  vNextPrev;       // snapshot of pNexts from previous round
    Vec_Int_t *  vSeeds;          // repr-change TFO seeds
    Vec_Int_t *  vTfoNodes;       // ids currently in TFO (for fast clearing)
    int *        pTfoMark;        // dense mark array, size = nObjs
    Vec_Int_t *  vAliasHeads;     // repr -> first member using it in the SRM
    Vec_Int_t *  vAliasNext;      // next member with the same representative
    Vec_Int_t *  vBfsCur;         // BFS frontier for current frame
    Vec_Int_t *  vBfsNext;        // BFS frontier carried to next frame
    int          fOwnsFanout;     // 1 if we built static fanout (must free)
};

typedef enum Cec_IncrEmitMode_t_
{
    CEC_EMIT_ALL,
    CEC_EMIT_ACTIVE,
    CEC_EMIT_SKIPPED
} Cec_IncrEmitMode_t;

// Persistent event-driven simulation manager for &scorr -I.
// Packed input patterns and host-AIG values survive across CEX batches.  A
// batch records only the input words it changes; real value deltas propagate
// through the frame-aware fanout graph and dirty classes are fully regrouped.
//
// Keying uses key = frame*nObjs + objId.  pVal layout:
//   pVal[(frame * nObjs + objId) * nWords + w]
typedef struct Cec_SeedSim_t_ Cec_SeedSim_t;
struct Cec_SeedSim_t_
{
    Gia_Man_t *  pAig;            // host AIG (immutable across iterations)
    int          nFrames;         // total unrolling depth used by resim
    int          iSeedFrame;       // frame where SAT proved the endpoint pair
    int          nObjs;           // cached Gia_ManObjNum(pAig)
    int          nPis;            // cached Gia_ManPiNum(pAig)
    int          nRegs;           // cached Gia_ManRegNum(pAig)
    int          nWords;          // sim words per key (= pSim->pPars->nWords)
    int          nPhaseWords;     // bitset words per frame for persistent phase anchors
    int          fInitialized;     // persistent inputs/values have a refined baseline
    // Dense persistent value storage.
    unsigned *   pVal;            // size = (size_t)nFrames * nObjs * nWords
    unsigned *   pPhase;          // size = (size_t)nFrames * nPhaseWords
    unsigned *   pActiveMask;     // all packed simulation lanes except phase bit 0
    unsigned *   pCexMask;        // packed real-CEX lanes used for diagnosis coverage
    unsigned *   pRefineMask;     // non-owning mask selected for current regrouping phase
    unsigned *   pFoundMask;      // CEX lanes explained by a real host-AIG split
    unsigned *   pDiffMask;       // nWords scratch for signature differences
    unsigned *   pTempMask;       // nWords scratch
    // Dense per-key state.
    int *        pMark;           // split-TFO visited stamp, size = nFrames * nObjs
    int *        pSpecMark;       // sparse speculative-mask record index plus one
    int *        pDiagMark;       // sparse diagnosis record index plus one
    int *        pSplitMark;      // real-split worklist stamp
    int *        pProcessMark;    // split-TFO key already refined stamp
    int *        pEvalMark;       // current-input value version stamp
    int          nMarkVersion;
    int          nSplitVersion;
    int          nProcessVersion;
    int          nEvalVersion;
    int          nSpecKeys;       // unrolled keys visited by speculative diagnosis
    int          nEvalKeys;       // keys evaluated from current inputs this batch
    Vec_Int_t *  vDiagPairs;      // failed host pairs as triples (obj0, obj1, bit)
    Vec_Int_t *  vSpecKeys;       // sparse speculative-TFI keys
    Vec_Int_t *  vSpecMasks;      // flat [spec record][word] lane masks
    Vec_Int_t *  vDiagKeys;       // sparse speculative assumptions/failed endpoints
    Vec_Int_t *  vDiagRoots;      // original class root for each diagnosis record
    Vec_Int_t *  vDiagMasks;      // flat [diagnosis record][word] lane masks
    Vec_Int_t *  vSplitKeys;      // nodes in classes actually split by current CEX
    Vec_Int_t *  vDirtyKeys;      // keys reached by split-driven TFO
    Vec_Int_t *  vWaveKeys;       // newly reached TFO keys awaiting refinement
    Vec_Int_t *  vQueue;          // split-TFO BFS frontier
    Vec_Ptr_t *  vSimInfo;        // reusable full-simulation CI storage
    Vec_Ptr_t *  vBatchInfo;      // non-owning current packed CEX input vectors
    // Persistent CEX packing and event propagation.
    unsigned *   pPackPres;       // sparse-cleared assignment-presence words
    int *        pInputUndoMark;  // input word already journaled this batch
    int *        pInputVarMark;   // input vector already queued this batch
    int          nInputUndoVersion;
    int          nInputVarVersion;
    Vec_Int_t *  vPackTouched;    // flat input words to clear after packing
    Vec_Int_t *  vInputUndo;      // pairs (flat input word, old value)
    Vec_Int_t *  vChangedInputs;  // input vector indices changed by this batch
    Vec_Int_t *  vValueUndo;      // triples (key, word, old value)
    Vec_Int_t *  vChangedValues;  // keys whose persistent value really changed
    unsigned *   pEventWords;     // sparse queued-word masks, indexed by key
    int          nEventMaskWords; // words needed to represent nWords bits
    int          nEventPops;      // evaluated node-word operations
    int          nEventEdges;     // traversed fanout word-edges
    // Frame-aware class-cone filter.  When enabled, event propagation only
    // visits keys in the true TFI of current class/constant candidates.
    unsigned *   pCone;           // bitset indexed by key = frame*nObjs+objId
    int          nConeWords;      // bitset words for pCone
    int          nConeKeys;       // marked keys in the current cone
    int          fUseCone;        // 1 after pCone was built for this resim call
    Vec_Int_t *  vConeQueue;      // newly marked keys used to class-close pCone
    int *        pConeClose;      // (frame,root) stamp: class already closed this build
    int          nConeCloseVer;   // version for pConeClose
    int          fVerify;         // (-V) check maintained values vs full sweep each batch
    int *        pReprPre;        // (-V) class-repr snapshot captured before a batch
    int *        pNextPre;        // (-V) class-next snapshot captured before a batch
    int          nFallbackStreak; // persists across resimulation calls
    int          nFallbackCooldown; // batches bypassed before next event probe
    int          nAdaptLocal;     // decaying window: recent successful event batches
    int          nAdaptFail;      // decaying window: recent event batches that fell back
    int          nAdaptTrips;     // per-call adaptive cooldown activations
    // Class-refinement scratch.
    int *        pRootMark;       // per-objId "root already queued" stamp
    int          nRootVersion;
    Vec_Int_t *  vDirtyRoots;
    Vec_Int_t *  vConstRefined;
    Vec_Int_t *  vClassAll;
    Vec_Int_t *  vClassOld;
    Vec_Int_t *  vClassNew;
    // Sparse undo journal for diagnosis-time class refinement.
    int *        pTxnMark;        // object already saved in the current transaction
    int          nTxnVersion;
    int          fTxnActive;
    Vec_Int_t *  vTxnObjs;
    Vec_Int_t *  vTxnReprs;
    Vec_Int_t *  vTxnNexts;
    unsigned *   pPhase0;         // nWords of 0 (phase-0 vector, used by refine)
    unsigned *   pPhase1;         // nWords of ~0 (phase-1 vector)
    int          fOwnsFanout;     // 1 if we built static fanout (must free)
    // Per-call work state used by bounded fallback and adaptive control.
    int          nBatchLocal;     // rounds handled by local TFO sim
    int          nBatchFull;      // rounds that fell back to full sweep
    int          nBatchTrunc;     // local rounds that stopped optional TFO expansion
    int          nBatchRollback;  // diagnosis transactions rolled back before full sweep
    int          nRollbackObjs;   // class entries restored by transaction rollback
    int          nCoverageMiss;   // packed CEX lanes unexplained by local diagnosis
    int          nFallbackPre;    // fallback before diagnosis mutates classes
    int          nFallbackProcess; // fallback because diagnosis evaluation exceeded budget
    int          nFallbackCoverage; // fallback because diagnosis did not explain all CEX lanes
    int          nFallbackCex;    // cheap rejection of oversized packed CEX batches
    int          nFallbackBypass; // batches sent directly to full after repeated fallback
    int          nTruncCone;      // local TFO stopped while growing the structural cone
    int          nTruncEval;      // local TFO stopped while evaluating/refining the cone
    int          nBatchCex;       // total real CEX records across packed batches
    int          nBatchCexMax;    // largest real-CEX count in one packed batch
    int          nDeferredSplits; // TFO-created splits not re-enqueued in fixed-frontier mode
    int          nMaxDirty;       // largest TFO/evaluated closure across this call
    int          nEventLocal;     // batches completed by value-delta propagation
    int          nEventFallback;  // batches whose event budget was exceeded
    int          nEventPopsMax;   // largest number of evaluated event nodes
    int          nEventEdgesMax;  // largest number of traversed fanout edges
    int          nEventInputVarsMax;  // largest changed-CI count in one batch
    int          nEventInputWordsMax; // largest changed-CI-word count in one batch
    int          nEventFallbackWork;  // structural word-operation budget exceeded
    int          nEventFallbackTime;  // adaptive elapsed-time budget exceeded
    // Fine-grained -w timings for the incremental batch path.
    abctime      tTry;
    abctime      tTryLocal;
    abctime      tTryFallback;
    abctime      tDiagShape;
    abctime      tDiagCollect;
    abctime      tDiagEval;
    abctime      tDiagSim;
    abctime      tTfoBuild;
    abctime      tTfoSim;
    abctime      tTxn;
    abctime      tEventLoad;
    abctime      tEventProp;
    abctime      tEventRefine;
    abctime      tEventRollback;
    abctime      tEventInit;
};

// Dynamic SRM construction manager for &scorr -D.  It keeps the speculative SRM
// core used by SAT; counterexample resimulation is selected independently by
// -I and otherwise uses the original host-AIG path.
typedef struct Cec_DynSrm_t_ Cec_DynSrm_t;

// Recursive diagnosis has a much higher constant factor than a linear sweep.
// Reject wide speculative and complete-class evaluation cones before mutation.
#define CEC_SEEDSIM_DIAG_FRAC_NUM 1
#define CEC_SEEDSIM_DIAG_FRAC_DEN 20
// Detailed lane-aware diagnosis is required for correctness, but should still
// fall back before recursive work approaches the cost of a full linear sweep.
#define CEC_SEEDSIM_HARD_FRAC_NUM 1
#define CEC_SEEDSIM_HARD_FRAC_DEN 10
// Split-driven TFO refinement is optional.  Stop it without a full fallback
// when its structural or demand-evaluation closure exceeds this budget.
#define CEC_SEEDSIM_TFO_FRAC_NUM 1
#define CEC_SEEDSIM_TFO_FRAC_DEN 20
// Diagnosis cost grows with the number of CEX records, even when many records
// share the same packed bit lane.  Reject unusually dense batches cheaply.
#define CEC_SEEDSIM_CEX_LANE_FACTOR 8
// Consecutive wide cones use bounded exponential backoff.  A successful local
// batch clears both the streak and cooldown immediately.
#define CEC_SEEDSIM_MAX_FALLBACK_BACKOFF 7
// Adaptive event-resim circuit breaker.  Logs showed good cases are strongly
// local-heavy (400k: 161/0, fermat: 451/6) while bad cases are fallback-heavy
// (RAV: 122/1335).  Use a small decaying window to probe again after cooldown
// without repeatedly paying the failed event propagation cost.
#define CEC_SEEDSIM_ADAPT_WINDOW 16
#define CEC_SEEDSIM_ADAPT_MIN_SAMPLES 8
#define CEC_SEEDSIM_ADAPT_FAIL_MUL 2
#define CEC_SEEDSIM_ADAPT_FAIL_EXTRA 4
#define CEC_SEEDSIM_ADAPT_MAX_COOLDOWN 31
#define CEC_EVENT_NODE_WORD_FRAC_NUM 1
#define CEC_EVENT_NODE_WORD_FRAC_DEN 10
#define CEC_EVENT_EDGE_WORD_FRAC_NUM 1
#define CEC_EVENT_EDGE_WORD_FRAC_DEN 5
// Up-front density gate for the event path.  When a batch's changed-CI seed
// exceeds this fraction of all unrolled inputs, its dirty closure approaches a
// full sweep and bit-parallel full resim wins; reject the batch before doing
// any propagation work that a mid-flight budget abort would otherwise discard.
#define CEC_EVENT_INPUT_FRAC_NUM 1
#define CEC_EVENT_INPUT_FRAC_DEN 8
#define CEC_SEEDSIM_RESULT_FULL       0
#define CEC_SEEDSIM_RESULT_LOCAL      1
#define CEC_SEEDSIM_RESULT_FULL_WIDE -1

////////////////////////////////////////////////////////////////////////
///                      MACRO DEFINITIONS                           ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

/*=== cecCorr.c ============================================================*/
extern void                 Cec_ManLSCorrespondenceBmc( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int nPrefs );
extern void                 Cec_ManRefinedClassPrintStats( Gia_Man_t * p, Vec_Str_t * vStatus, int iIter, abctime Time );
/*=== cecCorr2.c ===========================================================*/
extern int                  Gia_ManCorr2SpecReal( Gia_Man_t * pNew, Gia_Man_t * p, Gia_Obj_t * pObj, int f, int nPrefix );
extern void                 Gia_ManCorr2SpecReduce_rec( Gia_Man_t * pNew, Gia_Man_t * p, Gia_Obj_t * pObj, int f, int nPrefix );
extern Gia_Man_t *          Gia_ManCorr2SpecReduce( Gia_Man_t * p, int nFrames, int fScorr, Vec_Int_t ** pvOutputs, int fRings, Vec_Int_t ** pvOutLits );
extern void                 Cec_ManStartSimInfo( Vec_Ptr_t * vInfo, int nFlops );
extern Vec_Int_t *          Gia_ManCorrCreateRemapping( Gia_Man_t * p );
extern void                 Gia_ManCorrPerformRemapping( Vec_Int_t * vPairs, Vec_Ptr_t * vInfo );
extern int                  Cec_ManLoadCounterExamples( Vec_Ptr_t * vInfo, Vec_Int_t * vCexStore, int iStart );
extern int                  Gia_ManCorrSpecReal( Gia_Man_t * pNew, Gia_Man_t * p, Gia_Obj_t * pObj, int f, int nPrefix );
extern void                 Gia_ManCorrSpecReduce_rec( Gia_Man_t * pNew, Gia_Man_t * p, Gia_Obj_t * pObj, int f, int nPrefix );
extern Gia_Man_t *          Gia_ManCorrSpecReduce( Gia_Man_t * p, int nFrames, int fScorr, Vec_Int_t ** pvOutputs, int fRings, Vec_Int_t ** pvOutLits );
/* &scorr per-proof profiling counters: defined in cecCorr.c, written by the    */
/* SAT/CSAT miter solvers, reset+read by the &scorr loop. All times in ns.      */
extern ABC_THREAD_LOCAL int                  Cec_ScorrProfOn;     // master enable (gates all profiling work)
extern ABC_THREAD_LOCAL int                  Cec_ScorrProfCalls;  // # of per-PO solve calls in the last miter
extern ABC_THREAD_LOCAL abctime              Cec_ScorrProfSetup;  // solver alloc + AIG prep before the PO loop
extern ABC_THREAD_LOCAL abctime              Cec_ScorrProfSolve;  // summed over every per-PO solve call
extern ABC_THREAD_LOCAL abctime              Cec_ScorrProfMax;    // slowest single per-PO solve call
extern ABC_THREAD_LOCAL ABC_INT64_T          Cec_ScorrConfLimit;  // total conflict cap for this call
extern ABC_THREAD_LOCAL ABC_INT64_T          Cec_ScorrConfUsed;   // exact conflicts/backtracks consumed by that call
extern ABC_THREAD_LOCAL int                  Cec_ScorrConfStop;   // the total conflict cap has been reached
//=== cecCorr3.c ============================================================
typedef struct Cec_CorStats_t_ Cec_CorStats_t;
struct Cec_CorStats_t_
{
    int              nAvailable;     // peak number of indexed hypotheses
    ABC_INT64_T      nSelected;      // hypotheses selected across all queries
    ABC_INT64_T      nUsed;          // side assumptions in final UNSAT cores
    ABC_INT64_T      nConditional;   // proofs using one or more assumptions
    ABC_INT64_T      nSplits;        // representative changes
    int              nUnknown;       // inconclusive SAT calls
    int              nBatches;       // packed counterexample batches
    word             nSolves[3];     // actual UNSAT, unknown and SAT calls including probes
};
// Optional per-call controls. Candidate bits use the original GIA IDs.
// A step split reports the frame relative to the target (zero) and the
// phase-normalized differences at the target and the following frame.
typedef struct Cec_CorHooks_t_ Cec_CorHooks_t;
struct Cec_CorHooks_t_
{
    Vec_Bit_t *      vCandidates;
    void *           pData;
    int              (*pQuery)( void * );  // return zero to cancel before a new proof request
    void             (*pStepSplit)( void *, int Head, int Id, int Offset, word Diff, word NextDiff );
    int              fStopped;       // output: the query callback stopped the proof
};
extern int                  Cec_ManCorProve( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int nSides, Cec_CorStats_t * pStats, Cec_CorHooks_t * pHooks );
extern Gia_Man_t *          Cec_ManLSCorrespondenceShared( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int nSides );
//=== cecCorr4.c ============================================================
// The scorr4 backend shares the persistent unroller and refinement engine.
typedef struct Cec4_Sat_t_ Cec4_Sat_t;
extern Cec4_Sat_t *          Cec4_SatStart( int nSides, int nConfs );
extern void                 Cec4_SatStop( Cec4_Sat_t * p );
extern void                 Cec4_SatPrepare( Cec4_Sat_t * p, Gia_Man_t * pCore, Vec_Int_t * vSides, int Care, void * pData, int (*pBuild)(void *, int) );
extern Vec_Int_t *          Cec4_SatSelect( Cec4_Sat_t * p, int Lit );
extern int                  Cec4_SatRefine( Cec4_Sat_t * p );
extern int                  Cec4_SatSolve( Cec4_Sat_t * p, Vec_Int_t * vModel, int nSpent );
extern int                  Cec4_SatProven( Cec4_Sat_t * p, int Lit );
extern int                  Cec4_SatConflicts( Cec4_Sat_t * p );
extern int                  Cec4_SatConditional( Cec4_Sat_t * p );
extern void                 Cec4_SatDependencies( Cec4_Sat_t * p, Vec_Int_t * vDeps );
extern int                  Cec4_Check( Gia_Man_t * pAig, Cec_ParCor_t * pPars );
extern void                 Cec4_SatPrint( Cec4_Sat_t * p );
extern void                 Cec4_SatCollect( Cec4_Sat_t * p, Cec_CorStats_t * pStats );
/*=== cecCorrCert.c =========================================================*/
extern int                  Cec_ManCorrKissatCertify( Gia_Man_t * pSrm, Vec_Int_t * vOutputs, Vec_Int_t ** pvCexStore, Vec_Str_t ** pvStatus, int * piOut, int fVerbose );
/*=== cecCorrIncr.c ============================================================*/
extern Cec_IncrMgr_t *      Cec_IncrMgrAlloc( Gia_Man_t * pAig, int nFrames );
extern void                 Cec_IncrMgrFree( Cec_IncrMgr_t * p );
extern void                 Cec_IncrMgrSnapshotClasses( Cec_IncrMgr_t * p );
extern int                  Cec_IncrMgrComputeSeeds( Cec_IncrMgr_t * p );
extern int                  Cec_IncrMgrCountNextChanges( Cec_IncrMgr_t * p );
extern int                  Cec_IncrMgrRingEdgeChanged( Cec_IncrMgr_t * p, int iPrev, int iObj );
extern void                 Cec_IncrMgrCountActivePairs( Cec_IncrMgr_t * p, int fRings, int * pTfoMark, int * pnTotal, int * pnActive );
extern void                 Cec_IncrMgrComputeTfo( Cec_IncrMgr_t * p );
extern Gia_Man_t *          Gia_ManCorrSpecReduce_Emit( Gia_Man_t * p, int nFrames, int fScorr, Vec_Int_t ** pvOutputs, int fRings, int * pTfoMark, Cec_IncrMgr_t * pIncr, Cec_IncrEmitMode_t Mode, Vec_Int_t ** pvOutLits );
extern Gia_Man_t *          Gia_ManCorrSpecReduceInit_Active( Gia_Man_t * p, int nFrames, int nPrefix, int fScorr, Vec_Int_t ** pvOutputs, int * pTfoMark );
/*=== cecCorrDyn.c ============================================================*/
extern Cec_DynSrm_t *       Cec_DynSrmAlloc( Gia_Man_t * pAig, Cec_IncrMgr_t * pIncr, int fUseAdaptive );
extern void                 Cec_DynSrmSetParams( Cec_DynSrm_t * p, Cec_ParCor_t * pPars );
extern void                 Cec_DynSrmForceRebuild( Cec_DynSrm_t * p, int fIncrFallback );
extern void                 Cec_DynSrmFree( Cec_DynSrm_t * p );
extern void                 Cec_DynSrmPrintStats( Cec_DynSrm_t * p );
extern void                 Cec_DynSrmRecordSolveStats( Cec_DynSrm_t * p, int nCalls, int nReal, int nTriv, int nFail, abctime tSat );
extern void                 Cec_DynSrmCountActivePairs( Cec_DynSrm_t * p, int fRings, int * pTfoMark, int * pnTotal, int * pnActive );
extern Gia_Man_t *          Cec_DynSrmBuild( Cec_DynSrm_t * p, int nFrames, int fScorr, Vec_Int_t ** pvOutputs, int fRings, int * pTfoMask, Cec_IncrEmitMode_t Mode );
extern void                 Cec_DynSrmBuildCore( Cec_DynSrm_t * p, int nFrames, int fScorr, Vec_Int_t ** pvOutputs, int fRings, int * pTfoMask, Cec_IncrEmitMode_t Mode );
extern Gia_Man_t *          Cec_DynSrmBuildInit( Cec_DynSrm_t * p, int nFrames, int nPrefix, int fScorr, Vec_Int_t ** pvOutputs, int * pTfoMask, Cec_IncrEmitMode_t Mode );
extern void                 Cec_DynSrmBuildCoreInit( Cec_DynSrm_t * p, int nFrames, int nPrefix, int fScorr, Vec_Int_t ** pvOutputs, int * pTfoMask, Cec_IncrEmitMode_t Mode );
extern Vec_Int_t *          Cec_DynSrmOutLits( Cec_DynSrm_t * p );
extern Vec_Int_t *          Cec_DynSrmSolve( Cec_DynSrm_t * p, int nConfs, Vec_Str_t ** pvStatus, int fUseTas );
extern Vec_Int_t *          Cec_DynSrmSolveBmcAdaptive( Cec_DynSrm_t * p, int nConfs, Vec_Str_t ** pvStatus, int fUseTas );
extern void                 Cec_DynSrmPrintBmcSolverStats( Cec_DynSrm_t * p );
/*=== cecCorrIncrSim.c ============================================================*/
extern Cec_SeedSim_t *      Cec_SeedSimAlloc( Gia_Man_t * pAig, int nFrames, int iSeedFrame, int nWords );
extern void                 Cec_SeedSimFree( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimTryBatch( Cec_SeedSim_t * p, Cec_ManSim_t * pSim, Vec_Ptr_t * vSimInfo, Vec_Int_t * vOutputs, Vec_Int_t * vOutBits, int nFrames );
extern void                 Cec_SeedSimSaveFrameInputs( Cec_SeedSim_t * p, Vec_Ptr_t * vInfoCis, int Frame );
extern void                 Cec_SeedSimSaveFrameOutputs( Cec_SeedSim_t * p, Vec_Ptr_t * vInfoCos, int Frame );
extern void                 Cec_SeedSimFinishFull( Cec_SeedSim_t * p );
extern void                 Cec_SeedSimBeginCall( Cec_SeedSim_t * p );
extern void                 Cec_SeedSimBypassBatch( Cec_SeedSim_t * p, int nCex );
extern void                 Cec_SeedSimEnsurePersistent( Cec_SeedSim_t * p, Cec_ManSim_t * pSim );
extern void                 Cec_SeedSimBuildClassCone( Cec_SeedSim_t * p, Vec_Int_t * vOutputs );
extern int                  Cec_SeedSimVerifyValues( Cec_SeedSim_t * p );
extern void                 Cec_SeedSimVerifySnapshot( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimVerifyRefine( Cec_SeedSim_t * p, Cec_ManSim_t * pSim, Vec_Ptr_t * vSimInfo, int nFrames );
extern int                  Cec_SeedSimLoadPersistentBatch( Cec_SeedSim_t * p, Vec_Int_t * vCexStore, int iStart, Vec_Int_t * vPairs, Vec_Int_t * vOutBits );
extern void                 Cec_SeedSimRestorePersistentInputs( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumLocal ( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFull  ( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumTrunc ( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumRollback( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumRollbackObjs( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumCoverageMiss( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFallbackPre( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFallbackProcess( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFallbackCoverage( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFallbackCex( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumFallbackBypass( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumTruncCone( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumTruncEval( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumBatchCex( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumBatchCexMax( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumDeferredSplits( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumDirty ( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumConeKeys( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumKeys  ( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTry( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTryLocal( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTryFallback( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeDiagShape( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeDiagCollect( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeDiagEval( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeDiagSim( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTfoBuild( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTfoSim( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeTxn( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventLocal( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventFallback( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventPopsMax( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventEdgesMax( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventInputVarsMax( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventInputWordsMax( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventFallbackWork( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumEventFallbackTime( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumAdaptLocal( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumAdaptFail( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumAdaptTrips( Cec_SeedSim_t * p );
extern int                  Cec_SeedSimNumAdaptCooldown( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeEventLoad( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeEventProp( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeEventRefine( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeEventRollback( Cec_SeedSim_t * p );
extern abctime              Cec_SeedSimTimeEventInit( Cec_SeedSim_t * p );
/*=== cecClass.c ============================================================*/
extern int                  Cec_ManSimClassRemoveOne( Cec_ManSim_t * p, int i );
extern int                  Cec_ManSimCompareEqual( unsigned * p0, unsigned * p1, int nWords );
extern int                  Cec_ManSimHashKey( unsigned * pSim, int nWords, int nTableSize );
extern int                  Cec_ManSimClassesPrepare( Cec_ManSim_t * p, int LevelMax );
extern int                  Cec_ManSimClassesRefine( Cec_ManSim_t * p );
extern int                  Cec_ManSimSimulateRound( Cec_ManSim_t * p, Vec_Ptr_t * vInfoCis, Vec_Ptr_t * vInfoCos );
extern int                  Cec_ManSimSimulateRoundSavePhase( Cec_ManSim_t * p, Vec_Ptr_t * vInfoCis, Vec_Ptr_t * vInfoCos, unsigned * pSave );
extern int                  Cec_ManSimRefineMappedFrame( Cec_ManSim_t * p, unsigned * pValues, Vec_Int_t * vLits, int iBase, int nWords );
/*=== cecCore.c =============================================================*/
extern Gia_Man_t *          Cec_ManSatSweepingInt( Gia_Man_t * pAig, Cec_ParFra_t * pPars, int fSilent, Cec_ParLimit_t * pReport );
/*=== cecIso.c ============================================================*/
extern int *                Cec_ManDetectIsomorphism( Gia_Man_t * p );
/*=== cecMan.c ============================================================*/
extern Cec_ManSat_t *       Cec_ManSatCreate( Gia_Man_t * pAig, Cec_ParSat_t * pPars );
extern void                 Cec_ManSatPrintStats( Cec_ManSat_t * p );
extern void                 Cec_ManSatStop( Cec_ManSat_t * p );
extern Cec_ManPat_t *       Cec_ManPatStart();
extern void                 Cec_ManPatPrintStats( Cec_ManPat_t * p );
extern void                 Cec_ManPatStop( Cec_ManPat_t * p );
extern Cec_ManSim_t *       Cec_ManSimStart( Gia_Man_t * pAig, Cec_ParSim_t *  pPars ); 
extern void                 Cec_ManSimStop( Cec_ManSim_t * p );  
extern int                  Cec_ManResimulateCounterExamples( Cec_ManSim_t * pSim, Vec_Int_t * vCexStore, int nFrames, Cec_SeedSim_t * pSeed, Vec_Int_t * vOutputs, Cec_ParCor_t * pCorPars, int fInduction );
extern Cec_ManFra_t *       Cec_ManFraStart( Gia_Man_t * pAig, Cec_ParFra_t *  pPars );  
extern void                 Cec_ManFraStop( Cec_ManFra_t * p );
/*=== cecPat.c ============================================================*/
extern void                 Cec_ManPatSavePattern( Cec_ManPat_t *  pPat, Cec_ManSat_t *  p, Gia_Obj_t * pObj );
extern void                 Cec_ManPatSavePatternCSat( Cec_ManPat_t * pMan, Vec_Int_t * vPat );
extern Vec_Ptr_t *          Cec_ManPatCollectPatterns( Cec_ManPat_t *  pMan, int nInputs, int nWords );
extern Vec_Ptr_t *          Cec_ManPatPackPatterns( Vec_Int_t * vCexStore, int nInputs, int nRegs, int nWordsInit );
/*=== cecSeq.c ============================================================*/
extern int                  Cec_ManSeqResimulate( Cec_ManSim_t * p, Vec_Ptr_t * vInfo );
extern int                  Cec_ManSeqResimulateSeed( Cec_ManSim_t * p, Vec_Ptr_t * vInfo, Cec_SeedSim_t * pSeed );
extern int                  Cec_ManSeqResimulateInfo( Gia_Man_t * pAig, Vec_Ptr_t * vSimInfo, Abc_Cex_t * pBestState, int fCheckMiter );
extern void                 Cec_ManSeqDeriveInfoInitRandom( Vec_Ptr_t * vInfo, Gia_Man_t * pAig, Abc_Cex_t * pCex );
extern int                  Cec_ManCountNonConstOutputs( Gia_Man_t * pAig );
extern int                  Cec_ManCheckNonTrivialCands( Gia_Man_t * pAig );
/*=== cecSolve.c ============================================================*/
extern void                 Cec_ManSatCollectSuper( Cec_ManSat_t * p, Gia_Obj_t * pRoot, int fUseMuxes );
extern int                  Cec_ObjSatVarValue( Cec_ManSat_t * p, Gia_Obj_t * pObj );
extern void                 Cec_ManSatSolve( Cec_ManPat_t * pPat, Gia_Man_t * pAig, Cec_ParSat_t * pPars, Vec_Int_t * vIdsOrig, Vec_Int_t * vMiterPairs, Vec_Int_t * vEquivPairs, int f0Proved );
extern void                 Cec_ManSatSolveCSat( Cec_ManPat_t * pPat, Gia_Man_t * pAig, Cec_ParSat_t * pPars );
extern Vec_Str_t *          Cec_ManSatSolveSeq( Vec_Ptr_t * vPatts, Gia_Man_t * pAig, Cec_ParSat_t * pPars, int nRegs, int * pnPats );
extern Vec_Int_t *          Cec_ManSatSolveMiter( Gia_Man_t * pAig, Cec_ParSat_t * pPars, Vec_Str_t ** pvStatus );
extern Vec_Int_t *          Cec_ManSatSolveMiterOutVals( Gia_Man_t * pAig, Cec_ParSat_t * pPars, Vec_Str_t ** pvStatus, Vec_Int_t * vOutLits, Vec_Int_t ** pvOutVals );
extern int                  Cec_ManSatCheckNode( Cec_ManSat_t * p, Gia_Obj_t * pObj );
extern int                  Cec_ManSatCheckNodeTwo( Cec_ManSat_t * p, Gia_Obj_t * pObj1, Gia_Obj_t * pObj2 );
extern void                 Cec_ManSavePattern( Cec_ManSat_t * p, Gia_Obj_t * pObj1, Gia_Obj_t * pObj2 );
extern Vec_Int_t *          Cec_ManSatReadCex( Cec_ManSat_t * p );
/*=== cecSolveG.c ============================================================*/
extern void                 CecG_ManSatSolve( Cec_ManPat_t * pPat, Gia_Man_t * pAig, Cec_ParSat_t * pPars, int f0Proved );
/*=== ceFraeep.c ============================================================*/
extern Gia_Man_t *          Cec_ManFraSpecReduction( Cec_ManFra_t * p );
extern int                  Cec_ManFraClassesUpdate( Cec_ManFra_t * p, Cec_ManSim_t * pSim, Cec_ManPat_t * pPat, Gia_Man_t * pNew );



ABC_NAMESPACE_HEADER_END



#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
