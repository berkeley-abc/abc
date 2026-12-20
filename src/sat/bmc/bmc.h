/**CFile****************************************************************

  FileName    [bmc.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [SAT-based bounded model checking.]

  Synopsis    [External declarations.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: bmc.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
 
#ifndef ABC___sat_bmc_BMC_h
#define ABC___sat_bmc_BMC_h


////////////////////////////////////////////////////////////////////////
///                          INCLUDES                                ///
////////////////////////////////////////////////////////////////////////

#include "aig/saig/saig.h"
#include "aig/gia/gia.h"

////////////////////////////////////////////////////////////////////////
///                         PARAMETERS                               ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_HEADER_START

//#define USE_NODE_ORDER 1

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////


// exact synthesis parameters

typedef struct Bmc_EsPar_t_ Bmc_EsPar_t;
struct Bmc_EsPar_t_
{
    int        nVars; 
    int        nNodes;
    int        nLutSize;
    int        nMajSupp;
    int        fMajority;
    int        fUseIncr;
    int        fOnlyAnd;
    int        fDynConstr;
    int        fDumpCnf;
    int        fGlucose;
    int        fCadical;
    int        fKissat;
    int        fCard;
    int        fOrderNodes;
    int        fEnumSols;
    int        fFewerVars;
    int        fQuadrEnc;
    int        fUniqFans;
    int        fLutCascade;
    int        fLutInFixed;
    int        fMinNodes;
    int        fUsePerm;
    int        RuntimeLim;
    int        nRandFuncs;
    int        nMintNum;
    int        Seed;
    int        n1HotAlgo;
    int        fDumpBlif;
    int        fGenTruths;
    int        fVerbose; 
    int        fSilent; 
    char *     pTtStr;
    char *     pSymStr;
    char *     pPermStr;
    char *     pGuide;
    int *      pPermFans;
    int *      pSolFans;
    Vec_Wrd_t* vTruths;
};

static inline void Bmc_EsParSetDefault( Bmc_EsPar_t * pPars )
{
    memset( pPars, 0, sizeof(Bmc_EsPar_t) );
    pPars->nVars       = 0; 
    pPars->nNodes      = 0; 
    pPars->nLutSize    = 2; 
    pPars->nMajSupp    = 0;
    pPars->fMajority   = 0; 
    pPars->fUseIncr    = 0;
    pPars->fOnlyAnd    = 0; 
    pPars->fDynConstr  = 0; 
    pPars->fDumpCnf    = 0; 
    pPars->fGlucose    = 0; 
    pPars->fOrderNodes = 0; 
    pPars->fEnumSols   = 0; 
    pPars->fFewerVars  = 0; 
    pPars->fQuadrEnc   = 0; 
    pPars->fUniqFans   = 0;
    pPars->fLutCascade = 0;
    pPars->RuntimeLim  = 0;
    pPars->n1HotAlgo   = 1;
    pPars->fVerbose    = 0; 
}


// unrolling manager 
typedef struct Unr_Man_t_ Unr_Man_t;

typedef struct Saig_ParBmc_t_ Saig_ParBmc_t;
struct Saig_ParBmc_t_
{
    int         nStart;         // starting timeframe
    int         nFramesMax;     // maximum number of timeframes 
    int         nConfLimit;     // maximum number of conflicts at a node
    int         nConfLimitJump; // maximum number of conflicts after jumping
    int         nFramesJump;    // the number of tiemframes to jump
    int         nTimeOut;       // approximate timeout in seconds
    int         nTimeOutGap;    // approximate timeout in seconds since the last change
    int         nTimeOutOne;    // timeout per output in multi-output solving
    int         nPisAbstract;   // the number of PIs to abstract
    int         fSolveAll;      // does not stop at the first SAT output
    int         fStoreCex;      // enable storing CEXes in the MO mode
    int         fUseBridge;     // use bridge interface
    int         fDropSatOuts;   // replace sat outputs by constant 0
    int         nFfToAddMax;    // max number of flops to add during CBA
    int         fSkipRand;      // skip random decisions
    int         fNoRestarts;    // disables periodic restarts
    int         fUseSatoko;     // enables using Satoko
    int         fUseGlucose;    // enables using Glucose 3.0
    int         fUseCadical;    // enables using CaDiCaL
    int         nLearnedStart;  // starting learned clause limit
    int         nLearnedDelta;  // delta of learned clause limit
    int         nLearnedPerce;  // ratio of learned clause limit
    int         fVerbose;       // verbose 
    int         fNotVerbose;    // skip line-by-line print-out 
    char *      pLogFileName;   // log file name
    int         fSilent;        // completely silent
    int         iFrame;         // explored up to this frame
    int         nFailOuts;      // the number of failed outputs
    int         nDropOuts;      // the number of dropped outputs
    abctime     timeLastSolved; // the time when the last output was solved
    int(*pFuncOnFail)(int,Abc_Cex_t*); // called for a failed output in MO mode
    int         RunId;          // BMC id in this run 
    int(*pFuncStop)(int);       // callback to terminate
    int(*pFuncProgress)(void *, int, unsigned); // progress/termination callback
    void *      pProgress;      // progress callback data
    abctime     timeCnfStop;    // fixed-depth unrolling deadline (-1 = use nTimeOut, 0 = unlimited)
};

 
typedef struct Bmc_AndPar_t_ Bmc_AndPar_t;
struct Bmc_AndPar_t_
{
    int         nStart;         // starting timeframe
    int         nFramesMax;     // maximum number of timeframes 
    int         nFramesAdd;     // the number of additional frames
    int         nConfLimit;     // maximum number of conflicts at a node
    int         nTimeOut;       // timeout in seconds
    int         nLutSize;       // LUT size for cut computation
    int         nProcs;         // the number of parallel solvers
    int         fLoadCnf;       // dynamic CNF loading
    int         fDumpFrames;    // dump unrolled timeframes
    int         fUseSynth;      // use synthesis
    int         fUseOldCnf;     // use old CNF construction
    int         fUseGlucose;    // use Glucose 3.0 as the default solver
    int         fUseEliminate;  // use variable elimination
    int         fVerbose;       // verbose 
    int         fVeryVerbose;   // very verbose 
    int         fNotVerbose;    // skip line-by-line print-out 
    int         iFrame;         // explored up to this frame
    int         nFailOuts;      // the number of failed outputs
    int         nDropOuts;      // the number of dropped outputs

    int(*pFuncProgress)(void *, int, unsigned); // progress/termination callback
    void *      pProgress;      // progress callback data
    void (*pFuncOnFrameDone)(int, int, int); // callback on each frame status (frame, po, statuss)
    struct Bmc_Shared_t_ * pShared; // optional proved prefix for the ordered portfolio worker
};
  
typedef struct Bmc_BCorePar_t_ Bmc_BCorePar_t;
typedef struct Bmc_Shared_t_ Bmc_Shared_t;
struct Bmc_Shared_t_
{
    // Exchange a proved prefix length and return the largest known prefix.
    // Every output in every frame of that prefix must be unreachable from reset.
    // Callers synchronize the context and share only models with the same trace semantics.
    int       (*pFuncFrames)(void *, int);
    void *      pData;
};
typedef struct Bmc_Stats_t_ Bmc_Stats_t;
struct Bmc_Stats_t_
{
    int         nFramesShared;
    int         fMemoryLimit;
    double      MemoryPeakMB;
};

typedef struct Bmc_GiaPar_t_ Bmc_GiaPar_t;
struct Bmc_GiaPar_t_
{
    int         nFramesMax;     // maximum frames to check (0 = unlimited)
    int         nTimeOut;       // wall-clock seconds (0 = unlimited)
    int         nConfLimit;     // conflicts per SAT query (0 = unlimited)
    int         nLutSize;       // cut size for incremental CNF mapping
    int         nMemoryLimit;   // estimated memory budget in MiB (0 = unlimited)
    int         fPhase;         // initial SAT variable polarity
    int         fVerbose;       // print completed frames and phase times
    int         fSilent;        // suppress the final result line
    abctime     TimeToStop;     // optional earlier absolute deadline
    int       (*pFuncStop)(void *);
    void *      pStopData;      // caller-owned cancellation context
    Bmc_Shared_t * pShared;     // optional trusted concrete prefix exchange
    int         nFramesDone;    // safe frames from frame 0, including shared prefixes
    int         nFramesShared;  // frames whose queries were skipped using the exchange
    int         iFrame;         // failing frame, or last fully checked frame
    int         nQueries;       // SAT queries issued
    int         fMemoryLimit;   // stopped at the memory or object limit
    abctime     timeUnroll;
    abctime     timeCnf;
    abctime     timeSat;
    abctime     timeTeardown;
    abctime     timeSatOverrun;
    double      MemoryPeakMB;
    int         fEarlyActivity; // enter activity-based search earlier in each SAT query
    int         fTernaryPrefix; // advance constant-only frames with event-driven simulation
    int         fUseIso;        // reduce isomorphic sequential property cones
    int         fWindowProof;   // check a short arbitrary-state window after its reachable base
    int         fPreprocess;    // sweep registers and rewrite the transition relation before unrolling
    int         nFramesJump;    // optional stride for witness probes after the first conflict-limited query
};

struct Bmc_BCorePar_t_
{
    int         iFrame;         // timeframe
    int         iOutput;        // property output
    int         nTimeOut;       // timeout in seconds
    char *      pFilePivots;    // file name with AIG IDs of pivot objects
    char *      pFileProof;     // file name to write the resulting proof
    int         fVerbose;       // verbose output
};

typedef struct Bmc_MulPar_t_ Bmc_MulPar_t;
struct Bmc_MulPar_t_
{
    int         TimeOutGlo;
    int         TimeOutLoc;
    int         TimeOutInc;
    int         TimeOutGap;
    int         TimePerOut;
    int         fUseSyn;
    int         fDumpFinal;
    int         fVerbose;
    int         fVeryVerbose;
};

typedef struct Bmc_ParFf_t_ Bmc_ParFf_t;
struct Bmc_ParFf_t_
{
    char *     pFileName;
    char *     pFormStr;
    int        Algo;
    int        fComplVars;
    int        fStartPats;
    int        nTimeOut;
    int        nIterCheck;
    int        nCardConstr;
    int        fNonStrict;
    int        fBasic;
    int        fFfOnly;
    int        fCheckUntest;
    int        fDump;
    int        fDumpDelay;
    int        fDumpUntest;
    int        fDumpNewFaults;
    int        fVerbose;
};

////////////////////////////////////////////////////////////////////////
///                      MACRO DEFINITIONS                           ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

struct Abc_Frame_t_;
// bmcLut2.c
extern int               Abc_CommandLutExact2( struct Abc_Frame_t_ * pAbc, int argc, char ** argv );
// bmcMajExact2.c
extern int               Abc_CommandMajExact2( struct Abc_Frame_t_ * pAbc, int argc, char ** argv );

/*=== bmcBCore.c ==========================================================*/
extern void              Bmc_ManBCorePerform( Gia_Man_t * pGia, Bmc_BCorePar_t * pPars );
/*=== bmcBmc.c ==========================================================*/
extern int               Saig_ManBmcSimple( Aig_Man_t * pAig, int nFrames, int nSizeMax, int nBTLimit, int fRewrite, int fVerbose, int * piFrame, int nCofFanLit, int fUseSatoko );
/*=== bmcBmc2.c ==========================================================*/
extern int               Saig_BmcPerform( Aig_Man_t * pAig, int nStart, int nFramesMax, int nNodesMax, int nTimeOut, int nConfMaxOne, int nConfMaxAll, int fVerbose, int fVerbOverwrite, int * piFrames, int fSilent, int fUseSatoko );
/*=== bmcBmc3.c ==========================================================*/
extern void              Saig_ParBmcSetDefaultParams( Saig_ParBmc_t * p );
extern int               Saig_ManBmcScalable( Aig_Man_t * pAig, Saig_ParBmc_t * pPars );
extern int               Saig_ManBmcScalablePortfolio( Aig_Man_t * pAig, Saig_ParBmc_t * pPars,
                             int nMemoryLimit, Bmc_Shared_t * pShared, Bmc_Stats_t * pStats );
/*=== bmcBmcGia.c ========================================================*/
extern Gia_Man_t *       Bmc_GiaReduceIso( Gia_Man_t * pGia, Vec_Int_t ** pvPos, int nMemoryLimit,
                             int (*pFuncStop)(void *), void * pData, int fVerbose );
extern void              Bmc_GiaSetDefaultParams( Bmc_GiaPar_t * pPars );
extern int               Bmc_GiaTernaryProof( Gia_Man_t * pGia, Bmc_GiaPar_t * pPars );
extern int               Bmc_GiaPerform( Gia_Man_t * pGia, Bmc_GiaPar_t * pPars );
extern int               Bmc_GiaPerformWindow( Gia_Man_t * pGia, Bmc_GiaPar_t * pPars, int nGroup );
extern int               Bmc_GiaFindTarget( Gia_Man_t * pGia, Bmc_GiaPar_t * pPars, int Frame, int nTerms, int Window, int fPolarity );
/*=== bmcBmcG.c ============================================================*/
extern int               Bmcg_ManPerformPortfolio( Gia_Man_t * pGia, Bmc_AndPar_t * pPars, int nMemoryLimit,
                             int (*pFuncStop)(void *), void * pData );
extern int               Bmcg_ManPerformCadical( Gia_Man_t * pGia, Bmc_AndPar_t * pPars );
extern int               Bmcg_ManPerformWithStop( Gia_Man_t * pGia, Bmc_AndPar_t * pPars,
                             int (*pFuncStop)(void *), void * pStopData );
/*=== bmcBmcAnd.c ==========================================================*/
extern int               Gia_ManBmcPerform( Gia_Man_t * p, Bmc_AndPar_t * pPars );
// bmcCasDec2.c
extern int               Bmc_Cas2Derive( word * pTruth, int nVars, int K, int nNodes, int nTime, abctime timeStop, int Seed, int * pFans, word * pTables );
/*=== bmcCexCare.c ==========================================================*/
extern Abc_Cex_t *       Bmc_CexCareExtendToObjects( Gia_Man_t * p, Abc_Cex_t * pCex, Abc_Cex_t * pCexCare );
extern Abc_Cex_t *       Bmc_CexCareMinimize( Aig_Man_t * p, int nRealPis, Abc_Cex_t * pCex, int nTryCexes, int fCheck, int fVerbose );
extern Abc_Cex_t *       Bmc_CexCareMinimizeAig( Gia_Man_t * p, int nRealPis, Abc_Cex_t * pCex, int nTryCexes, int fCheck, int fVerbose );
extern int               Bmc_CexCareVerify( Aig_Man_t * p, Abc_Cex_t * pCex, Abc_Cex_t * pCexMin, int fVerbose );
extern int               Bmc_CexCareVerifyAnyPo( Aig_Man_t * p, Abc_Cex_t * pCex, Abc_Cex_t * pCexMin, int fVerbose );
extern Abc_Cex_t *       Bmc_CexCareSatBasedMinimize( Aig_Man_t * p, int nRealPis, Abc_Cex_t * pCex, int fHighEffort, int fCheck, int fVerbose );
extern Abc_Cex_t *       Bmc_CexCareSatBasedMinimizeAig( Gia_Man_t * p, Abc_Cex_t * pCex, int fHighEffort, int fVerbose );
/*=== bmcCexCut.c ==========================================================*/
extern Gia_Man_t *       Bmc_GiaTargetStates( Gia_Man_t * p, Abc_Cex_t * pCex, int iFrBeg, int iFrEnd, int fCombOnly, int fGenAll, int fAllFrames, int fVerbose );
extern Aig_Man_t *       Bmc_AigTargetStates( Aig_Man_t * p, Abc_Cex_t * pCex, int iFrBeg, int iFrEnd, int fCombOnly, int fGenAll, int fAllFrames, int fVerbose );
/*=== bmcCexMin.c ==========================================================*/
extern Abc_Cex_t *       Saig_ManCexMinPerform( Aig_Man_t * pAig, Abc_Cex_t * pCex );
/*=== bmcCexTool.c ==========================================================*/
extern void              Bmc_CexPrint( Abc_Cex_t * pCex, int nRealPis, int fVerbose );
extern int               Bmc_CexVerify( Gia_Man_t * p, Abc_Cex_t * pCex, Abc_Cex_t * pCexCare );
extern int               Bmc_CexVerifyAnyPo( Gia_Man_t * p, Abc_Cex_t * pCex, Abc_Cex_t * pCexCare );
/*=== bmcICheck.c ==========================================================*/
extern void              Bmc_PerformICheck( Gia_Man_t * p, int nFramesMax, int nTimeOut, int fEmpty, int fVerbose );
extern Vec_Int_t *       Bmc_PerformISearch( Gia_Man_t * p, int nFramesMax, int nTimeOut, int fReverse, int fBackTopo, int fDump, int fVerbose );
/*=== bmcUnroll.c ==========================================================*/
extern Unr_Man_t *       Unr_ManUnrollStart( Gia_Man_t * pGia, int fVerbose );
extern Gia_Man_t *       Unr_ManUnrollFrame( Unr_Man_t * p, int f );
extern void              Unr_ManFree( Unr_Man_t * p );


ABC_NAMESPACE_HEADER_END



#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
