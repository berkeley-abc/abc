/**CFile****************************************************************

  FileName    [imcInt.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [Internal declarations.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imcInt.h,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__proof__imc__imcInt_h
#define ABC__proof__imc__imcInt_h

#include "imc.h"
#include "aig/gia/giaAig.h"
#include "sat/cnf/cnf.h"
#include "sat/bsat/satSolver.h"
#include "sat/bsat/satSolver2.h"
#include "sat/cadical/ccadical.h"

ABC_NAMESPACE_HEADER_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

extern int Imc_ManCheckStop( abctime TimeStop );
extern int Imc_ManStopActive( void );
extern int Imc_ManStopId( int RunId );

typedef struct Imc_Sat_t_ Imc_Sat_t;
typedef struct Imc_Prf_t_ Imc_Prf_t;
struct Imc_Sat_t_
{
    sat_solver *  pSat;     // incremental induction solver
    sat_solver2 * pSat2;    // solver recording resolution chains
    int nVars;             // next unused SAT variable
    int fUnsat;            // contradiction detected while adding clauses
    CCaDiCaL * pCad;       // CaDiCaL image solver
    Imc_Prf_t * pPrf;      // C interpolator for its LRAT refutation
    Vec_Str_t * vLoaded;   // loaded transition CNF definitions
    Vec_Str_t * vLoadedB;  // loaded prefix CNF definitions
    Vec_Str_t * vShared;   // register interfaces already connected to the prefix
    Vec_Int_t * vMap;      // template variable to allocated SAT variable
    Vec_Int_t * vCapture;  // borrowed normalized-clause cache during suffix encoding
    FILE * pProof;         // persistent incremental proof stream
    int fMemory;           // proof events delivered directly to pPrf
    int iGuard;            // activation variable of the current frontier
    int nDepth;            // suffix frames installed in the direct forward solver
    int fPending;          // image SAT query suspended at a conflict budget
    int Query[2];          // unchanged assumptions when resuming that query
    int nTurnShift;        // consecutive time slices spent on this pending SAT query
};

typedef struct Imc_Unr_t_ Imc_Unr_t;
typedef struct Imc_Man_t_ Imc_Man_t;
struct Imc_Man_t_
{
    Gia_Man_t * pGia;       // user's transition system
    Imc_Unr_t * pUnroll;    // persistent mapped bounded-transition chunks
    int fDirect;           // load mapped transition cones directly into the image solver
    int fExtendUnroll;      // extend concrete unrollings instead of rebuilding
    Imc_Par_t * pPars;      // limits and output statistics
    Aig_Man_t * pAig;       // combinational view of one transition
    Cnf_Dat_t * pCnf;       // mapped CNF, computed once
    Cnf_Dat_t * pCnfB;      // backward reachable prefix or forward bad suffix
    Cnf_Dat_t * pCnfF;      // current frontier
    Vec_Int_t * vFrontVars; // input variables in the frontier CNF
    Vec_Int_t * vFrontUsed; // state inputs used by the current frontier
    Vec_Int_t * vCnfStart; // first defining clause of each transition variable
    Vec_Int_t * vCnfCount; // number of defining clauses
    Vec_Int_t * vSharedUsed; // next-state outputs needed by the forward suffix
    Vec_Int_t * vCnfStartB;// first defining clause of each prefix variable
    Vec_Int_t * vCnfCountB;// number of prefix defining clauses
    Vec_Int_t * vPrefix;   // prefix state variables
    Vec_Int_t * vResets;   // optional initial-state resets in the bounded prefix
    int iFront;            // frontier output variable
    Vec_Int_t * vMapB;     // suffix CNF variable to template variable key
    Vec_Int_t * vSuffixClauses; // normalized forward suffix clauses, length-prefixed
    Vec_Int_t * vSuffixMap; // template map after allocating the cached suffix
    int nSuffixStart;      // SAT variable count before the cached suffix
    int nSuffixVars;       // SAT variable count after the cached suffix
    unsigned nSuffixGeneration; // transition unrolling identity
    unsigned nCachedGeneration; // unrolling used by the normalized cache
    Vec_Int_t * vImagePis; // template input keys by frame; translate through Image.vMap
    Vec_Int_t * vImageBad; // forward bad keys or backward prefix activation variables
    Vec_Int_t * vPis;       // input variables in the transition CNF
    Vec_Int_t * vRos;       // current-state variables
    Vec_Int_t * vRis;       // next-state variables (interpolation interface)
    int iBad;              // bad-output variable
    Imc_Sat_t Ind;         // persistent solver for the union of frontiers
    Imc_Sat_t Image;       // reusable image solver and its resolution proof
    Vec_Int_t * vStates;  // state variables for combinational containment
    int nImageCalls;       // image calls charged to the current solver
    int nQueryConfLimit;   // internal cooperative query budget; 0 means unlimited
    int fIndPending;       // containment/induction query awaiting more conflicts
    int iIndQuery;         // saved assumption of the pending induction query
    word nSatVisits;       // MiniSat watch-list entries inspected by queries
    word nItpNodes;        // raw interpolant nodes before rewriting
    word nConflicts;       // conflicts spent by image and induction queries
    abctime TimeStop;      // absolute wall-time deadline
    abctime TimeSliceStop; // a cooperative turn, excluding proof extraction
    int fTriedStep;        // one arbitrary-state induction test
    int fShift;            // bounded last-frame search with a checked cover
    int fAlarm;            // depth-one trial: unused, pending, consumed
    int nBrief;            // consecutive single-image spurious chains
    int fTriedFine;        // attempted a finer forward search
    int fCompact;          // attempted a compact-transition prefix
    abctime tChain;        // start of the depth-one search
    int fAdaptive;         // adapt SAT search and forward turns in the direct solver
    int fProbed, fAggregate; // ordered targets tried, aggregate restart used
    abctime timeSat;       // image SAT queries
    abctime timeItp;       // interpolant construction
    abctime timeInd;       // induction queries
    abctime timeTotal;     // starting monotonic wall clock
};

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

static inline void Imc_CexSetBit( unsigned * p, int i ) { p[i >> 5] |= 1u << (i & 31); }
static inline int  Imc_CexHasBit( unsigned * p, int i ) { return (p[i >> 5] >> (i & 31)) & 1u; }

extern int         Imc_ManSimulateFrames( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart, abctime Budget, int nShallow );
extern int         Imc_ManWalk( Gia_Man_t * pGia, Imc_Par_t * pPars, abctime TimeStart, abctime Budget );
extern void        Imc_SatAddClause( Imc_Sat_t * p, int * pLits, int nLits, int fPartA );
extern int         Imc_SatAddGia( Imc_Sat_t * p, Gia_Man_t * pGia, Vec_Int_t * vVars, int fPartA );
extern int         Imc_ManCheckInitial( Imc_Man_t * p );
extern int         Imc_ManCheckInvariant( Imc_Man_t * p, Gia_Man_t * pReached );
extern void        Imc_ManSetFront( Imc_Man_t * p, Gia_Man_t * pFront );
extern void        Imc_CnfMap( Cnf_Dat_t * pCnf, Vec_Int_t ** pvStart, Vec_Int_t ** pvCount );
extern int         Imc_ManExtendSuffix( Imc_Man_t * p, int nFrames );
extern void        Imc_ManUnrollStop( Imc_Man_t * p );
extern int         Imc_ManBuildSuffix( Imc_Man_t * p, int nFrames );
extern int         Imc_ManCheckShift( Imc_Man_t * p, Gia_Man_t * pReached, int k );
extern int         Imc_ManTryStep( Imc_Man_t * p, int nFrames );
extern void        Imc_ManImageStop( Imc_Man_t * p );
extern void        Imc_ManIndStart( Imc_Man_t * p );
extern int         Imc_ManIndCheck( Imc_Man_t * p );
extern Gia_Man_t * Imc_ManImage( Imc_Man_t * p, int nFrames, int fInitial, int * pStatus );
extern FILE *      Imc_ProofFile( void );
extern ABC_INT64_T  Imc_ProofTell( FILE * pFile );
extern int         Imc_PrfEndProbe( Imc_Prf_t * p, int fUnsat );
extern void        Imc_PrfConnect( Imc_Prf_t * p, CCaDiCaL * pCad );
extern Imc_Prf_t * Imc_PrfStart( Vec_Int_t * vGlobals, int nVars, int fIncremental );
extern void        Imc_PrfStop( Imc_Prf_t * p );
extern void        Imc_PrfRestart( Imc_Prf_t * p );
extern void        Imc_PrfSetVar( Imc_Prf_t * p, int Var, int fPartA );
extern void        Imc_PrfAssertGlobals( Imc_Prf_t * p, Vec_Int_t * vGlobals );
extern void        Imc_PrfAddMapped( Imc_Prf_t * p, int * pLits, int nLits, int fPartA );
extern int         Imc_PrfAddRoot( Imc_Prf_t * p, int * pLits, int nLits, int fPartA );
extern Gia_Man_t * Imc_PrfReadIncremental( Imc_Prf_t * p, FILE * pFile, int nVars, int LitA, int LitB, abctime TimeStop );
extern Gia_Man_t * Imc_PrfReadSat( Imc_Prf_t * p, sat_solver2 * pSat, abctime TimeStop );
extern int         Imc_PrfCheck( Imc_Prf_t * p, Gia_Man_t * pImage, Vec_Int_t * vGlobals, int nVars, int LitA, int LitB, abctime TimeStop );

ABC_NAMESPACE_HEADER_END

#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
