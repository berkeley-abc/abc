/**CFile****************************************************************

  FileName    [imc.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [External declarations.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imc.h,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__proof__imc__imc_h
#define ABC__proof__imc__imc_h

////////////////////////////////////////////////////////////////////////
///                          INCLUDES                                ///
////////////////////////////////////////////////////////////////////////

#include "aig/gia/gia.h"

ABC_NAMESPACE_HEADER_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Imc_Par_t_ Imc_Par_t;
struct Imc_Par_t_
{
    int nTimeOut;           // total runtime limit in seconds (0 = unlimited)
    int nFrameMax;          // maximum suffix depth (0 = unlimited)
    int nConfLimit;         // conflict budget for bounded probes
    int fUseMiniSat;        // use ABC's resolution proof solver instead of CaDiCaL
    int fBackward;         // overapproximate predecessors of the bad states
    int fCheck;            // independently check interpolants and the invariant
    int fCheckInvariant;   // require an independent check of the final invariant
    int fVerbose;          // print progress and timing information
    int iFrame;            // output: maximum counterexample frame checked
    int fSilent;
};

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

// McMillan, Interpolation and SAT-based Model Checking, CAV 2003.
// The separate frontier and incremental induction check follow the design
// used by Niklas Een's IMC implementation in ZZ/Bip.
extern Gia_Man_t * Imc_ManRewriteOdc( Gia_Man_t * p, abctime TimeStop );
extern void Imc_ManSetDefaultParams( Imc_Par_t * p );
extern int  Imc_ManPerform2( Gia_Man_t * pGia, Imc_Par_t * pPars );
extern int  Imc_ManPerform2WithStop( Gia_Man_t * pGia, Imc_Par_t * pPars,
    abctime TimeLimit, int (*pFuncStop)(void *), void * pStopData );
// Bounded concrete witness search only: mode bit 1 selects structured
// simulation and bit 2 SAT-guided walking. Returns 1 for a checked CEX,
// 0 otherwise; never proves safety or changes a caller's proof state.
extern int  Imc_ManFindCexWithStop( Gia_Man_t * pGia, Imc_Par_t * pPars,
    abctime Budget, int Mode, int (*pFuncStop)(void *), void * pStopData );

ABC_NAMESPACE_HEADER_END

#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
