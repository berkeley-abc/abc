/**CFile****************************************************************

  FileName    [emap.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Multi-output gate mapper.]

  Synopsis    [External declarations.]

***********************************************************************/

#ifndef ABC__map__emap__emap_h
#define ABC__map__emap__emap_h

#include "base/main/main.h"
#include "map/mio/mio.h"
#include <limits.h>

ABC_NAMESPACE_HEADER_START

// Cut storage has two spare slots; NLDM can triple the round counts.
#define EMAP_MAX_CUTS   (INT_MAX - 2)
#define EMAP_MAX_ROUNDS (INT_MAX / 3)

typedef struct Emap_Par_t_ Emap_Par_t;
struct Emap_Par_t_
{
    int              nCutNum;       // priority cuts per node
    int              nFlowRounds;   // base area-flow rounds per stage
    int              nAreaRounds;   // base exact-area rounds per stage
    int              fUseMogs;      // use multi-output gates
    int              fAreaMode;     // area mode without required times
    int              fNldm;         // use NLDM timing if a Liberty library is loaded
    int              nPropBudget;   // incremental timing budget: retimed nodes per AIG node and round (0 = no limit)
    float            DelayTarget;   // common delay target (0 = automatic)
    int              fLegacy;       // run the original implementation
    int              fVerbose;      // verbose output
};

// The name table identifies the first output independently of allocation order.
static inline int Emap_GateIsFirst( Mio_Gate_t * pGate )
{
    return Mio_LibraryReadGateByName( Mio_GateReadLib(pGate), Mio_GateReadName(pGate), NULL ) == pGate;
}

// Use the library of this mapping, not the current frame's default library.
static inline Abc_Obj_t * Emap_ManBuildConst( Abc_Ntk_t * pNew, Vec_Int_t * vCopy, int Entry, int Value )
{
    Mio_Library_t * pLib = (Mio_Library_t *)pNew->pManFunc;
    Mio_Gate_t * pGate = Value ? Mio_LibraryReadConst1(pLib) : Mio_LibraryReadConst0(pLib);
    Abc_Obj_t * pObj;
    if ( pGate == NULL )
        return NULL;
    pObj = Abc_NtkCreateNode( pNew );
    pObj->pData = pGate;
    Vec_IntWriteEntry( vCopy, Entry, Abc_ObjId(pObj) );
    return pObj;
}

extern void Emap_Init   ( Abc_Frame_t * pAbc );
extern void Emap_End    ( Abc_Frame_t * pAbc );
extern int  Emap_Command( Abc_Frame_t * pAbc, int argc, char ** argv );

extern Abc_Ntk_t * Emap_ManMapAigStructural( Abc_Ntk_t * pNtk, Mio_Library_t * pLib, int fUseMogs, int fAreaMode, int fVerbose );
extern Abc_Ntk_t * Emap_ManMapNew( Abc_Ntk_t * pNtk, Mio_Library_t * pLib, Emap_Par_t * pPars );

ABC_NAMESPACE_HEADER_END

#endif
