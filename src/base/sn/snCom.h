/**CFile****************************************************************

  FileName    [snCom.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Shared SN command ownership and lifecycle operations.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snCom.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snCom_h
#define ABC__base__sn__snCom_h

#include "sn.h"
#include "snBlast.h"
#include "snAigCost.h"
#include "base/main/main.h"

ABC_NAMESPACE_HEADER_START

// An optional frame-owned command attachment. Hooks and payload must remain
// valid through manager destruction. Duplicate returns independently owned
// state (or a retained reference); NULL reports failure without changing source.
typedef struct Sn_ManExtraHooks_t_
{
    void * (*duplicate)( const void * );
    void (*destroy)( void * );
} Sn_ManExtraHooks_t;

enum { SN_WRAP_MUL = 1, SN_WRAP_ADD = 2, SN_WRAP_MOD = 4 };

typedef struct Sn_Man_t_ Sn_Man_t;
struct Sn_Man_t_
{
    sn_design_t *      pDesign;
    int                fCecSave; // @cec -s requested before synthesis
    sn_design_t *      pCecSpec; // original SN, retained only on request
    sn_module_id_t     CecTop;
    Vec_Ptr_t *        vCecLower; // memory normalization steps in command order
    int                CecWrap; // SN_WRAP_* operator hierarchy for @cec -m
    void *             pExtra;
    const Sn_ManExtraHooks_t * pExtraHooks;
    sn_module_id_t     Top;
    sn_name_id_t       Name;
    unsigned long long Revision;
    unsigned long long CecReadRevision; // last revision known to equal the original read
    int                Technology;
    sn_module_id_t     BlastModule;
    sn_name_id_t       BlastName;
    sn_blast_boundary_t Boundary;
    int                fBoundary;
    int                fBlasted;
    int                BlastMode;
    Vec_Int_t *        vCecDescriptor;
    int                CecCiCount, CecCoCount, CecRegCount;
    int                fLastBlast;
    const char *       pLastAnalysis; // diagnostic-only kind, static string
    sn_module_id_t     LastBlastModule;
    sn_name_id_t       LastBlastName;
    unsigned long long LastBlastRevision;
    ABC_UINT64_T       BlastBoundarySignature;
    ABC_UINT64_T       BlastInterfaceSignature;
    ABC_UINT64_T       BlastGenlibSignature;
    ABC_UINT64_T       BlastToken;
    sn_vec_t           TargetModels; // ordered source size/hash identities; independent of design-local model IDs
    ABC_UINT64_T       TargetGenlibSignature;
    Vec_Str_t *        vTargetScl; // immutable mapping snapshot, including mixed-corner targets
    int                TargetFlags;
};

extern uint64_t * Sn_DesignCountModuleOccurrences( const sn_design_t * pDesign, sn_module_id_t Top );
extern int Sn_CommandCec( Abc_Frame_t * pAbc, int argc, char ** argv );
extern int Sn_CecWrapArith( sn_design_t * pDesign, sn_module_id_t * pTop, int Mode, FILE * pOut, FILE * pErr );
extern void Sn_CecLowerFree( Vec_Ptr_t * vLower );
extern void Sn_CecLowerSave( Sn_Man_t * p, const char * pModule, Vec_Ptr_t * vPaths, uint64_t MaxBits, int fAll, int fMulti );
extern Sn_Man_t * Sn_ManReadBinary( const char * pFileName, const char * pTopName, FILE * pError );
extern void Sn_ManFree( Sn_Man_t * p );
extern int Sn_ReadLibList( Vec_Ptr_t * vPaths, const char * pName );
extern Sn_Man_t * Sn_AbcGetMan( Abc_Frame_t * pAbc );
extern void Sn_ManAdvanceRevision( Sn_Man_t * p );
extern int Sn_CommandCheckDesign( Abc_Frame_t * pAbc );
extern sn_module_id_t Sn_CommandModuleId( const sn_design_t * d, const char * name );
extern void Sn_AigCostPrint( const sn_design_t * d, const Sn_AigCost_t * cost, int verbose, FILE * out );

ABC_NAMESPACE_HEADER_END

#endif
