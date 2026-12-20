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

typedef struct Sn_Man_t_ Sn_Man_t;
struct Sn_Man_t_
{
    sn_design_t *      pDesign;
    void *             pExtra;
    const Sn_ManExtraHooks_t * pExtraHooks;
    sn_module_id_t     Top;
    sn_name_id_t       Name;
    unsigned long long Revision;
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
};

extern Sn_Man_t * Sn_AbcGetMan( Abc_Frame_t * pAbc );
extern void Sn_ManAdvanceRevision( Sn_Man_t * p );
extern int Sn_CommandCheckDesign( Abc_Frame_t * pAbc );
extern sn_module_id_t Sn_CommandModuleId( const sn_design_t * d, const char * name );
extern void Sn_AigCostPrint( const sn_design_t * d, const Sn_AigCost_t * cost, int verbose, FILE * out );

ABC_NAMESPACE_HEADER_END

#endif
