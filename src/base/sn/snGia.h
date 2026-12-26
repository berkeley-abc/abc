/**CFile****************************************************************

  FileName    [snGia.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Frame-independent SN to GIA conversion.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snGia.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
#ifndef ABC__base__sn__snGia_h
#define ABC__base__sn__snGia_h
#include "snBlast.h"
#include "aig/gia/gia.h"
ABC_NAMESPACE_HEADER_START

// The caller owns the returned GIA. Boundary must be initialized and empty; it remains caller-owned.
// No ABC frame, current network, or saved extraction is changed, including on failure.
typedef struct Sn_GiaResult_t_
{
    sn_blast_hier_stats_t Stats;
    // Keep the original API names. In direct mode ImportTime measures cleanup
    // and MiniAnds counts GIA ANDs before dangling logic is removed.
    abctime BlastTime, ImportTime;
    uint64_t MiniAnds;
    uint32_t Definitions, Templates, Specializations;
    uint64_t Instances, Replays, Matches;
} Sn_GiaResult_t;

// Optional per-type statistics for one extraction. SN_NONE collects ANDs
// emitted by the boundary driver outside individual object evaluations.
typedef struct Sn_GiaProfile_t_
{
    uint64_t Calls[SN_OBJ_TYPE_COUNT], Built[SN_OBJ_TYPE_COUNT], Live[SN_OBJ_TYPE_COUNT];
    uint64_t HashHits, HashMisses;
    abctime TimeNs[SN_OBJ_TYPE_COUNT], Stamp;
    sn_obj_type_t * pOwners;
    sn_obj_type_t Active;
    int Size, Capacity;
} Sn_GiaProfile_t;
void Sn_GiaProfileStart( sn_blast_options_t * pOptions, Sn_GiaProfile_t * p );
void Sn_GiaProfileStop( sn_blast_options_t * pOptions );

typedef struct Sn_GiaOptions_t_
{
    sn_blast_options_t Blast;
    Vec_Ptr_t * vModules;
    Vec_Ptr_t * vInstances;
    int fMemory, fMultiply;
} Sn_GiaOptions_t;

// Verification extraction: preserved state polarity, explicit cuts, positional interfaces. The descriptor vector
// is caller-owned and contains no names. Failure never installs a GIA or changes the design.
Gia_Man_t * Sn_DesignExtractGia( const sn_design_t * pDesign, sn_module_id_t Top,
    const Sn_GiaOptions_t * pOptions, Vec_Int_t * vDescriptor, FILE * pError );

Gia_Man_t * Sn_DesignToGia( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult );
// Bottom-up construction with extraction-local GIAs for shared definitions.
Gia_Man_t * Sn_DesignToGiaCached( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult );
// Context-aware extraction. Both pResult and pReport are optional.
Gia_Man_t * Sn_DesignToGia2( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult,
    sn_blast2_stats_t * pReport );
void Sn_GiaSetNames( Gia_Man_t * pGia, const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_boundary_t * pBoundary, int fOmitLoops, int * pNonCanonical, int * pDuplicates );

ABC_NAMESPACE_HEADER_END
#endif
