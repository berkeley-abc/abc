/**CFile****************************************************************

  FileName    [snGia.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Reusable SN extraction and ordered GIA interfaces.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snGia.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
#include "snGia.h"
#define SN_BLAST2_USE_GIA
#include "snBlast2.h"
#include "snStitch.h"
#include "snWireConst.h"
#include "snStructure.h"
ABC_NAMESPACE_IMPL_START

/**Function*************************************************************

  Synopsis    [Charges just the interval since the previous evaluation event.]

  Description [A single cursor follows nested evaluations across instances.
               Record the creator of each new node once. Trial suffixes are
               already rewound at operator exit. The hook never runs inside
               the AND hash table or on a cached signal read.]

***********************************************************************/
static sn_obj_type_t Sn_GiaProfileEvent( sn_blast_ctx_t * pCtx, sn_obj_type_t Next, bool fEnter )
{
    Sn_GiaProfile_t * p = (Sn_GiaProfile_t *)pCtx->options.profile_context;
    sn_obj_type_t Prev = p->Active;
    int Size = pCtx->aig ? Mini_AigNodeNum(pCtx->aig) : Gia_ManObjNum((Gia_Man_t *)pCtx->hash->target->data);
    abctime Now;
    if ( Size > p->Capacity && p->Capacity >= 0 )
    {
        int Cap = Abc_MaxInt( Size, p->Capacity ? p->Capacity + p->Capacity / 2 : 1024 );
        sn_obj_type_t * pNew = (sn_obj_type_t *)realloc( p->pOwners, (size_t)Cap );
        if ( pNew )
        {
            p->pOwners = pNew;
            p->Capacity = Cap;
        }
        else
            p->Capacity = -1; // A failed optional profile must not fail extraction.
    }
    if ( Size > p->Size && p->Capacity >= 0 )
        memset( p->pOwners + p->Size, Prev, Size - p->Size );
    p->Size = Size;
    Now = Abc_ClockHr();
    if ( Prev != SN_NONE )
        p->TimeNs[Prev] += Now - p->Stamp;
    if ( fEnter )
    {
        if ( p->monitor && !(p->evaluations++ & 4095) )
            sn_profile_progress(p->monitor,"build","evaluations",p->evaluations-1,0);
        ++p->Calls[Next];
    }
    p->Stamp = Now;
    p->Active = Next;
    return Prev;
}
void Sn_GiaProfileStart( sn_blast_options_t * pOptions, Sn_GiaProfile_t * p )
{
    memset( p, 0, sizeof(*p) );
    pOptions->profile = Sn_GiaProfileEvent;
    pOptions->profile_context = p;
}
void Sn_GiaProfileStop( sn_blast_options_t * pOptions )
{
    Sn_GiaProfile_t * p = (Sn_GiaProfile_t *)pOptions->profile_context;
    ABC_FREE( p->pOwners );
    pOptions->profile = NULL;
    pOptions->profile_context = NULL;
}
static inline void Sn_GiaProfileCount( Sn_GiaProfile_t * p, int Id, int Built, int Live )
{
    if ( p && p->Capacity >= 0 )
    {
        sn_obj_type_t Type = Id < p->Size ? p->pOwners[Id] : (sn_obj_type_t)SN_NONE;
        p->Built[Type] += Built;
        p->Live[Type] += Live;
    }
}

// A raw word operator can create many more gates than it has result bits.
// Keep its private ANDs out of the shared literal space. Only the result
// slots are visible to later operators. Each block uses the original MiniAIG
// numbering up to First, then its own local numbering starting at First.
typedef struct Sn_GiaBlock_t_ Sn_GiaBlock_t;
struct Sn_GiaBlock_t_
{
    Sn_GiaBlock_t * pPrev, * pNext;
    int First, nAnds, nOuts;
    int * pFans, * pOuts;
};
typedef struct Sn_GiaBlocks_t_
{
    Sn_GiaBlock_t * pFirst, * pLast;
    uint64_t nExtra;
} Sn_GiaBlocks_t;

/**Function*************************************************************

  Synopsis    [Saves a large operator before its local IDs can be reused.]

***********************************************************************/
static int * Sn_GiaSimpleOperator( sn_blast_ctx_t * p, sn_obj_id_t Obj )
{
    Sn_GiaBlocks_t * pBlocks = (Sn_GiaBlocks_t *)p->options.lower_context;
    sn_obj_type_t Type = sn_obj_type(p->module, Obj);
    Mini_Aig_t * pAig = p->aig;
    Sn_GiaBlock_t * pBlock;
    int * pOuts, First, nAnds, nOuts;
    uint32_t k, nInputs;
    if ( Type < SN_NEG || Type > SN_PMUX )
        return NULL;
    // Finish child operators first. Only this operator can refer to the
    // internal nodes made after First, even across instance boundaries.
    nInputs = sn_obj_fanin_count(p->module, Obj);
    if ( Type == SN_BMUX )
    {
        // Packed constant tables are read directly, without a literal array.
        sn_obj_type_t Data = sn_obj_type(p->module, sn_obj_fanin(p->module, Obj, SN_BMUX_ALTERNATIVES));
        if ( Data == SN_CONST0 || Data == SN_CONST1 || Data == SN_CONST )
            nInputs = 1;
    }
    for ( k = 0; k < nInputs; ++k )
        sn_blast_eval( p, sn_obj_fanin(p->module, Obj, k) );
    First = Mini_AigNodeNum(pAig);
    pOuts = sn_blast_lower_default( p, Obj );
    nAnds = Mini_AigNodeNum(pAig) - First;
    nOuts = sn_obj_width(p->module, Obj);
    // Amortize the block allocation and save at least half the node IDs.
    if ( *p->failed || nAnds < 128 || nAnds / 2 < nOuts )
        return pOuts;
    pBlock = ABC_ALLOC( Sn_GiaBlock_t, 1 );
    if ( pBlock == NULL || (pBlock->pFans = ABC_ALLOC(int, 2 * nAnds)) == NULL )
    {
        ABC_FREE( pBlock );
        fprintf( stderr, "@blast -n: cannot store operator logic. Try @blast without -n.\n" );
        *p->failed = true;
        return pOuts;
    }
    pBlock->First = First;
    pBlock->nAnds = nAnds;
    pBlock->nOuts = nOuts;
    pBlock->pOuts = pOuts;
    memcpy( pBlock->pFans, pAig->pArray + 2 * First, sizeof(int) * 2 * nAnds );
    pBlock->pPrev = pBlocks->pLast;
    pBlock->pNext = NULL;
    if ( pBlocks->pLast ) pBlocks->pLast->pNext = pBlock;
    else pBlocks->pFirst = pBlock;
    pBlocks->pLast = pBlock;
    pBlocks->nExtra += nAnds - nOuts;

    // Reserve one slot per result in the already allocated tail. Preserve
    // aliases and constants so later operators see the original literals.
    pAig->nSize = 2 * First;
    pOuts = sn_blast_alloc_bits( nOuts );
    for ( k = 0; k < (uint32_t)nOuts; ++k )
    {
        int Lit = Mini_AigAnd( pAig, 0, 0 );
        pOuts[k] = (pBlock->pOuts[k] >> 1) < First ? pBlock->pOuts[k] : Lit;
    }
    return pOuts;
}

/**Function*************************************************************

  Synopsis    [Marks the live ANDs in one block and its external inputs.]

  Description [Use the sign of the first fanin as a temporary mark. All
               MiniAIG literals are nonnegative. The forward pass replaces
               this fanin with the new GIA literal.]

***********************************************************************/
static void Sn_GiaBlockMark( Sn_GiaBlock_t * p, int * pCopies, int Lit )
{
    int Id = Lit >> 1;
    if ( Id < p->First )
        pCopies[Id] = 1;
    else
    {
        int * pFan = p->pFans + 2 * (Id - p->First);
        if ( *pFan >= 0 ) *pFan = ~*pFan;
    }
}

/**Function*************************************************************

  Synopsis    [Counts live ANDs in one operator, propagating marks to its inputs.]

***********************************************************************/
static int Sn_GiaBlockCount( Sn_GiaBlock_t * p, int * pCopies )
{
    int i, nLive = 0;
    for ( i = 0; i < p->nOuts; ++i )
        if ( pCopies[p->First + i] )
            Sn_GiaBlockMark( p, pCopies, p->pOuts[i] );
    for ( i = p->nAnds - 1; i >= 0; --i )
        if ( p->pFans[2*i] < 0 )
        {
            Sn_GiaBlockMark( p, pCopies, ~p->pFans[2*i] );
            Sn_GiaBlockMark( p, pCopies, p->pFans[2*i+1] );
            ++nLive;
        }
    return nLive;
}

/**Function*************************************************************

  Synopsis    [Translates a local or external literal, preserving its phase.]

***********************************************************************/
static int Sn_GiaBlockLit( Sn_GiaBlock_t * p, int * pCopies, int Lit )
{
    int Id = Lit >> 1;
    return (Id < p->First ? pCopies[Id] : p->pFans[2 * (Id - p->First)]) ^ (Lit & 1);
}

/**Function*************************************************************

  Synopsis    [Imports reachable gates in the original construction order.]

***********************************************************************/
static void Sn_GiaBlockCopy( Sn_GiaBlock_t * p, int * pCopies, Gia_Man_t * pGia )
{
    int i;
    for ( i = 0; i < p->nAnds; ++i )
        if ( p->pFans[2*i] < 0 )
            p->pFans[2*i] = Gia_ManAppendAnd( pGia, Sn_GiaBlockLit(p, pCopies, ~p->pFans[2*i]),
                                                   Sn_GiaBlockLit(p, pCopies, p->pFans[2*i+1]) );
    for ( i = 0; i < p->nOuts; ++i )
        if ( pCopies[p->First + i] )
            pCopies[p->First + i] = Sn_GiaBlockLit(p, pCopies, p->pOuts[i]);
    ABC_FREE( p->pFans );
    ABC_FREE( p->pOuts );
}

/**Function*************************************************************

  Synopsis    [Copies the reachable ANDs of the MiniAIG verbatim for @blast -n.]

  Description [The usual importer calls Gia_ManHashAnd, which folds constant
               and repeated fanins even in simple mode. Mark the output cones
               first so unused logic needs no GIA storage. Keep all CIs.]

***********************************************************************/
static Gia_Man_t * Sn_GiaFromSimpleMiniAig( Mini_Aig_t * pMini, Sn_GiaBlocks_t * pBlocks, Sn_GiaProfile_t * pProfile )
{
    Gia_Man_t * pGia;
    Sn_GiaBlock_t * pBlock = pBlocks->pLast;
    uint64_t nObjs = Mini_AigNodeNum(pMini);
    int i, nCos = 0;
    int * pCopies = ABC_CALLOC( int, nObjs );
    if ( !pCopies )
    {
        fprintf( stderr, "@blast -n: cannot allocate the GIA import map. Try @blast without -n.\n" );
        return NULL;
    }
    for ( i = Mini_AigNodeNum(pMini) - 1; i > 0 && !Mini_AigNodeIsPi(pMini, i); --i )
    {
        if ( pBlock && i == pBlock->First + pBlock->nOuts - 1 )
        {
            int nLive = Sn_GiaBlockCount(pBlock, pCopies);
            Sn_GiaProfileCount( pProfile, pBlock->First, pBlock->nAnds, nLive );
            nObjs = nObjs - pBlock->nOuts + nLive;
            i = pBlock->First;
            pBlock = pBlock->pPrev;
            continue;
        }
        if ( Mini_AigNodeIsAnd(pMini, i) )
        {
            Sn_GiaProfileCount( pProfile, i, 1, pCopies[i] != 0 );
            if ( !pCopies[i] )
            {
                --nObjs;
                continue;
            }
            pCopies[Mini_AigNodeFanin1(pMini, i) >> 1] = 1;
        }
        else
            ++nCos;
        pCopies[Mini_AigNodeFanin0(pMini, i) >> 1] = 1;
    }
    assert( !pBlock );
    // A 29-bit fanin distance equal to GIA_NONE is reserved for terminals.
    if ( nObjs > GIA_NONE )
    {
        // The reverse scan stops at the last CI, or at constant zero.
        fprintf( stderr, "@blast -n: %llu reachable ANDs, %llu objects exceed the GIA limit of %d. "
                         "Try @blast without -n or select a smaller module with -M.\n",
                 (unsigned long long)(nObjs - nCos - i - 1), (unsigned long long)nObjs, GIA_NONE );
        ABC_FREE( pCopies );
        return NULL;
    }
    pGia = Gia_ManStart( (int)nObjs );
    pBlock = pBlocks->pFirst;
    pGia->pName = Abc_UtilStrsav( "MiniAig" );
    pGia->fGiaSimple = 1;
    pCopies[0] = 0;
    for ( i = 1; i < Mini_AigNodeNum(pMini); ++i )
        if ( pBlock && i == pBlock->First )
        {
            Sn_GiaBlockCopy( pBlock, pCopies, pGia );
            i += pBlock->nOuts - 1;
            pBlock = pBlock->pNext;
        }
        else if ( Mini_AigNodeIsPi(pMini, i) )
            pCopies[i] = Gia_ManAppendCi( pGia );
        else if ( Mini_AigNodeIsPo(pMini, i) )
            Gia_ManAppendCo( pGia, Abc_Lit2LitL(pCopies, Mini_AigNodeFanin0(pMini, i)) );
        else if ( pCopies[i] )
            pCopies[i] = Gia_ManAppendAnd( pGia, Abc_Lit2LitL(pCopies, Mini_AigNodeFanin0(pMini, i)),
                                                 Abc_Lit2LitL(pCopies, Mini_AigNodeFanin1(pMini, i)) );
    ABC_FREE( pCopies );
    assert( !pBlock && Gia_ManObjNum(pGia) == (int)nObjs );
    Gia_ManSetRegNum( pGia, Mini_AigRegNum(pMini) );
    return pGia;
}

/**Function*************************************************************

  Synopsis    [Emits SN logic directly into a shared GIA.]

  Description [Reserve GIA_NONE for terminals. Returning -1 stops construction
               before a fanin distance can overflow or GIA can exit.]

***********************************************************************/
static void * Sn_GiaStart( uint64_t nTerminals )
{
    // Size the initial hash from the boundary already counted by the frame
    // walk. Cap the estimate for very wide cuts. GIA grows it on demand.
    int nObjs = nTerminals > (1 << 22) ? (1 << 24) : Abc_MaxInt( 1024, 4 * (int)nTerminals );
    if ( nTerminals >= GIA_NONE )
    {
        fprintf( stderr, "SN blast: boundary exceeds the GIA limit. Select a smaller module with -M.\n" );
        return NULL;
    }
    return Gia_ManStart( nObjs );
}
static void * Sn_GiaStartHashed( uint64_t nTerminals )
{
    Gia_Man_t * pGia = (Gia_Man_t *)Sn_GiaStart( nTerminals );
    if ( pGia ) Gia_ManHashAlloc( pGia );
    return pGia;
}
static int Sn_GiaAppendCi( void * p )
{
    Gia_Man_t * pGia = (Gia_Man_t *)p;
    return Gia_ManObjNum(pGia) < GIA_NONE ? Gia_ManAppendCi(pGia) : -1;
}
static int Sn_GiaHashAnd( sn_blast_ctx_t * p, int a, int b )
{
    Gia_Man_t * pGia = (Gia_Man_t *)p->hash->target->data;
    return Gia_ManObjNum(pGia) < GIA_NONE ? Gia_ManHashAnd(pGia, a, b) : -1;
}
static bool Sn_GiaAndInputs( void * p, int Id, int * pInputs )
{
    Gia_Man_t * pGia = (Gia_Man_t *)p;
    Gia_Obj_t * pObj = Gia_ManObj(pGia, Id);
    if ( !Gia_ObjIsAndReal(pGia, pObj) ) return false;
    pInputs[0] = Gia_ObjFaninLit0(pObj, Id);
    pInputs[1] = Gia_ObjFaninLit1(pObj, Id);
    return true;
}
static int Sn_GiaAppendCo( void * p, int Lit )
{
    Gia_Man_t * pGia = (Gia_Man_t *)p;
    return Gia_ManObjNum(pGia) < GIA_NONE ? Gia_ManAppendCo(pGia, Lit) : -1;
}

static Gia_Man_t * Sn_GiaBlastDirect( const sn_design_t * pDesign, sn_module_id_t Top,
    sn_blast_options_t Options, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult,
    int fContext, sn_blast2_stats_t * pReport, sn_blast_cache_t * pCache )
{
    abctime Start = Abc_Clock();
    // @blast2 uses its own reversible hash during both passes.
    sn_blast_target_t Target = { NULL, fContext ? Sn_GiaStart : Sn_GiaStartHashed, Sn_GiaAppendCi,
        fContext ? sn_blast2_hash_and : Sn_GiaHashAnd, Sn_GiaAppendCo, pCache, Sn_GiaAndInputs };
    int fOk = fContext ? sn_design_blast2_hier_into(pDesign, Top, Options, &pResult->Stats, pBoundary, pReport, NULL, &Target)
                       : sn_design_blast_hier_into(pDesign, Top, Options, &pResult->Stats, pBoundary, NULL, &Target);
    Gia_Man_t * pGia = (Gia_Man_t *)Target.data, * pClean;
    if ( !fOk )
    {
        if ( pGia && Gia_ManObjNum(pGia) == GIA_NONE )
            fprintf( stderr, "%s: reached the GIA limit of %d objects. Select a smaller module with -M.\n",
                     fContext ? "@blast2" : "@blast", GIA_NONE );
        Gia_ManStopP( &pGia );
        return NULL;
    }
    assert( (size_t)Gia_ManCiNum(pGia) == pBoundary->cis.size );
    assert( (size_t)Gia_ManCoNum(pGia) == pBoundary->cos.size );
    if ( !fContext ) Gia_ManHashStop( pGia );
    Gia_ManSetRegNum( pGia, pBoundary->register_bits );
    pGia->pName = Abc_UtilStrsav( "MiniAig" );
    pResult->MiniAnds = Gia_ManAndNum(pGia);
    pResult->BlastTime = Abc_Clock() - Start;
    Start = Abc_Clock();
    pClean = Gia_ManCleanup( pGia );
    if ( Options.profile == Sn_GiaProfileEvent )
    {
        // Cleanup leaves the new literal in Value and ~0 on dangling nodes.
        Sn_GiaProfile_t * p = (Sn_GiaProfile_t *)Options.profile_context;
        Gia_Obj_t * pObj;
        int i;
        p->HashHits = pGia->nHashHit;
        p->HashMisses = pGia->nHashMiss;
        Gia_ManForEachAnd( pGia, pObj, i )
            Sn_GiaProfileCount( p, i, 1, ~pObj->Value != 0 );
    }
    Gia_ManStop( pGia );
    pResult->ImportTime = Abc_Clock() - Start;
    return pClean;
}

/**Function*************************************************************

  Synopsis    [Selects direct GIA construction or a MiniAIG-specific extraction.]

***********************************************************************/
static Gia_Man_t * Sn_DesignToGiaImpl( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult,
    int fContext, sn_blast2_stats_t * pReport )
{
    Sn_GiaResult_t Result = {{0}};
    Sn_GiaBlocks_t Blocks = {0};
    sn_blast_options_t Options;
    Gia_Man_t * pGia;
    Mini_Aig_t * pMini;
    abctime Start;
    if ( pResult ) memset(pResult, 0, sizeof(*pResult));
    if ( pReport ) memset(pReport, 0, sizeof(*pReport));
    if ( !pDesign || Top >= pDesign->modules.size || !pOptions || !pBoundary ||
         pBoundary->occurrences.size || pBoundary->cis.size || pBoundary->cos.size )
        return NULL;
    Options = *pOptions;
    // Raw operators, user-supplied lowering and observers can inspect MiniAIG nodes.
    if ( !Options.simple_aig && !Options.lower_operator && !Options.observe_object )
        return Sn_GiaBlastDirect(pDesign, Top, Options, pBoundary, pResult ? pResult : &Result, fContext, pReport, NULL);
    if ( Options.simple_aig && !fContext && !Options.lower_operator && !Options.observe_object )
    {
        Options.lower_operator = Sn_GiaSimpleOperator;
        Options.lower_context = &Blocks;
    }
    Start = Abc_Clock();
    pMini = fContext ? sn_design_blast2_hier_boundary_options(pDesign, Top, *pOptions, &Result.Stats, pBoundary, pReport)
                     : sn_design_blast_hier_boundary_options(pDesign, Top, Options, &Result.Stats, pBoundary);
    Result.BlastTime = Abc_Clock() - Start;
    pGia = NULL;
    if ( pMini )
    {
        Result.MiniAnds = Mini_AigAndNum(pMini) + Blocks.nExtra;
        Start = Abc_Clock();
        pGia = Options.simple_aig ? Sn_GiaFromSimpleMiniAig(pMini, &Blocks,
            Options.profile == Sn_GiaProfileEvent ? (Sn_GiaProfile_t *)Options.profile_context : NULL)
            : Gia_ManFromMiniAig(pMini, NULL, 0);
        Result.ImportTime = Abc_Clock() - Start;
        Mini_AigStop(pMini);
    }
    while ( Blocks.pFirst )
    {
        Sn_GiaBlock_t * pBlock = Blocks.pFirst;
        Blocks.pFirst = pBlock->pNext;
        ABC_FREE( pBlock->pOuts );
        ABC_FREE( pBlock->pFans );
        ABC_FREE( pBlock );
    }
    if ( pResult ) *pResult = Result;
    return pGia;
}

/**Function*************************************************************

  Synopsis    [Extracts a GIA using the original bit-blasting rules.]

***********************************************************************/
Gia_Man_t * Sn_DesignToGia( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult )
{
    return Sn_DesignToGiaImpl(pDesign, Top, pOptions, pBoundary, pResult, 0, NULL);
}

// Key the extraction-local cache by module ID and proven constant PI bits.
// Inline single-use variants into their nearest shared ancestor to avoid
// copying the accumulated logic at every level of a chain.
typedef struct Sn_GiaTemplate_t_
{
    Gia_Man_t * pGia;
    sn_blast_boundary_t Boundary;
    sn_blast_hier_stats_t Stats;
    int * pPoStarts;
    int First[SN_BLAST_BOUNDARY_GATE_NEXT + 1];
    int Count[SN_BLAST_BOUNDARY_GATE_NEXT + 1];
    uint32_t Reads, ReadInputs;
} Sn_GiaTemplate_t;

typedef struct Sn_GiaDef_t_
{
    sn_blast_plan_t Plan;
    Sn_GiaTemplate_t * pTemplate;
    struct Sn_GiaDef_t_ * pNext;
    struct Sn_GiaDef_t_ * pShared; // optional template from an identical leaf
    // Topological SN modules have PI object IDs 0..nPins-1.
    int nValues;
    uint8_t ** ppPins; // 0, 1, or 2 for an unknown bit. NULL for the generic plan.
    sn_vec_t Sites; // Constant bindings from the already planned parents.
    sn_module_id_t Id;
    uint64_t Refs;
} Sn_GiaDef_t;

typedef struct Sn_GiaCache_t_
{
    sn_blast_cache_t Driver;
    const sn_design_t * pDesign;
    Sn_GiaDef_t * pDefs;
    Vec_Int_t * vModules;
    Vec_Ptr_t * vFinished;
    Vec_Str_t * vKey;
    struct Sn_GiaUse_t_ ** ppBins; // Borrowed frames in the current destination GIA only.
    uint32_t nBins;
    Sn_GiaResult_t * pResult;
} Sn_GiaCache_t;

typedef struct Sn_GiaUse_t_
{
    sn_blast_hier_frame_t Frame; // No per-SN-object arrays for this occurrence.
    Sn_GiaTemplate_t * pTemplate;
    struct Sn_GiaUse_t_ * pNext;
    uint32_t RegBase, LoopBase, PrimBase, ReadBase, GateBase;
    int * pSide, * pOuts;
    int fReady;
} Sn_GiaUse_t;

/**Function*************************************************************

  Synopsis    [Substitutes only primary inputs of the selected template.]

  Description [Primary inputs are first in a topologically ordered SN module.
               Each still has a CI slot, even when its value is known.]

***********************************************************************/
static int Sn_GiaFixedInput( void * pData, const sn_module_t * m, sn_obj_id_t Obj, uint32_t Bit )
{
    Sn_GiaDef_t * d = (Sn_GiaDef_t *)pData;
    if ( m->id != d->Id || sn_obj_type(m, Obj) != SN_PI ) return -1;
    return d->ppPins[Obj][Bit] == 2 ? -1 : d->ppPins[Obj][Bit];
}

/**Function*************************************************************

  Synopsis    [Traces a constant through wiring and enclosing template inputs.]

  Description [Stop at explicit loop cuts. Their values are independent
               terminals in the extracted GIA, even with constant drivers.]

***********************************************************************/
static int Sn_GiaBoundBit( const Sn_GiaDef_t * d, const sn_module_t * m, sn_obj_id_t Obj, uint32_t Bit )
{
    for ( ;; )
    {
        sn_obj_type_t Type = sn_obj_type(m, Obj);
        int Value;
        if ( Type == SN_PI ) return d->ppPins ? d->ppPins[Obj][Bit] : 2;
        if ( Type == SN_LOOP_OUT || Type == SN_LOOP_IN ) return 2;
        Value = sn_wire_constant_step(m, &Obj, &Bit);
        if ( Value != 2 ) return Value < 0 ? 2 : Value;
    }
}

/**Function*************************************************************

  Synopsis    [Collects the constant input bits of one instance.]

  Description [The key stores no GIA literals from the parent. Skip whole
               unknown words and leave a fully variable key empty.]

***********************************************************************/
static int Sn_GiaKey( Vec_Str_t * vKey, const Sn_GiaDef_t * d, const sn_module_t * m, sn_obj_id_t Inst )
{
    uint32_t i, k, nPins = sn_obj_fanin_count(m, Inst);
    int n = 0;
    Vec_StrClear( vKey );
    for ( i = 0; i < nPins; ++i )
    {
        sn_obj_id_t Fan = sn_obj_fanin(m, Inst, i);
        uint32_t Width = sn_obj_width(m, Fan);
        if ( Width > (uint32_t)(GIA_NONE - n) ) return 0;
        if ( d->ppPins || sn_obj_type(m, Fan) != SN_PI )
            for ( k = 0; k < Width; ++k )
            {
                int Value = Sn_GiaBoundBit(d, m, Fan, k);
                if ( Value == 2 ) continue;
                Vec_StrFillExtra( vKey, n+(int)k, 2 );
                Vec_StrPush( vKey, (char)Value );
            }
        n += (int)Width;
    }
    if ( !Vec_StrSize(vKey) ) return 0;
    Vec_StrFillExtra( vKey, n, 2 );
    return n;
}

/**Function*************************************************************

  Synopsis    [Creates a plan with the selected constant inputs.]

***********************************************************************/
static Sn_GiaDef_t * Sn_GiaVariant( Sn_GiaDef_t * base, const sn_module_t * m, Vec_Str_t * vKey )
{
    size_t i, nPins = m->type_objects[SN_PI].size;
    Sn_GiaDef_t * v = ABC_CALLOC( Sn_GiaDef_t, 1 );
    if ( !v ) return NULL;
    v->ppPins = ABC_ALLOC( uint8_t *, nPins );
    if ( !v->ppPins || !(v->ppPins[0] = ABC_ALLOC(uint8_t, Vec_StrSize(vKey))) )
    {
        ABC_FREE(v->ppPins);
        ABC_FREE(v);
        return NULL;
    }
    memcpy( v->ppPins[0], Vec_StrArray(vKey), Vec_StrSize(vKey) );
    for ( i = 1; i < nPins; ++i )
        v->ppPins[i] = v->ppPins[i-1] + sn_obj_width(m, (sn_obj_id_t)(i-1));
    v->Id = m->id;
    v->nValues = Vec_StrSize(vKey);
    v->pNext = base->pNext;
    return base->pNext = v;
}

typedef struct Sn_GiaSite_t_
{
    Sn_GiaDef_t * pParent;
    size_t Index;
    uint64_t Hash;
} Sn_GiaSite_t;

/**Function*************************************************************

  Synopsis    [Groups instance sites by the fingerprint of their bindings.]

***********************************************************************/
static int Sn_GiaSiteCompare( const void * a, const void * b )
{
    uint64_t x = ((const Sn_GiaSite_t *)a)->Hash, y = ((const Sn_GiaSite_t *)b)->Hash;
    return (x > y) - (x < y);
}

/**Function*************************************************************

  Synopsis    [Gives the four most frequent repeated bindings priority.]

  Description [All callers have been planned. Rank by frequency with a
               deterministic tie break. Keep only a fingerprint per site
               and check every bit before assigning a specialized plan.
               A collision can only lose an opportunity for reuse.]

***********************************************************************/
static void Sn_GiaSelect( sn_blast_hier_t * p, Sn_GiaDef_t * base, const sn_module_t * m )
{
    Sn_GiaCache_t * c = (Sn_GiaCache_t *)p->cache;
    Sn_GiaSite_t * a = sn_vec_data(Sn_GiaSite_t, &base->Sites);
    struct { size_t Start, Count; } Best[4] = {{0, 0}};
    size_t n = base->Sites.size, i, j, k;
    if ( !n ) return;
    if ( n > 1 ) qsort(a, n, sizeof(*a), Sn_GiaSiteCompare);
    for ( i = 0; i < n; i = j )
    {
        for ( j = i+1; j < n && a[j].Hash == a[i].Hash; ++j ) {}
        // A single use needs no template. With a spare plan we can still
        // pass its constants to children of an inlined wrapper.
        if ( j-i == 1 && !m->type_objects[SN_INST].size &&
             !(p->options.structural_reuse && base->Refs == 1 && m->obj_types.size <= 512) ) continue;
        for ( k = 4; k && j-i > Best[k-1].Count; --k )
            if ( k < 4 ) Best[k] = Best[k-1];
        if ( k < 4 ) { Best[k].Start = i; Best[k].Count = j-i; }
    }
    for ( k = 0; k < 4 && Best[k].Count; ++k )
    {
        Sn_GiaDef_t * v = NULL;
        for ( i = Best[k].Start; i < Best[k].Start + Best[k].Count; ++i )
        {
            Sn_GiaDef_t * d = a[i].pParent;
            const sn_module_t * parent = sn_design_get_module_const(p->design, d->Id);
            sn_obj_id_t Inst = sn_vec_at(sn_obj_id_t, &parent->type_objects[SN_INST], a[i].Index);
            int Size = Sn_GiaKey(c->vKey, d, parent, Inst);
            if ( !Size ) continue;
            if ( n == 1 && !m->type_objects[SN_INST].size && Size > 4096 ) continue;
            if ( !v && !(v = Sn_GiaVariant(base, m, c->vKey)) ) break;
            if ( memcmp(v->ppPins[0], Vec_StrArray(c->vKey), Size) ) continue;
            d->Plan.children[a[i].Index] = &v->Plan;
            ++v->Refs;
            --base->Refs;
        }
    }
    // Inline occasional overflow bindings to retain the arithmetic rules.
    // Bound the number of full frames and never expand a subtree this way.
    if ( !m->type_objects[SN_INST].size && n <= 32 )
        for ( i = 0; i < n; ++i )
        {
            sn_blast_plan_t ** pp = &a[i].pParent->Plan.children[a[i].Index];
            if ( *pp != &base->Plan ) continue;
            *pp = NULL;
            --base->Refs;
        }
    sn_vec_destroy(&base->Sites);
}

/**Function*************************************************************

  Synopsis    [Orders reachable definitions with children before parents.]

***********************************************************************/
static int Sn_GiaOrder( sn_blast_hier_t * p, sn_module_id_t Id )
{
    Sn_GiaCache_t * c = (Sn_GiaCache_t *)p->cache;
    const sn_module_t * m = sn_design_get_module_const(p->design, Id);
    size_t i;
    if ( p->cache->active[Id] ) return p->cache->active[Id] == 2;
    p->cache->active[Id] = 1;
    for ( i = 0; i < m->type_objects[SN_INST].size; ++i )
    {
        sn_obj_id_t Inst = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], i);
        if ( !sn_blast_hier_is_abstract_inst(p, m, Inst) && !Sn_GiaOrder(p, sn_inst_module_id(m, Inst)) )
            return 0;
    }
    p->cache->active[Id] = 2;
    Vec_IntPush(c->vModules, (int)Id);
    return 1;
}

/**Function*************************************************************

  Synopsis    [Propagates constant bindings from all parents to each child.]

***********************************************************************/
static int Sn_GiaPlan( sn_blast_hier_t * p, sn_module_id_t Top, Vec_Ptr_t * vOrder )
{
    Sn_GiaCache_t * c = (Sn_GiaCache_t *)p->cache;
    int Id, j;
    if ( !Sn_GiaOrder(p, Top) ) return 0;
    c->pDefs[Top].Refs = 1;
    Vec_IntForEachEntryReverse( c->vModules, Id, j )
    {
        const sn_module_t * m = sn_design_get_module_const(p->design, Id);
        Sn_GiaDef_t * d = c->pDefs + Id;
        p->cache->active[Id] = 0;
        d->Id = Id;
        Sn_GiaSelect(p, d, m);
        for ( ; d; d = d->pNext )
        {
            size_t i;
            if ( !d->Refs ) continue;
            if ( d->Refs > 1 ) Vec_PtrPush(vOrder, d);
            if ( !m->type_objects[SN_INST].size ) continue;
            d->Plan.children = ABC_CALLOC( sn_blast_plan_t *, m->type_objects[SN_INST].size );
            if ( !d->Plan.children ) return 0;
            for ( i = 0; i < m->type_objects[SN_INST].size; ++i )
            {
                sn_obj_id_t Inst = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], i);
                Sn_GiaDef_t * v = c->pDefs + sn_inst_module_id(m, Inst);
                Sn_GiaSite_t * s;
                int k, Size;
                if ( sn_blast_hier_is_abstract_inst(p, m, Inst) ) continue;
                d->Plan.children[i] = &v->Plan;
                ++v->Refs;
                Size = Sn_GiaKey(c->vKey, d, m, Inst);
                if ( !Size ) continue;
                if ( !sn_vec_try_reserve_raw(&v->Sites, sizeof(*s), v->Sites.size+1) ) return 0;
                s = sn_vec_push(Sn_GiaSite_t, &v->Sites);
                s->pParent = d;
                s->Index = i;
                s->Hash = UINT64_C(14695981039346656037);
                for ( k = 0; k < Size; ++k )
                    s->Hash = (s->Hash ^ (unsigned)Vec_StrEntry(c->vKey, k)) * UINT64_C(1099511628211);
            }
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Groups single-use leaf definitions across module IDs.]

  Description [Use one generic or constant-specialized plan per leaf.
               Match all constant PI assignments before sharing. Build
               shared leaves first and rebind every occurrence separately.]

***********************************************************************/
static void Sn_GiaShareLeaves( Sn_GiaCache_t * p, sn_module_id_t Top, Vec_Ptr_t * vOrder )
{
    st__table * pClasses = st__init_table(Sn_StructCompare, Sn_StructHash);
    int Id, i;
    Vec_IntForEachEntry(p->vModules, Id, i)
    {
        Sn_GiaDef_t * d = p->pDefs + Id, * r;
        const sn_module_t * m;
        sn_module_id_t Rep;
        if ( !d->Refs && d->pNext ) d = d->pNext;
        if ( (sn_module_id_t)Id == Top || d->Refs != 1 || d->pNext || d->Plan.children ) continue;
        m = sn_design_get_module_const(p->pDesign, Id);
        Rep = Sn_StructFind(pClasses, m, d->ppPins ? d->ppPins[0] : NULL, d->nValues);
        if ( Rep == (sn_module_id_t)Id ) continue;
        r = p->pDefs + Rep;
        if ( d->ppPins ) r = r->pNext;
        d->pShared = r;
        if ( r->Refs++ == 1 ) Vec_PtrPush(vOrder, r);
    }
    Sn_StructFree(pClasses);
}

/**Function*************************************************************

  Synopsis    [Records the consecutive terminal groups in a collapsed child.]

***********************************************************************/
static int Sn_GiaTemplateIndex( Sn_GiaTemplate_t * p, const sn_module_t * m )
{
    sn_blast_boundary_t * b = &p->Boundary;
    size_t i, k;
    int Offset = 0;
    p->pPoStarts = ABC_ALLOC( int, m->type_objects[SN_PO].size + 1 );
    if ( !p->pPoStarts ) return 0;
    for ( i = 0; i < m->type_objects[SN_PO].size; ++i )
    {
        p->pPoStarts[i] = Offset;
        Offset += sn_obj_width(m, sn_vec_at(sn_obj_id_t, &m->type_objects[SN_PO], i));
    }
    p->pPoStarts[i] = Offset;
    for ( k = 0; k < 2; ++k )
    {
        sn_vec_t * v = k ? &b->cos : &b->cis;
        for ( i = 0; i < v->size; ++i )
        {
            int Kind = sn_vec_at(sn_blast_boundary_bit_t, v, i).kind;
            if ( !p->Count[Kind] ) p->First[Kind] = (int)i;
            if ( (size_t)(p->First[Kind] + p->Count[Kind]) != i ) return 0;
            ++p->Count[Kind];
        }
    }
    // An opaque instance may have no inputs or no outputs. Its empty
    // range still starts just after the preceding class of terminals.
    p->First[SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT] = (int)p->Stats.primary_input_bits
        + p->Count[SN_BLAST_BOUNDARY_MEMORY_OUTPUT];
    p->First[SN_BLAST_BOUNDARY_PRIMITIVE_INPUT] = Offset + (int)p->Stats.register_control_bits
        + p->Count[SN_BLAST_BOUNDARY_MEMORY_INPUT];
    return 1;
}

/**Function*************************************************************

  Synopsis    [Splices occurrence descriptors at the original instance position.]

  Description [Every use gets fresh boundary owners and state. Marker entries
               defer the final terminal indices until the ordinary driver
               reaches each class of inputs or outputs.]

***********************************************************************/
static sn_blast_hier_frame_t * Sn_GiaAttach( sn_blast_hier_frame_t * pParent, sn_obj_id_t Inst, sn_blast_plan_t * pPlan )
{
    sn_blast_hier_t * h = pParent->hierarchy;
    Sn_GiaCache_t * p = (Sn_GiaCache_t *)h->cache;
    Sn_GiaDef_t * site = (Sn_GiaDef_t *)pPlan;
    Sn_GiaDef_t * d = site->pShared ? site->pShared : site;
    Sn_GiaTemplate_t * t = d->pTemplate;
    Sn_GiaUse_t * u;
    sn_blast_boundary_t * b = h->boundary;
    size_t i, nSide, nWords;
    if ( !t || h->hash.failed ) return NULL;
    nSide = t->Boundary.cis.size - t->Stats.primary_input_bits;
    nWords = nSide + t->Boundary.cos.size;
    if ( t->Boundary.occurrences.size >= SN_INVALID_ID - b->occurrences.size ||
         t->Boundary.primitives.size >= SN_INVALID_ID - b->primitives.size ||
         t->Boundary.registers.size >= SN_INVALID_ID - b->registers.size ||
         t->Boundary.loops.size >= SN_INVALID_ID - b->loops.size ||
         nWords > (SIZE_MAX - sizeof(*u))/sizeof(int) ||
         !(u = (Sn_GiaUse_t *)calloc(1, sizeof(*u) + sizeof(int) * nWords)) )
    {
        h->hash.failed = true;
        return NULL;
    }
    ++p->pResult->Instances;
    if ( !nSide ) ++p->nBins;
    if ( --d->Refs == 0 )
        Vec_PtrPush( p->vFinished, d );
    u->pTemplate = t;
    u->Frame.hierarchy = h;
    u->Frame.parent = pParent;
    u->Frame.parent_inst = Inst;
    u->Frame.occurrence = h->occurrence_count;
    u->pSide = (int *)(u + 1);
    u->pOuts = u->pSide + nSide;
    u->RegBase = (uint32_t)b->registers.size;
    u->LoopBase = (uint32_t)b->loops.size;
    u->PrimBase = (uint32_t)b->primitives.size;
    u->ReadBase = p->Driver.reads;
    u->GateBase = p->Driver.cells;
    p->Driver.reads += t->Reads;
    p->Driver.read_inputs += t->ReadInputs;
    p->Driver.cells += t->Count[SN_BLAST_BOUNDARY_GATE_STATE] / 3;
    for ( i = 0; i < t->Boundary.occurrences.size; ++i )
    {
        sn_blast_occurrence_t * e = sn_vec_push(sn_blast_occurrence_t, &b->occurrences);
        *e = sn_vec_at(sn_blast_occurrence_t, &t->Boundary.occurrences, i);
        e->parent_occurrence = i ? e->parent_occurrence + u->Frame.occurrence : pParent->occurrence;
        if ( !i )
        {
            e->parent_inst = Inst;
            e->module = site->Id;
        }
    }
    h->occurrence_count = (uint32_t)b->occurrences.size;
    for ( i = 0; i < t->Boundary.primitives.size; ++i )
    {
        sn_blast_primitive_t * e = sn_vec_push(sn_blast_primitive_t, &b->primitives);
        *e = sn_vec_at(sn_blast_primitive_t, &t->Boundary.primitives, i);
        e->occurrence += u->Frame.occurrence;
    }
    for ( i = 0; i < t->Boundary.registers.size; ++i )
    {
        sn_blast_register_t * e = sn_vec_push(sn_blast_register_t, &b->registers);
        *e = sn_vec_at(sn_blast_register_t, &t->Boundary.registers, i);
        e->occurrence += u->Frame.occurrence;
    }
    for ( i = 0; i < t->Boundary.loops.size; ++i )
    {
        sn_blast_loop_t * e = sn_vec_push(sn_blast_loop_t, &b->loops);
        *e = sn_vec_at(sn_blast_loop_t, &t->Boundary.loops, i);
        e->occurrence += u->Frame.occurrence;
    }
    if ( t->Boundary.primitives.size )
        sn_blast_hier_add_object(&h->abstract_insts, &u->Frame, SN_INVALID_ID);
    if ( t->Boundary.registers.size )
        sn_blast_hier_add_object(&h->registers, &u->Frame, SN_INVALID_ID);
    if ( t->Boundary.loops.size )
        sn_blast_hier_add_object(&h->loops, &u->Frame, SN_INVALID_ID);
    if ( t->Reads )
        sn_blast_hier_add_object(&h->memory_reads, &u->Frame, SN_INVALID_ID);
    if ( (uint32_t)t->Count[SN_BLAST_BOUNDARY_MEMORY_INPUT] > t->ReadInputs )
        sn_blast_hier_add_object(&h->memory_writes, &u->Frame, SN_INVALID_ID)->port_order = 1;
    if ( t->Count[SN_BLAST_BOUNDARY_GATE_STATE] )
        sn_blast_hier_add_object(&h->sequential_gates, &u->Frame, SN_INVALID_ID);
    h->stats.flop_bits += t->Stats.flop_bits;
    h->stats.register_control_bits += t->Stats.register_control_bits;
    h->stats.memory_count += t->Stats.memory_count;
    h->stats.multiplier_count += t->Stats.multiplier_count;
    h->stats.abstraction_input_bits += t->Stats.abstraction_input_bits;
    h->stats.abstraction_output_bits += t->Stats.abstraction_output_bits;
    return &u->Frame;
}

/**Function*************************************************************

  Synopsis    [Binds the side terminals of a cached occurrence in native order.]

***********************************************************************/
static void Sn_GiaTerminals( sn_blast_hier_object_t Entry, sn_blast_boundary_kind_t Kind )
{
    sn_blast_hier_frame_t * f = Entry.frame;
    Sn_GiaUse_t * u = (Sn_GiaUse_t *)f;
    Sn_GiaTemplate_t * t = u->pTemplate;
    sn_blast_hier_t * h = f->hierarchy;
    sn_blast_boundary_t * b = h->boundary;
    int fCi = Kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT || Kind == SN_BLAST_BOUNDARY_GATE_STATE ||
              Kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT ||
              Kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT || Kind == SN_BLAST_BOUNDARY_REG_OUTPUT;
    sn_vec_t * v = fCi ? &b->cis : &b->cos;
    sn_vec_t * w = fCi ? &t->Boundary.cis : &t->Boundary.cos;
    uint32_t Owner, Shift = (uint32_t)v->size - t->First[Kind];
    size_t i, k, First = t->First[Kind], Count = t->Count[Kind];
    if ( Kind == SN_BLAST_BOUNDARY_MEMORY_INPUT || Kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT )
    {
        // All memory reads precede all writes, even across sibling subtrees.
        Owner = 0;
        if ( !fCi && Entry.port_order )
            First += t->ReadInputs, Count -= t->ReadInputs;
        else if ( !fCi )
            Count = t->ReadInputs;
    }
    else if ( Kind == SN_BLAST_BOUNDARY_GATE_STATE || Kind == SN_BLAST_BOUNDARY_GATE_NEXT )
        Owner = u->GateBase;
    else if ( Kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT || Kind == SN_BLAST_BOUNDARY_PRIMITIVE_INPUT )
    {
        Owner = u->PrimBase;
        for ( i = 0; i < t->Boundary.primitives.size; ++i )
        {
            sn_blast_primitive_t * e = &sn_vec_at(sn_blast_primitive_t, &b->primitives, Owner+i);
            if ( fCi ) e->ci_begin += Shift;
            else e->co_begin += Shift;
        }
    }
    else if ( Kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT || Kind == SN_BLAST_BOUNDARY_LOOP_INPUT )
    {
        Owner = u->LoopBase;
        if ( !fCi )
            for ( i = 0; i < t->Boundary.loops.size; ++i )
                sn_vec_at(sn_blast_loop_t, &b->loops, Owner+i).co_begin += Shift;
    }
    else
    {
        Owner = u->RegBase;
        for ( i = 0; i < t->Boundary.registers.size; ++i )
        {
            sn_blast_register_t * e = &sn_vec_at(sn_blast_register_t, &b->registers, Owner+i);
            if ( fCi ) e->ci_begin += Shift;
            else if ( Kind == SN_BLAST_BOUNDARY_REG_INPUT ) e->co_begin += Shift;
            else
                for ( k = 0; k < SN_REG_FANIN_COUNT; ++k )
                    if ( e->control_co_begin[k] != SN_INVALID_ID ) e->control_co_begin[k] += Shift;
        }
    }
    for ( i = 0; i < Count; ++i )
    {
        size_t j = First + i;
        sn_blast_boundary_bit_t * e = sn_vec_push(sn_blast_boundary_bit_t, v);
        *e = sn_vec_at(sn_blast_boundary_bit_t, w, j);
        e->signal.occurrence += f->occurrence;
        e->owner += Owner;
        if ( Kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT ) e->port += u->ReadBase;
        if ( fCi )
            u->pSide[j - t->Stats.primary_input_bits] = sn_blast_hier_ci(h);
        else
            sn_blast_hier_co(h, u->pOuts[j]);
    }
}

/**Function*************************************************************

  Synopsis    [Finds an earlier use with the same template and ordered inputs.]

  Description [All frames are attached before evaluation. The parent fanin
               words and each use's output array stay valid until this GIA
               is finished, so the table needs no copies of either vector.
               Fresh side CIs always distinguish state, cuts and boxes.]

***********************************************************************/
static Sn_GiaUse_t * Sn_GiaMatch( Sn_GiaCache_t * p, Sn_GiaUse_t * u )
{
    sn_blast_ctx_t * c = &u->Frame.parent->blast;
    sn_obj_id_t Inst = u->Frame.parent_inst;
    uint32_t i, k, n = sn_obj_fanin_count(c->module, Inst);
    unsigned Key = sn_inst_module_id(c->module, Inst);
    Sn_GiaUse_t * v;
    if ( p->nBins < 2 || u->pTemplate->Boundary.cis.size != u->pTemplate->Stats.primary_input_bits )
        return NULL;
    if ( !p->ppBins && !(p->ppBins = ABC_CALLOC(Sn_GiaUse_t *, p->nBins)) )
    {
        p->nBins = 0;
        return NULL;
    }
    for ( i = 0; i < n; ++i )
    {
        sn_obj_id_t Fan = sn_obj_fanin(c->module, Inst, i);
        for ( k = 0; k < sn_obj_width(c->module, Fan); ++k )
            Key = (Key ^ (unsigned)c->bits[Fan][k]) * 16777619u;
    }
    Key = (Key ^ (Key >> 16)) % p->nBins;
    for ( v = p->ppBins[Key]; v; v = v->pNext )
    {
        sn_blast_ctx_t * b = &v->Frame.parent->blast;
        if ( v->pTemplate != u->pTemplate ) continue;
        for ( i = 0; i < n; ++i )
        {
            sn_obj_id_t Fan = sn_obj_fanin(c->module, Inst, i);
            sn_obj_id_t Other = sn_obj_fanin(b->module, v->Frame.parent_inst, i);
            if ( memcmp(c->bits[Fan], b->bits[Other], sizeof(int) * sn_obj_width(c->module, Fan)) ) break;
        }
        if ( i == n ) return v;
    }
    u->pNext = p->ppBins[Key];
    p->ppBins[Key] = u;
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Replays a child once per distinct binding in the destination GIA.]

  Description [Evaluate all fanins before touching the template's Value fields.
               Another instance of the same definition may be upstream. Only
               reuse saved literals with equal bindings in the very same GIA.]

***********************************************************************/
static void Sn_GiaExpand( sn_blast_hier_frame_t * f )
{
    Sn_GiaUse_t * u = (Sn_GiaUse_t *)f;
    Sn_GiaTemplate_t * t = u->pTemplate;
    Sn_GiaCache_t * p = (Sn_GiaCache_t *)f->hierarchy->cache;
    sn_blast_ctx_t * c = &f->parent->blast;
    Gia_Man_t * g = t->pGia;
    Gia_Obj_t * o;
    uint32_t i, k, n = sn_obj_fanin_count(c->module, f->parent_inst);
    Sn_GiaUse_t * v;
    int j, Index = 0;
    sn_obj_type_t Prev = SN_NONE;
    if ( u->fReady || *c->failed ) return;
    if ( c->options.profile ) Prev = c->options.profile(c, SN_INST, true);
    for ( i = 0; i < n; ++i )
        sn_blast_eval(c, sn_obj_fanin(c->module, f->parent_inst, i));
    if ( *c->failed ) goto done;
    v = Sn_GiaMatch(p, u);
    if ( v )
    {
        ++p->pResult->Matches;
        u->pOuts = v->pOuts;
        u->fReady = 1;
        goto done;
    }
    ++p->pResult->Replays;
    for ( i = 0; i < n; ++i )
    {
        sn_obj_id_t Fan = sn_obj_fanin(c->module, f->parent_inst, i);
        for ( k = 0; k < sn_obj_width(c->module, Fan); ++k )
            Gia_ManCi(g, Index++)->Value = c->bits[Fan][k];
    }
    assert( Index == (int)t->Stats.primary_input_bits );
    for ( j = Index; j < Gia_ManCiNum(g); ++j )
        Gia_ManCi(g, j)->Value = u->pSide[j-Index];
    Gia_ManConst0(g)->Value = 0;
    Gia_ManForEachAnd( g, o, j )
    {
        Gia_Man_t * pDest = (Gia_Man_t *)c->hash->target->data;
        if ( Gia_ManObjNum(pDest) >= GIA_NONE )
        {
            *c->failed = true;
            goto done;
        }
        o->Value = Gia_ManHashAnd(pDest, Gia_ObjFanin0Copy(o), Gia_ObjFanin1Copy(o));
    }
    Gia_ManForEachCo( g, o, j )
        u->pOuts[j] = Gia_ObjFanin0Copy(o);
    u->fReady = 1;
done:
    if ( c->options.profile ) c->options.profile(c, Prev, false);
}

/**Function*************************************************************

  Synopsis    [Returns the requested word of a cached multi-output instance.]

***********************************************************************/
static int * Sn_GiaOutput( sn_blast_hier_frame_t * f, uint32_t Port )
{
    Sn_GiaUse_t * u = (Sn_GiaUse_t *)f;
    int * pStarts = u->pTemplate->pPoStarts;
    int Width = pStarts[Port+1] - pStarts[Port];
    int * pBits = sn_blast_alloc_bits(Width);
    Sn_GiaExpand(f);
    sn_blast_copy(pBits, u->pOuts + pStarts[Port], Width);
    return pBits;
}

/**Function*************************************************************

  Synopsis    [Drops a template after its last parent has consumed it.]

***********************************************************************/
static void Sn_GiaTemplateFree( Sn_GiaDef_t * d )
{
    Sn_GiaTemplate_t * t = d->pTemplate;
    if ( !t ) return;
    sn_blast_boundary_destroy(&t->Boundary);
    Gia_ManStopP(&t->pGia);
    ABC_FREE(t->pPoStarts);
    ABC_FREE(d->pTemplate);
}

/**Function*************************************************************

  Synopsis    [Collapses a selected hierarchy from shared children to root.]

***********************************************************************/
Gia_Man_t * Sn_DesignToGiaCached( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult )
{
    Sn_GiaResult_t Result = {{0}};
    Sn_GiaCache_t Cache;
    sn_blast_hier_t Plan;
    sn_blast_options_t Options;
    Vec_Ptr_t * vOrder;
    Sn_GiaDef_t * d;
    Gia_Man_t * pGia = NULL;
    abctime Start = Abc_Clock();
    size_t n;
    int i, Id;
    if ( !pResult ) pResult = &Result;
    memset(pResult, 0, sizeof(*pResult));
    // Keep latch modules opaque. Flattening can split register terminals
    // around loop cuts, violating the contiguous ranges in Sn_GiaTemplateIndex.
    if ( !pDesign || Top >= pDesign->modules.size || !pBoundary || !pOptions ||
         pBoundary->occurrences.size || pBoundary->cis.size || pBoundary->cos.size ||
         pOptions->simple_aig || pOptions->lower_operator || pOptions->observe_object ||
         pOptions->cut_instance || pOptions->raw_state || pOptions->abstract_instances ||
         pOptions->verification_modules || pOptions->flatten_latch_modules ||
         pOptions->port_constant || pOptions->abstract_mul_operators )
        return NULL;
    memset(&Cache, 0, sizeof(Cache));
    Cache.pDesign = pDesign;
    Cache.Driver.attach = Sn_GiaAttach;
    Cache.Driver.output = Sn_GiaOutput;
    Cache.Driver.expand = Sn_GiaExpand;
    Cache.Driver.terminals = Sn_GiaTerminals;
    Cache.pResult = pResult;
    if ( !sn_blast_hier_preflight(pDesign, Top, *pOptions, &Cache.Driver.sampled_cells) )
        return NULL;
    memset(&Plan, 0, sizeof(Plan));
    Plan.design = pDesign;
    Plan.options = *pOptions;
    Plan.cache = &Cache.Driver;
    n = pDesign->modules.size;
    Cache.Driver.active = ABC_CALLOC( uint8_t, n );
    Cache.Driver.shifts = ABC_CALLOC( sn_shift_use_t *, n );
    Cache.pDefs = ABC_CALLOC( Sn_GiaDef_t, n );
    Cache.vModules = Vec_IntAlloc( 32 );
    Cache.vFinished = Vec_PtrAlloc( 16 );
    Cache.vKey = Vec_StrAlloc( 64 );
    vOrder = Vec_PtrAlloc( 32 );
    if ( !Cache.Driver.active || !Cache.Driver.shifts || !Cache.pDefs ) goto cleanup;
    if ( !Sn_GiaPlan(&Plan, Top, vOrder) ) goto cleanup;
    if ( pOptions->structural_reuse ) Sn_GiaShareLeaves(&Cache, Top, vOrder);
    pResult->Definitions = Vec_IntSize(Cache.vModules);
    Options = *pOptions;
    Options.profile = NULL;
    Options.profile_context = NULL;
    Vec_PtrForEachEntryReverse( Sn_GiaDef_t *, vOrder, d, i )
    {
        Sn_GiaTemplate_t * t;
        Sn_GiaResult_t Local = {{0}};
        assert( d->Refs >= 2 );
        Cache.Driver.root = &d->Plan;
        Options.port_constant = d->ppPins ? Sn_GiaFixedInput : NULL;
        Options.port_context = d;
        t = d->pTemplate = ABC_CALLOC( Sn_GiaTemplate_t, 1 );
        if ( !t ) goto cleanup;
        sn_blast_boundary_init(&t->Boundary);
        t->pGia = Sn_GiaBlastDirect(pDesign, d->Id, Options, &t->Boundary, &Local, 0, NULL, &Cache.Driver);
        ABC_FREE(Cache.ppBins);
        Cache.nBins = 0;
        while ( Vec_PtrSize(Cache.vFinished) )
            Sn_GiaTemplateFree((Sn_GiaDef_t *)Vec_PtrPop(Cache.vFinished));
        t->Stats = Local.Stats;
        t->Reads = Cache.Driver.reads;
        t->ReadInputs = (uint32_t)Cache.Driver.read_inputs;
        if ( !t->pGia || !Sn_GiaTemplateIndex(t, sn_design_get_module_const(pDesign, d->Id)) ) goto cleanup;
        ++pResult->Templates;
        if ( d->ppPins ) ++pResult->Specializations;
    }
    Cache.Driver.root = &Cache.pDefs[Top].Plan;
    pGia = Sn_GiaBlastDirect(pDesign, Top, *pOptions, pBoundary, pResult, 0, NULL, &Cache.Driver);
cleanup:
    ABC_FREE(Cache.ppBins);
    Vec_IntForEachEntry( Cache.vModules, Id, i )
    {
        Sn_GiaDef_t * pNext;
        for ( d = Cache.pDefs + Id; d; d = pNext )
        {
            pNext = d->pNext;
            Sn_GiaTemplateFree(d);
            sn_vec_destroy(&d->Sites);
            ABC_FREE(d->Plan.children);
            if ( d->ppPins )
            {
                ABC_FREE(d->ppPins[0]);
                ABC_FREE(d->ppPins);
                ABC_FREE(d);
            }
        }
        if ( Cache.Driver.shifts[Id] )
            sn_shift_uses_free(Cache.Driver.shifts[Id], sn_design_get_module_const(pDesign, Id)->obj_types.size);
    }
    Vec_PtrFree(vOrder);
    Vec_IntFree(Cache.vModules);
    Vec_PtrFree(Cache.vFinished);
    Vec_StrFree(Cache.vKey);
    ABC_FREE(Cache.pDefs);
    ABC_FREE(Cache.Driver.active);
    ABC_FREE(Cache.Driver.shifts);
    pResult->BlastTime = Abc_Clock() - Start - pResult->ImportTime;
    return pGia;
}

/**Function*************************************************************

  Synopsis    [Extracts a GIA using arrival times and per-bit timing budgets.]

***********************************************************************/
Gia_Man_t * Sn_DesignToGia2( const sn_design_t * pDesign, sn_module_id_t Top,
    const sn_blast_options_t * pOptions, sn_blast_boundary_t * pBoundary, Sn_GiaResult_t * pResult,
    sn_blast2_stats_t * pReport )
{
    return Sn_DesignToGiaImpl(pDesign, Top, pOptions, pBoundary, pResult, 1, pReport);
}

/**Function*************************************************************

  Synopsis    [Returns a matching slot or inserts the next name and returns nSlots.]

  Description [Store a hash fragment and a one-based index into the two
  name vectors. Probe collisions rarely require fetching a long string.
  The full name still decides equality, regardless of prefix boundaries.]

***********************************************************************/
static size_t Sn_GiaNameSlot( Gia_Man_t * pGia, uint64_t * pSlots, size_t nSlots,
                              const char * pName, size_t Prefix, uint64_t Hash )
{
    const unsigned char * p = (const unsigned char *)pName + Prefix;
    size_t i;
    while ( *p )
        Hash = (Hash ^ *p++) * UINT64_C(1099511628211);
    i = (size_t)(Hash % nSlots);
    while ( pSlots[i] )
    {
        if ( (pSlots[i] >> 32) == (Hash >> 32) )
        {
            uint32_t Index = (uint32_t)pSlots[i] - 1, nIn = (uint32_t)Gia_ManCiNum(pGia);
            const char * pOld = (const char *)(Index < nIn ? Vec_PtrEntry(pGia->vNamesIn, (int)Index) :
                                               Vec_PtrEntry(pGia->vNamesOut, (int)(Index-nIn)));
            if ( !strcmp(pOld, pName) ) return i;
        }
        if ( ++i == nSlots ) i = 0;
    }
    pSlots[i] = (Hash & UINT64_C(0xffffffff00000000)) |
                 ((uint64_t)Vec_PtrSize(pGia->vNamesIn) + Vec_PtrSize(pGia->vNamesOut) + 1);
    return nSlots;
}

/**Function*************************************************************

  Synopsis    [Assigns unique boundary names in CI then CO order.]

***********************************************************************/
void Sn_GiaSetNames( Gia_Man_t * pGia, const sn_design_t * pDesign,
                     sn_module_id_t Top, const sn_blast_boundary_t * pBoundary, int fOmitLoops,
                     int * pNonCanonical, int * pDuplicates )
{
    size_t nNames, nSlots;
    uint64_t * pSlots, Hash = sn_name_hash("");
    uint32_t Occurrence = SN_INVALID_ID;
    sn_blast_name_t Prefix = {NULL, 0, 0};
    bool fPath = true;
    sn_name_id_t ** pStateNames = ABC_CALLOC( sn_name_id_t *, pDesign->modules.size );
    unsigned * pSuffix = NULL;
    int nNonCanonical = 0, nDuplicates = 0;
    size_t i;
    assert( pGia && (fOmitLoops || (size_t)Gia_ManCiNum(pGia) == pBoundary->cis.size) );
    assert( fOmitLoops || (size_t)Gia_ManCoNum(pGia) == pBoundary->cos.size );
    nNames = (size_t)Gia_ManCiNum(pGia) + Gia_ManCoNum(pGia);
    nSlots = nNames + nNames / 2 + 1;
    pSlots = ABC_CALLOC( uint64_t, nSlots );
    assert( pSlots );
    if ( pGia->vNamesIn )
        Vec_PtrFreeFree( pGia->vNamesIn );
    if ( pGia->vNamesOut )
        Vec_PtrFreeFree( pGia->vNamesOut );
    pGia->vNamesIn = Vec_PtrAlloc( Gia_ManCiNum(pGia) );
    pGia->vNamesOut = Vec_PtrAlloc( Gia_ManCoNum(pGia) );
    for ( i = 0; i < pBoundary->cis.size + pBoundary->cos.size; i++ )
    {
        int fCi = i < pBoundary->cis.size;
        const sn_blast_boundary_bit_t * pBit = fCi
            ? &sn_vec_at(sn_blast_boundary_bit_t, &pBoundary->cis, i)
            : &sn_vec_at(sn_blast_boundary_bit_t, &pBoundary->cos, i - pBoundary->cis.size);
        if ( fOmitLoops && (pBit->kind == SN_BLAST_BOUNDARY_LOOP_INPUT || pBit->kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT) )
            continue;
        // Consecutive boundary pins usually share the complete hierarchy.
        // Reuse its spelling, canonical flag, and incremental FNV hash.
        if ( Occurrence != pBit->signal.occurrence )
        {
            Occurrence = pBit->signal.occurrence;
            fPath = true;
            Prefix.size = 0;
            sn_blast_occurrence_path(pDesign, pBoundary, Occurrence, &Prefix, &fPath);
            Hash = sn_name_hash(Prefix.size ? Prefix.text : "");
        }
        bool fCanonical = fPath;
        char * pName = sn_blast_boundary_bit_name_buf(pDesign, pBoundary, pBit, &fCanonical, pStateNames, &Prefix);
        size_t iBase = Sn_GiaNameSlot(pGia, pSlots, nSlots, pName, Prefix.size, Hash);
        char * pUnique;
        if ( iBase != nSlots )
        {
            size_t Length = strlen(pName);
            pUnique = ABC_ALLOC( char, Length + 24 );
            memcpy(pUnique, pName, Length);
            // Resume after the last suffix tried, still checking literal names.
            if ( !pSuffix )
                pSuffix = ABC_CALLOC( unsigned, nSlots );
            if ( !pSuffix[iBase] )
                pSuffix[iBase] = 1;
            do
                snprintf( pUnique + Length, 24, "#%u", ++pSuffix[iBase] );
            while ( Sn_GiaNameSlot(pGia, pSlots, nSlots, pUnique, Prefix.size, Hash) != nSlots );
            nDuplicates++;
        }
        else pUnique = Abc_UtilStrsav(pName);
        nNonCanonical += !fCanonical;
        Vec_PtrPush( fCi ? pGia->vNamesIn : pGia->vNamesOut, pUnique );
    }
    free(Prefix.text);
    for ( i = 0; i < pDesign->modules.size; ++i )
        free( pStateNames[i] );
    ABC_FREE( pStateNames );
    ABC_FREE( pSuffix );
    ABC_FREE( pSlots );
    assert( Vec_PtrSize(pGia->vNamesIn) == Gia_ManCiNum(pGia) );
    assert( Vec_PtrSize(pGia->vNamesOut) == Gia_ManCoNum(pGia) );
    ABC_FREE( pGia->pName );
    pGia->pName = Abc_UtilStrsav(
        (char *)sn_name_get(&pDesign->names, sn_design_get_module_const(pDesign, Top)->name) );
    if ( pNonCanonical )
        *pNonCanonical = nNonCanonical;
    if ( pDuplicates )
        *pDuplicates = nDuplicates;
}

typedef struct Sn_CutContext_t_
{
    const Sn_GiaOptions_t * pOptions;
    const sn_design_t * pDesign;
    unsigned char * pModules, * pInstances;
    int fCovered;
} Sn_CutContext_t;

// Names are used solely to resolve the user's selection, never to order endpoints.
static char * Sn_GiaInstanceName( const sn_module_t * pModule, sn_obj_id_t Inst )
{
    char Buffer[32];
    const char * pName = sn_obj_name_id(pModule, Inst) == SN_INVALID_ID ? "" : sn_obj_name(pModule, Inst);
    if (*pName) return Abc_UtilStrsav((char *)pName);
    // An unnamed instance remains selectable by its module-local object ID.
    snprintf(Buffer, sizeof(Buffer), "@%u", (unsigned)Inst);
    return Abc_UtilStrsav(Buffer);
}

static bool Sn_GiaSelectInstance( void * pUser, const void * pFrame, sn_obj_id_t Inst )
{
    Sn_CutContext_t * p = (Sn_CutContext_t *)pUser;
    const sn_blast_hier_frame_t * pCurrent = (const sn_blast_hier_frame_t *)pFrame;
    const sn_module_t * pModule = pCurrent->blast.module;
    const sn_module_t * pChild = sn_design_get_module_const(p->pDesign, sn_inst_module_id(pModule, Inst));
    const char * pDefinition = NULL;
    for (size_t k = 0; k < pChild->attribute_records.size; ++k)
    {
        const sn_attribute_record_t * pRecord = &sn_vec_at(sn_attribute_record_t, &pChild->attribute_records, k);
        if (pRecord->object == SN_INVALID_ID &&
            !strcmp(sn_name_get(&p->pDesign->names, pRecord->name), "sn_source_module"))
            pDefinition = sn_name_get(&p->pDesign->names, pRecord->value);
    }
    char * pPattern;
    int i, Selected = 0;
    if ( p->pOptions->vModules )
        Vec_PtrForEachEntry(char *, p->pOptions->vModules, pPattern, i)
            if ( !strcmp(pPattern, sn_name_get(&p->pDesign->names, pChild->name)) ||
                 (pDefinition && !strcmp(pPattern, pDefinition)) )
                p->pModules[i] = 1, Selected = 1;
    if ( p->pOptions->vInstances )
    {
        Vec_Ptr_t * vChain = Vec_PtrAlloc(8);
        const sn_blast_hier_frame_t * pWalk = pCurrent;
        char * pLeaf = Sn_GiaInstanceName(pModule, Inst);
        size_t Length = strlen(pLeaf) + 2;
        char * pPath;
        while ( pWalk->parent )
        {
            char * pName = Sn_GiaInstanceName(pWalk->parent->blast.module, pWalk->parent_inst);
            Vec_PtrPush(vChain, (void *)pName);
            Length += strlen(pName) + 1;
            pWalk = pWalk->parent;
        }
        const char * pRoot = sn_name_get(&p->pDesign->names, pWalk->blast.module->name);
        Length += strlen(pRoot);
        pPath = ABC_ALLOC(char, Length);
        strcpy(pPath, pRoot);
        for ( i = Vec_PtrSize(vChain) - 1; i >= 0; --i )
        { strcat(pPath, "/"); strcat(pPath, (char *)Vec_PtrEntry(vChain, i)); }
        strcat(pPath, "/");
        strcat(pPath, pLeaf);
        Vec_PtrForEachEntry(char *, p->pOptions->vInstances, pPattern, i)
            if ( !strcmp(pPattern, pPath) || !strcmp(pPattern, pPath + strlen(pRoot) + 1) )
                p->pInstances[i] = 1, Selected = 1;
        ABC_FREE(pPath);
        ABC_FREE(pLeaf);
        Vec_PtrForEachEntry(char *, vChain, pPattern, i) ABC_FREE(pPattern);
        Vec_PtrFree(vChain);
    }
    // An ancestor cut subsumes descendant selections, but still validate those paths: typos must not be hidden.
    int Pending = 0;
    for (i = 0; p->pOptions->vModules && i < Vec_PtrSize(p->pOptions->vModules); ++i)
        Pending |= !p->pModules[i];
    for (i = 0; p->pOptions->vInstances && i < Vec_PtrSize(p->pOptions->vInstances); ++i)
        Pending |= !p->pInstances[i];
    if ((Selected || p->fCovered) && Pending)
    {
        sn_blast_hier_frame_t Child;
        int Saved = p->fCovered;
        memset(&Child, 0, sizeof(Child));
        Child.parent = (sn_blast_hier_frame_t *)pCurrent;
        Child.parent_inst = Inst;
        Child.blast.module = pChild;
        p->fCovered = 1;
        for (size_t k = 0; k < pChild->type_objects[SN_INST].size; ++k)
            Sn_GiaSelectInstance(p, &Child, sn_vec_at(sn_obj_id_t, &pChild->type_objects[SN_INST], k));
        p->fCovered = Saved;
    }
    return Selected != 0;
}

static void Sn_GiaDescribeObject( Vec_Int_t * v, const sn_module_t * p, sn_obj_id_t Obj )
{
    Vec_IntPush(v, sn_obj_type(p, Obj));
    Vec_IntPush(v, sn_obj_width(p, Obj));
    Vec_IntPush(v, sn_obj_is_signed(p, Obj));
    Vec_IntPush(v, sn_obj_fanin_count(p, Obj));
    for ( uint32_t k = 0; k < sn_obj_fanin_count(p, Obj); ++k )
    {
        sn_obj_id_t In = sn_obj_fanin(p, Obj, k);
        Vec_IntPush(v, In == SN_INVALID_ID ? -1 : (int)sn_obj_width(p, In));
        Vec_IntPush(v, In == SN_INVALID_ID ? -1 : (int)sn_obj_is_signed(p, In));
    }
}

typedef struct Sn_CutOrder_t_ { uint32_t Index, Ci, Co; } Sn_CutOrder_t;
static int Sn_GiaCompareCutOrder( const void * pLeft, const void * pRight )
{
    const Sn_CutOrder_t * p = (const Sn_CutOrder_t *)pLeft, * q = (const Sn_CutOrder_t *)pRight;
    if (p->Ci != q->Ci) return (p->Ci > q->Ci) - (p->Ci < q->Ci);
    if (p->Co != q->Co) return (p->Co > q->Co) - (p->Co < q->Co);
    return (p->Index > q->Index) - (p->Index < q->Index);
}

// Validate only the retained hierarchy, before allocating any AIG or per-bit boundary vectors.
static int Sn_GiaPreflight( Sn_CutContext_t * p, sn_blast_hier_frame_t * pFrame, uint8_t * pModules,
                           FILE * pError )
{
    const sn_module_t * pModule = pFrame->blast.module;
    if (!pModules[pModule->id])
    {
        const char * pReason = sn_module_is_blackbox(pModule) ? "unselected black box" : NULL;
        sn_obj_id_t Obj = SN_INVALID_ID;
        // Instance-level cycles need not be logic cycles. Join their LOOP wires after
        // extraction, when output-specific dependencies are visible, and check there.
        for (size_t i = 0; !pReason && i < pModule->type_objects[SN_REG_OUT].size; ++i)
        {
            Obj = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_REG_OUT], i);
            uint32_t Flags = sn_obj_reg_flags(pModule, Obj);
            if (Flags & SN_REG_LATCH) pReason = "level-sensitive latch";
            else if (Flags & (SN_REG_RESET_ASYNC | SN_REG_SET_ASYNC)) pReason = "asynchronous flop control";
        }
        for (size_t i = 0; !pReason && i < pModule->type_objects[SN_MEM_OUT].size; ++i)
        {
            Obj = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_MEM_OUT], i);
            if (!p->pOptions->fMemory) pReason = "memory requires explicit -A mem abstraction";
            else if (sn_obj_mem_init_data(pModule, Obj) != SN_INVALID_ID)
                pReason = "initialized memory is outside the current verification contract";
        }
        for (size_t i = 0; !pReason && i < pModule->type_objects[SN_GATE].size; ++i)
        {
            Obj = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_GATE], i);
            uint32_t Cell = sn_obj_gate_id(pModule, Obj);
            if (sn_library_ff_boundary(p->pDesign->library, Cell)) pReason = "sequential library FF";
            else if (sn_library_latch_boundary(p->pDesign->library, Cell)) pReason = "sequential library latch";
        }
        if (pReason)
        {
            fprintf(pError, "SN extraction: module '%s'", sn_name_get(&p->pDesign->names, pModule->name));
            if (Obj != SN_INVALID_ID)
                fprintf(pError, ", object %u ('%s')", (unsigned)Obj,
                    sn_obj_name_id(pModule, Obj) == SN_INVALID_ID ? "unnamed" : sn_obj_name(pModule, Obj));
            fprintf(pError, ": %s; comparison not performed.\n", pReason);
            return 0;
        }
        pModules[pModule->id] = 1;
    }
    for (size_t i = 0; i < pModule->type_objects[SN_INST].size; ++i)
    {
        sn_obj_id_t Inst = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_INST], i);
        sn_blast_hier_frame_t Child;
        if (Sn_GiaSelectInstance(p, pFrame, Inst)) continue;
        memset(&Child, 0, sizeof(Child));
        Child.parent = pFrame;
        Child.parent_inst = Inst;
        Child.blast.module = sn_design_get_module_const(p->pDesign, sn_inst_module_id(pModule, Inst));
        if (!Sn_GiaPreflight(p, &Child, pModules, pError)) return 0;
    }
    return 1;
}

Gia_Man_t * Sn_DesignExtractGia( const sn_design_t * pDesign, sn_module_id_t Top,
    const Sn_GiaOptions_t * pOptions, Vec_Int_t * vDescriptor, FILE * pError )
{
    sn_blast_boundary_t Boundary;
    Sn_GiaResult_t Result;
    sn_blast_options_t Options;
    Sn_CutContext_t Context;
    Gia_Man_t * pGia = NULL;
    uint8_t * pModules;
    Sn_CutOrder_t * pCutOrder = NULL;
    sn_blast_hier_frame_t Root;
    int Good = 1;
    if ( !pError ) pError = stderr;
    if ( !pOptions || !vDescriptor || !pDesign || Top >= pDesign->modules.size ) return NULL;
    Vec_IntClear(vDescriptor);
    memset(&Context, 0, sizeof(Context));
    Context.pDesign = pDesign;
    Context.pOptions = pOptions;
    Context.pModules = ABC_CALLOC(unsigned char, pOptions->vModules ? Vec_PtrSize(pOptions->vModules) + 1 : 1);
    Context.pInstances = ABC_CALLOC(unsigned char, pOptions->vInstances ? Vec_PtrSize(pOptions->vInstances) + 1 : 1);
    Options = pOptions->Blast;
    Options.mode = SN_BLAST_SEQ;
    Options.raw_state = true;
    Options.abstract_memories = true;
    Options.abstract_mul_operators = pOptions->fMultiply != 0;
    Options.abstract_memory_primitives = Options.abstract_multipliers = Options.abstract_carries = false;
    Options.cut_instance = Sn_GiaSelectInstance;
    Options.cut_context = &Context;
    pModules = ABC_CALLOC(uint8_t, pDesign->modules.size);
    memset(&Root, 0, sizeof(Root));
    Root.blast.module = sn_design_get_module_const(pDesign, Top);
    Options.verification_modules = pModules;
    sn_blast_boundary_init(&Boundary);
    if (!Sn_GiaPreflight(&Context, &Root, pModules, pError)) goto done;
    pGia = Sn_DesignToGia(pDesign, Top, &Options, &Boundary, &Result);
    if ( !pGia ) goto done;
    if ( Boundary.loops.size )
    {
        const char * pReason = NULL;
        int CycleCi = -1, nRegs = Gia_ManRegNum(pGia);
        // Stitch the combinational transition relation. State remains in the trailing
        // CI/CO slots, unchanged; only transparent LOOP endpoints are removed.
        pGia->nRegs = 0;
        Gia_Man_t * pJoined = sn_gia_stitch_loops(pGia, &Boundary, &pReason, &CycleCi);
        Gia_ManStop(pGia);
        pGia = pJoined;
        if ( !pGia )
        {
            fprintf(pError, "SN extraction: %s; comparison not performed.\n", pReason);
            goto done;
        }
        Gia_ManSetRegNum(pGia, nRegs);
    }
    for ( int i = 0; pOptions->vModules && i < Vec_PtrSize(pOptions->vModules); ++i )
        if ( !Context.pModules[i] ) { fprintf(pError, "SN extraction: unmatched module cut '%s'.\n",
            (char *)Vec_PtrEntry(pOptions->vModules, i)); Good = 0; }
    for ( int i = 0; pOptions->vInstances && i < Vec_PtrSize(pOptions->vInstances); ++i )
        if ( !Context.pInstances[i] ) { fprintf(pError, "SN extraction: unmatched instance cut '%s'.\n",
            (char *)Vec_PtrEntry(pOptions->vInstances, i)); Good = 0; }
    Vec_IntPush(vDescriptor, (int)Result.Stats.primary_input_bits);
    Vec_IntPush(vDescriptor, (int)Result.Stats.primary_output_bits);
    Vec_IntPush(vDescriptor, Gia_ManRegNum(pGia));
    for ( size_t i = 0; i < Boundary.occurrences.size; ++i )
    {
        const sn_module_t * pModule = sn_design_get_module_const(pDesign,
            sn_vec_at(sn_blast_occurrence_t, &Boundary.occurrences, i).module);
        // Record ownership by stable memory/port ordinals, not by object IDs (which change with logic edits).
        int Count = pModule->type_objects[SN_MEM_OUT].size ? (int)pModule->obj_types.size : 0;
        Vec_Int_t * vOwners = Vec_IntStartFull(Count);
        Vec_Int_t * vPorts = Vec_IntStartFull(Count);
        for ( size_t k = 0; k < pModule->type_objects[SN_MEM_OUT].size; ++k )
        {
            sn_obj_id_t Mem = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_MEM_OUT], k);
            Vec_IntWriteEntry(vOwners, Mem, (int)k);
            for ( uint32_t j = 0; j < sn_obj_mem_write_count(pModule, Mem); ++j )
            {
                sn_obj_id_t Write = sn_obj_mem_write(pModule, Mem, j);
                Vec_IntWriteEntry(vOwners, Write, (int)k);
                Vec_IntWriteEntry(vPorts, Write, (int)j);
            }
        }
        for ( size_t k = 0; k < pModule->type_objects[SN_MEM_OUT].size; ++k )
        {
            sn_obj_id_t Mem = sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_MEM_OUT], k);
            Vec_IntPush(vDescriptor, SN_MEM_OUT);
            Vec_IntPush(vDescriptor, sn_obj_width(pModule, Mem));
            Vec_IntPush(vDescriptor, sn_obj_mem_depth(pModule, Mem));
        }
        const sn_obj_type_t Types[] = {SN_MEM_READ, SN_MEM_WRITE};
        for ( size_t t = 0; t < 2; ++t )
        {
            for ( size_t k = 0; k < pModule->type_objects[Types[t]].size; ++k )
            {
                sn_obj_id_t Obj = sn_vec_at(sn_obj_id_t, &pModule->type_objects[Types[t]], k);
                Sn_GiaDescribeObject(vDescriptor, pModule, Obj);
                sn_obj_id_t Owner = Types[t] == SN_MEM_READ ?
                    sn_obj_fanin(pModule, Obj, SN_MEM_READ_MEMORY) : Obj;
                Vec_IntPush(vDescriptor, Vec_IntEntry(vOwners, Owner));
                Vec_IntPush(vDescriptor, Types[t] == SN_MEM_READ ? (int)k : Vec_IntEntry(vPorts, Obj));
            }
        }
        Vec_IntFree(vOwners);
        Vec_IntFree(vPorts);
    }
    // Describe cuts in actual interface order, including boxes with no output bits.
    pCutOrder = ABC_ALLOC(Sn_CutOrder_t, Boundary.primitives.size);
    for (size_t i = 0; i < Boundary.primitives.size; ++i)
    {
        const sn_blast_primitive_t * pBox = &sn_vec_at(sn_blast_primitive_t, &Boundary.primitives, i);
        pCutOrder[i].Index = (uint32_t)i;
        pCutOrder[i].Ci = pBox->ci_begin;
        pCutOrder[i].Co = pBox->co_begin;
    }
    if (Boundary.primitives.size > 1)
        qsort(pCutOrder, Boundary.primitives.size, sizeof(*pCutOrder), Sn_GiaCompareCutOrder);
    for (size_t i = 0; i < Boundary.primitives.size; ++i)
    {
        const sn_blast_primitive_t * pBox = &sn_vec_at(sn_blast_primitive_t, &Boundary.primitives, pCutOrder[i].Index);
        const sn_module_t * pModule = sn_design_get_module_const(pDesign,
            sn_vec_at(sn_blast_occurrence_t, &Boundary.occurrences, pBox->occurrence).module);
        if (sn_obj_type(pModule, pBox->inst) == SN_MUL && pOptions->fMultiply)
        {
            Sn_GiaDescribeObject(vDescriptor, pModule, pBox->inst);
            continue;
        }
        // A reachable opaque boundary must have been explicitly requested.
        if ( !pBox->explicit_cut || pBox->module == SN_INVALID_ID ) { Good = 0; continue; }
        Sn_GiaDescribeObject(vDescriptor, pModule, pBox->inst);
        const sn_module_t * pChild = sn_design_get_module_const(pDesign, pBox->module);
        Vec_IntPush(vDescriptor, pChild->type_objects[SN_PO].size);
        for ( size_t k = 0; k < pChild->type_objects[SN_PO].size; ++k )
            Vec_IntPush(vDescriptor, sn_obj_width(pChild, sn_vec_at(sn_obj_id_t, &pChild->type_objects[SN_PO], k)));
    }
    if ( !Good )
    {
        fprintf(pError, "SN extraction: unsupported or incompatible state/abstraction boundary; comparison not performed.\n");
        Gia_ManStop(pGia); pGia = NULL;
        Vec_IntClear(vDescriptor);
    }
    else Sn_GiaSetNames(pGia, pDesign, Top, &Boundary, Boundary.loops.size != 0, NULL, NULL);
done:
    sn_blast_boundary_destroy(&Boundary);
    ABC_FREE(pModules);
    ABC_FREE(pCutOrder);
    ABC_FREE(Context.pModules);
    ABC_FREE(Context.pInstances);
    return pGia;
}
ABC_NAMESPACE_IMPL_END
