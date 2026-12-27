/**CFile****************************************************************

  FileName    [snCec.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Name-matched combinational equivalence of SN designs.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snCec.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
#include "snCom.h"
#include "snRead.h"
#include "snClock.h"
#include "snCheck.h"
#include "snLowerMem.h"
#include "base/main/mainInt.h"
#include "proof/cec/cec.h"
#include "misc/util/utilNam.h"
#include <limits.h>
#include <errno.h>
#ifdef _WIN32
#include "misc/util/utilSignal.h"
#include <fcntl.h>
#include <io.h>
#include <sys/stat.h>
#endif

ABC_NAMESPACE_IMPL_START

typedef struct Sn_CecLower_t_
{
    char * pModule;
    Vec_Ptr_t * vPaths;
    uint64_t MaxBits;
    int fAll, fMulti;
} Sn_CecLower_t;

typedef struct Sn_CecSide_t_
{
    sn_design_t * pDesign;
    sn_module_id_t Top;
    int fOwned;
    uint64_t * pCuts; // reachable occurrences of each unsupported Liberty cell
} Sn_CecSide_t;

// Combinational port dependencies of one definition, by bits in port order.
typedef struct Sn_CecDeps_t_
{
    Vec_Int_t * vIns, * vOuts; // first bit of each input and output port, then the total
    Vec_Int_t * vFirst;        // first entry of each output bit in vBits, then the total
    Vec_Int_t * vBits;         // input bits reaching the output bits
    int         fShared;       // vBits bounds every output bit marked in vFirst
} Sn_CecDeps_t;

// Exact dependency pairs kept per definition, and the work spent finding them.
#define SN_CEC_DEPS_MAX  (1 << 22)
#define SN_CEC_DEPS_WORK 4e9

typedef struct Sn_Cec_t_
{
    Sn_CecSide_t Side[2];
    Sn_ReadOptions_t Read;
    Vec_Ptr_t * vExtra;
    const char * pReset, * pExport;
    int fPhysical, fMacros, fCells, fHier, fMatchOnly, fVerbose, fLower, fMulti;
    int Wrap;
    int nConflicts, nSeconds, nModules, fConditional;
    Vec_Ptr_t * vDeps[2]; // port dependencies of each definition proved under child cuts
    abctime Start;
    FILE * pOut, * pErr, * pPoints;
    char * pTempName;
    Abc_Cex_t * pCex;
} Sn_Cec_t;

/**Function*************************************************************

  Synopsis    [Shares one definition per operator and exact typed interface.]

***********************************************************************/
static sn_module_id_t Sn_CecOperator( sn_module_t * m, sn_obj_id_t Obj, Abc_Nam_t * pTypes, Vec_Int_t * vIds )
{
    sn_design_t * d = m->design;
    sn_obj_type_t Type = sn_obj_type(m, Obj);
    sn_obj_id_t a = sn_obj_fanin(m, Obj, 0), b = sn_obj_fanin(m, Obj, 1), in[2], out;
    sn_module_id_t Id;
    sn_module_t * t;
    char key[96], name[128];
    int i, Found;
    snprintf(key, sizeof(key), "sn_%s_%c%u_%c%u_%c%u", Type == SN_MUL ? "mul" : Type == SN_ADD ? "add" : "mod",
             sn_obj_is_signed(m,a) ? 's' : 'u', sn_obj_width(m,a),
             sn_obj_is_signed(m,b) ? 's' : 'u', sn_obj_width(m,b),
             sn_obj_is_signed(m,Obj) ? 's' : 'u', sn_obj_width(m,Obj));
    i = Abc_NamStrFindOrAdd(pTypes, key, &Found);
    if ( Found ) return (sn_module_id_t)Vec_IntEntry(vIds, i-1);
    snprintf(name, sizeof(name), "%s", key);
    for ( i = 1; sn_design_find_module(d, name) != SN_INVALID_ID; ++i )
        snprintf(name, sizeof(name), "%s_%d", key, i);
    Id = sn_design_add_module(d, name);
    Vec_IntPush(vIds, Id);
    t = sn_design_get_module(d, Id);
    in[0] = sn_module_add_pi(t, sn_obj_width(m,a), sn_obj_is_signed(m,a), "a");
    in[1] = sn_module_add_pi(t, sn_obj_width(m,b), sn_obj_is_signed(m,b), "b");
    out = sn_module_add_operator(t, Type, sn_obj_width(m,Obj), sn_obj_is_signed(m,Obj), 2, in, NULL);
    sn_module_add_po(t, sn_obj_width(m,Obj), sn_obj_is_signed(m,Obj), "y", out);
    t->interface_locked = true;
    return Id;
}

/**Function*************************************************************

  Synopsis    [Replaces binary operators by one-output instances without moving any net.]

  Description [Both use two fanins in operand order and the object itself as
               the result. Preserve the result ID, all drivers and consumers,
               bit widths, signedness, source records and placement indices.
               Only dense type lists, the payload and the instance name change.
               Visit the original hierarchy once, never the generated bodies.]

***********************************************************************/
int Sn_CecWrapArith( sn_design_t * d, sn_module_id_t * pTop, int Mode, FILE * pOut, FILE * pErr )
{
    Abc_Nam_t * pTypes = Abc_NamStart(32, 48);
    Vec_Int_t * vIds = Vec_IntAlloc(32), * vTodo = Vec_IntAlloc(64);
    unsigned char * pSeen = ABC_CALLOC(unsigned char, d->modules.size);
    unsigned long long nMul = 0, nAdd = 0, nMod = 0;
    int Result = 0;
    Vec_IntPush(vTodo, *pTop);
    while ( Vec_IntSize(vTodo) )
    {
        sn_module_id_t Id = Vec_IntPop(vTodo);
        sn_module_t * m = sn_design_get_module(d, Id);
        Abc_Nam_t * pNames;
        sn_obj_id_t i;
        unsigned n = 0;
        if ( pSeen[Id] ) continue;
        pSeen[Id] = 1;
        if ( sn_module_is_blackbox(m) || sn_module_is_technology_primitive(m) ) continue;
        for ( i = 0; i < m->type_objects[SN_INST].size; ++i )
            Vec_IntPush(vTodo, sn_inst_module_id(m, sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], i)));
        if ( !m->type_objects[SN_MUL].size && (!(Mode & SN_WRAP_ADD) || !m->type_objects[SN_ADD].size) &&
             (!(Mode & SN_WRAP_MOD) || !m->type_objects[SN_MOD].size) ) continue;
        pNames = Abc_NamStart(100, 32);
        for ( i = 0; i < m->obj_types.size; ++i )
            if ( sn_obj_name_id(m,i) != SN_INVALID_ID && *sn_obj_name(m,i) )
                Abc_NamStrFindOrAdd(pNames, (char *)sn_obj_name(m,i), NULL);
        m->type_objects[SN_INST].size = 0;
        m->type_objects[SN_MUL].size = 0;
        if ( Mode & SN_WRAP_ADD ) m->type_objects[SN_ADD].size = 0;
        if ( Mode & SN_WRAP_MOD ) m->type_objects[SN_MOD].size = 0;
        for ( i = 0; i < m->obj_types.size; ++i )
        {
            sn_obj_type_t Type = sn_obj_type(m, i);
            if ( Type == SN_MUL || ((Mode & SN_WRAP_ADD) && Type == SN_ADD) ||
                 ((Mode & SN_WRAP_MOD) && Type == SN_MOD) )
            {
                char name[64];
                sn_module_id_t Child = Sn_CecOperator(m, i, pTypes, vIds);
                do snprintf(name, sizeof(name), "sn_%s_%u", Type == SN_MUL ? "mul" : Type == SN_ADD ? "add" : "mod", n++);
                while ( Abc_NamStrFind(pNames, name) );
                sn_vec_at(sn_obj_type_t, &m->obj_types, i) = SN_INST;
                sn_vec_at(sn_name_id_t, &m->name_ids, i) = sn_name_intern(&d->names, name);
                sn_obj_set_data(m, i, Child);
                if ( Type == SN_MUL ) ++nMul;
                else if ( Type == SN_ADD ) ++nAdd;
                else ++nMod;
            }
            if ( sn_obj_type(m, i) == SN_INST )
                *sn_vec_push(sn_obj_id_t, &m->type_objects[SN_INST]) = i;
        }
        Abc_NamStop(pNames);
        if ( d->placement ) d->placement_hooks->touch(d->placement, Id);
    }
    if ( Vec_IntSize(vIds) )
    {
        sn_module_id_t Last = (sn_module_id_t)d->modules.size - 1;
        sn_design_swap_modules(d, *pTop, Last);
        *pTop = Last;
        Result = sn_design_check(d, pErr, false) ? 1 : -1;
    }
    fprintf(pOut, "Arithmetic hierarchy: multipliers=%llu, adders=%llu, remainders=%llu, definitions=%d.\n",
            nMul, nAdd, nMod, Vec_IntSize(vIds));
    Abc_NamStop(pTypes);
    Vec_IntFree(vIds);
    Vec_IntFree(vTodo);
    ABC_FREE(pSeen);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Records only committed memory selections for reference replay.]

***********************************************************************/
void Sn_CecLowerSave( Sn_Man_t * p, const char * pModule, Vec_Ptr_t * vPaths,
                      uint64_t MaxBits, int fAll, int fMulti )
{
    Sn_CecLower_t * pStep = ABC_CALLOC(Sn_CecLower_t, 1);
    char * pPath;
    int i;
    pStep->pModule = pModule ? Abc_UtilStrsav((char *)pModule) : NULL;
    pStep->MaxBits = MaxBits;
    pStep->fAll = fAll;
    pStep->fMulti = fMulti;
    pStep->vPaths = Vec_PtrAlloc(Vec_PtrSize(vPaths));
    Vec_PtrForEachEntry(char *, vPaths, pPath, i)
        Vec_PtrPush(pStep->vPaths, Abc_UtilStrsav(pPath));
    if ( !p->vCecLower ) p->vCecLower = Vec_PtrAlloc(2);
    Vec_PtrPush(p->vCecLower, pStep);
}

/**Function*************************************************************

  Synopsis    [Releases the replay list owned by a design.]

***********************************************************************/
void Sn_CecLowerFree( Vec_Ptr_t * vLower )
{
    Sn_CecLower_t * p;
    int i;
    if ( !vLower ) return;
    Vec_PtrForEachEntry(Sn_CecLower_t *, vLower, p, i)
    {
        Vec_PtrFreeFree(p->vPaths);
        ABC_FREE(p->pModule);
        ABC_FREE(p);
    }
    Vec_PtrFree(vLower);
}

/**Function*************************************************************

  Synopsis    [Normalizes storage on an owned working copy, never in the frame.]

***********************************************************************/
static int Sn_CecLower( Sn_Cec_t * p, Sn_CecSide_t * pSide, Sn_CecLower_t * pStep )
{
    sn_lower_mem_t Ctx;
    sn_module_id_t Root;
    memset(&Ctx, 0, sizeof(Ctx));
    if ( !pSide->fOwned )
    {
        pSide->pDesign = sn_design_dup(pSide->pDesign);
        if ( !pSide->pDesign ) return 0;
        pSide->fOwned = 1;
    }
    Ctx.design = pSide->pDesign;
    Root = pStep && pStep->pModule ? sn_design_find_module(Ctx.design, pStep->pModule) : pSide->Top;
    if ( Root == SN_INVALID_ID ) return 0;
    Ctx.root_name = sn_name_get(&Ctx.design->names, sn_design_get_module(Ctx.design, Root)->name);
    Ctx.all = !pStep || pStep->fAll;
    Ctx.multi_writers = pStep ? pStep->fMulti != 0 : p->fMulti != 0;
    Ctx.max_bits = pStep ? pStep->MaxBits : 0;
    Ctx.paths = pStep ? (const char **)Vec_PtrArray(pStep->vPaths) : NULL;
    Ctx.path_count = pStep ? (size_t)Vec_PtrSize(pStep->vPaths) : 0;
    Ctx.matched = ABC_CALLOC(unsigned char, Ctx.path_count + 1);
    Ctx.preview = Ctx.valid = true;
    Ctx.out = p->pOut;
    sn_lower_mem_visit(&Ctx, Root, "");
    for ( size_t i = 0; i < Ctx.path_count; ++i )
        if ( !Ctx.matched[i] ) Ctx.valid = false;
    if ( Ctx.valid && Ctx.memories )
        Ctx.valid = sn_lower_mem_commit(&Ctx, Root, &pSide->Top) && sn_design_check(Ctx.design, p->pErr, false);
    fprintf(p->pOut, "@cec: %s memory normalization, %llu occurrences.\n",
        pStep ? "replayed" : "explicit", (unsigned long long)Ctx.memories);
    ABC_FREE(Ctx.matched);
    ABC_FREE(Ctx.cache);
    return Ctx.valid && (!pStep || Ctx.memories);
}

/**Function*************************************************************

  Synopsis    [Loads a binary or strict HDL operand without installing it.]

***********************************************************************/
static int Sn_CecRead( Sn_Cec_t * p, Sn_CecSide_t * pSide, char * pFile )
{
    if ( Sn_IsHdlFile(pFile) )
    {
        Vec_Ptr_t * vFiles = Vec_PtrAlloc(1 + Vec_PtrSize(p->vExtra));
        Vec_PtrPush(vFiles, pFile);
        Vec_PtrAppend(vFiles, p->vExtra);
        pSide->pDesign = Sn_ReadHdl(Vec_PtrSize(vFiles), (char **)Vec_PtrArray(vFiles),
                                    &p->Read, &pSide->Top, p->pErr);
        Vec_PtrFree(vFiles);
    }
    else
    {
        Sn_Man_t * pSn = Sn_ManReadBinary(pFile, p->Read.pTop, p->pErr);
        if ( !pSn ) return 0;
        pSide->pDesign = pSn->pDesign;
        pSide->Top = pSn->Top;
        pSn->pDesign = NULL;
        Sn_ManFree(pSn);
    }
    pSide->fOwned = 1;
    return pSide->pDesign != NULL;
}

/**Function*************************************************************

  Synopsis    [Resolves the original/current, reference/current or file/file pair.]

  Description [Returns 1 when both sides are ready, 0 on an error and -1
               when the design saved by -s has not changed since the read.]

***********************************************************************/
static int Sn_CecInputs( Sn_Cec_t * p, Sn_Man_t * pSn, int nFiles, char ** ppFiles )
{
    int i;
    if ( nFiles < 2 )
    {
        if ( !pSn ) { fprintf(p->pErr, "@cec: no current SN design.\n"); return 0; }
        p->Side[1].pDesign = pSn->pDesign;
        p->Side[1].Top = pSn->Top;
        // Never report on an earlier revision in place of unsaved GIA edits.
        if ( pSn->fBlasted )
        {
            fprintf(p->pErr, "@cec: SN does not contain the network made by @blast. Use @put first, or @cec before @blast.\n");
            return 0;
        }
        if ( !nFiles )
        {
            Sn_CecLower_t * pStep;
            if ( p->fHier ) p->Wrap = pSn->CecWrap;
            if ( pSn->Revision == pSn->CecReadRevision )
            {
                // A step that leaves the design unchanged is not an error
                // once the reference was requested. Claim no proof.
                if ( pSn->fCecSave )
                {
                    fprintf(p->pOut, "@cec: no SN changes since the read. Nothing to compare.\n");
                    return -1;
                }
                fprintf(p->pErr, "@cec: no SN changes since the read. Use @cec -s before synthesis and @put after GIA edits.\n");
                return 0;
            }
            if ( !pSn->pCecSpec )
            {
                fprintf(p->pErr, "@cec: original SN unavailable. Supply a reference file or use @cec -s before synthesis.\n");
                return 0;
            }
            p->Side[0].pDesign = pSn->pCecSpec;
            p->Side[0].Top = pSn->CecTop;
            fprintf(p->pOut, "@cec: original SN versus revision %llu.\n", pSn->Revision);
            if ( pSn->vCecLower )
                Vec_PtrForEachEntry(Sn_CecLower_t *, pSn->vCecLower, pStep, i)
                    if ( !Sn_CecLower(p, &p->Side[0], pStep) ) return 0;
        }
    }
    for ( i = 0; i < nFiles; ++i )
        if ( !Sn_CecRead(p, &p->Side[i], ppFiles[i]) ) return 0;
    for ( i = 0; i < 2; ++i )
    {
        Sn_CecSide_t * s = &p->Side[i];
        if ( p->Read.pTop ) s->Top = Sn_CommandModuleId(s->pDesign, p->Read.pTop);
        if ( s->Top == SN_INVALID_ID ) { fprintf(p->pErr, "@cec: unknown module.\n"); return 0; }
        if ( p->fLower && !Sn_CecLower(p, s, NULL) ) return 0;
        if ( sn_module_is_blackbox(sn_design_get_module_const(s->pDesign, s->Top)) )
        { fprintf(p->pErr, "@cec: cannot verify an opaque top.\n"); return 0; }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Classifies a Liberty cell once, using the clock extractor's contract.]

  Description [A valid scalar boundary with unknown behavior can be paired
  under -b. Invalid pins, three-state drivers and malformed cells are never
  repaired by a cut. Keep collision checks on supported two-control flops.]

***********************************************************************/
static const char * Sn_CecCellReason( const sn_library_t * l, uint32_t Id, int * pfCut )
{
    const sn_library_cell_t * c = l->cells + Id;
    const sn_lib_t * m = c->model;
    const sn_lib_cell_t * r = m->cells + c->local_id;
    const char * pReason = NULL;
    sn_seq_info_t Info;
    *pfCut = 0;
    if ( !sn_lib_cell_is_sequential(m, c->local_id) && sn_expr_check(l->functions + Id) )
        return NULL;
    if ( !sn_library_latch_boundary(l, Id) && !sn_library_opaque_boundary_mode(l, Id, true, true) )
        return c->unsupported_reason ? c->unsupported_reason : "unsupported clock extraction boundary";
    if ( !sn_library_seq_info(l, Id, &Info) )
        pReason = "allocation failure deriving cell descriptor";
    else
    {
        *pfCut = 1;
        if ( r->statetable_count )
            pReason = "Liberty statetable";
        else if ( !sn_lib_cell_is_sequential(m, c->local_id) )
            pReason = "missing output function";
        else if ( !Info.state )
            pReason = "multiple states, state bank or secondary control";
        else if ( !sn_seq_proof_eligible(&Info, true) )
            pReason = Info.abstract_reason;
        else if ( Info.latch && (Info.state->clear != SN_LIB_NONE || Info.state->preset != SN_LIB_NONE) )
            pReason = "latch with asynchronous control";
    }
    sn_seq_info_destroy(&Info);
    return pReason;
}

/**Function*************************************************************

  Synopsis    [Reports every unsupported type and a representative instance.]

  Description [Count occurrences on the definition DAG, including reused
  definitions. Inspect both sides before building any proof scope.]

***********************************************************************/
static int Sn_CecInventory( Sn_Cec_t * p, int Side )
{
    Sn_CecSide_t * s = &p->Side[Side];
    sn_design_t * d = s->pDesign;
    sn_library_t * l = d->library;
    uint64_t * pMults;
    const sn_module_t ** pFirst;
    sn_obj_id_t * pGate;
    int Valid = 1;
    if ( !l || !l->cell_count ) return 1;
    if ( !sn_library_compile(l) ) return 0;
    pMults = Sn_DesignCountModuleOccurrences(d, s->Top);
    s->pCuts = ABC_CALLOC(uint64_t, l->cell_count);
    pFirst = ABC_CALLOC(const sn_module_t *, l->cell_count);
    pGate = ABC_ALLOC(sn_obj_id_t, l->cell_count);
    if ( !pMults || !s->pCuts || !pFirst || !pGate ) { Valid = 0; goto done; }
    for ( size_t i = 0; i < d->modules.size; ++i ) if ( pMults[i] )
    {
        const sn_module_t * m = sn_design_get_module_const(d, (sn_module_id_t)i);
        for ( size_t k = 0; k < m->type_objects[SN_GATE].size; ++k )
        {
            sn_obj_id_t Obj = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_GATE], k);
            uint32_t Id = sn_obj_gate_id(m, Obj);
            if ( Id >= l->cell_count || UINT64_MAX - s->pCuts[Id] < pMults[i] )
            { Valid = 0; goto done; }
            if ( !pFirst[Id] ) { pFirst[Id] = m; pGate[Id] = Obj; }
            s->pCuts[Id] += pMults[i];
        }
    }
    for ( uint32_t i = 0; i < l->cell_count; ++i ) if ( pFirst[i] )
    {
        const sn_module_t * m = pFirst[i];
        int fCut;
        const char * pReason = Sn_CecCellReason(l, i, &fCut);
        if ( !pReason ) { s->pCuts[i] = 0; continue; }
        fprintf(p->pOut, "@cec: %s unsupported Liberty cell %s, occurrences=%llu, module=%s instance=%s: %s (%s).\n",
            Side ? "implementation" : "reference", sn_library_cell_name(l, i), (unsigned long long)s->pCuts[i],
            sn_check_module_name(m), sn_obj_name_id(m, pGate[i]) == SN_INVALID_ID ? "<unnamed>" : sn_obj_name(m, pGate[i]),
            pReason, !fCut ? "cannot cut" : p->fCells ? "conditional cut requested" : "requires -b");
        if ( !fCut || !p->fCells ) Valid = 0;
    }
done:
    ABC_FREE(pFirst);
    ABC_FREE(pGate);
    ABC_FREE(pMults);
    return Valid;
}

/**Function*************************************************************

  Synopsis    [Requires the same bound Liberty source and multiplicity per cut type.]

  Description [Use the SN library identity of @read_lib. Actual occurrence
  paths and every pin are checked separately in each named signature.]

***********************************************************************/
static int Sn_CecCheckCells( Sn_Cec_t * p )
{
    int Valid = Sn_CecInventory(p, 0);
    Valid &= Sn_CecInventory(p, 1);
    if ( !Valid ) return 0;
    for ( int k = 0; k < 2; ++k )
    {
        const sn_library_t * a = p->Side[k].pDesign->library;
        const sn_library_t * b = p->Side[!k].pDesign->library;
        for ( uint32_t i = 0; a && i < a->cell_count; ++i ) if ( p->Side[k].pCuts[i] )
        {
            const char * pName = sn_library_cell_name(a, i);
            uint32_t j = sn_library_find_cell(b, pName);
            const sn_library_cell_t * c = a->cells + i;
            if ( j == SN_LIB_NONE || p->Side[k].pCuts[i] != p->Side[!k].pCuts[j] ||
                 c->model->source_size != b->cells[j].model->source_size ||
                 c->model->source_hash != b->cells[j].model->source_hash ||
                 c->local_id != b->cells[j].local_id )
            {
                fprintf(p->pErr, "@cec: Liberty cut %s has a different model or occurrence count.\n", pName);
                return 0;
            }
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Recognizes state inputs and their observations from the clock abstraction.]

***********************************************************************/
static int Sn_CecStatePoint( const char * pName )
{
    return !strncmp(pName, "ff-state:", 9)      || !strncmp(pName, "latch-state:", 12) ||
           !strncmp(pName, "ff-action:", 10)    || !strncmp(pName, "latch-action:", 13) ||
           !strncmp(pName, "ff-clock:", 9)      || !strncmp(pName, "latch-gate:", 11) ||
           !strncmp(pName, "async-active:", 13) || !strncmp(pName, "async-value:", 12);
}

/**Function*************************************************************

  Synopsis    [Returns the index in B of each name in A. Requires a bijection.]

  Description [Reserve every exact match before trying the output-register
  suffix. Child instance names are untyped and always require exact matches.]

***********************************************************************/
static int * Sn_CecAlign( Sn_Cec_t * p, Vec_Ptr_t * a, Vec_Ptr_t * b, const char * pKind, int * pnAliases )
{
    Abc_Nam_t * pNames = Abc_NamStart(Vec_PtrSize(b) + 1, 20);
    int * pPerm = ABC_ALLOC(int, Vec_PtrSize(a) + 1);
    unsigned char * pUsed = ABC_CALLOC(unsigned char, Vec_PtrSize(b) + 1);
    int i, k, fFound, nMissing = 0, nExtra = 0;
    char * pName;
    Vec_PtrForEachEntry(char *, b, pName, i)
    {
        if ( !pName || !*pName || Abc_NamStrFindOrAdd(pNames, pName, &fFound) != i+1 || fFound )
        { fprintf(p->pErr, "@cec: duplicate or unnamed implementation %s.\n", pKind); goto fail; }
    }
    Vec_PtrForEachEntry(char *, a, pName, i)
    {
        k = pName && *pName ? Abc_NamStrFind(pNames, pName) : 0;
        if ( k && pUsed[k] )
        { fprintf(p->pErr, "@cec: repeated %s '%s'.\n", pKind, pName); goto fail; }
        pPerm[i] = k-1;
        if ( k ) pUsed[k] = 1;
    }
    Vec_PtrForEachEntry(char *, a, pName, i)
    {
        if ( pPerm[i] >= 0 ) continue;
        if ( pnAliases && pName && Sn_CecStatePoint(pName) )
        {
            char * pAlias = Abc_UtilStrsavTwo(pName, (char *)"_reg");
            k = pAlias ? Abc_NamStrFind(pNames, pAlias) : 0;
            ABC_FREE(pAlias);
            if ( k && !pUsed[k] )
            {
                pUsed[k] = 1;
                pPerm[i] = k-1;
                ++*pnAliases;
                if ( p->fVerbose )
                    fprintf(p->pOut, "@cec: _reg match '%s' -> '%s'.\n", pName, (char *)Vec_PtrEntry(b, k-1));
                continue;
            }
        }
        if ( nMissing++ < 8 ) fprintf(p->pErr, "@cec: missing or repeated %s '%s'.\n", pKind, pName ? pName : "");
    }
    Vec_PtrForEachEntry(char *, b, pName, i)
        if ( !pUsed[i+1] && nExtra++ < 8 )
            fprintf(p->pErr, "@cec: extra implementation %s '%s'.\n", pKind, pName);
    if ( nMissing || nExtra )
    {
        fprintf(p->pErr, "@cec: %s mismatch, %d missing and %d extra.\n", pKind, nMissing, nExtra);
        goto fail;
    }
    ABC_FREE(pUsed);
    Abc_NamStop(pNames);
    return pPerm;
fail:
    ABC_FREE(pPerm);
    ABC_FREE(pUsed);
    Abc_NamStop(pNames);
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Builds a care predicate over distinct named scalar primary inputs.]

***********************************************************************/
static int Sn_CecCare( Sn_Cec_t * p, Gia_Man_t * pGia, const sn_module_t * pTop )
{
    int Care = 1;
    char * pText = Abc_UtilStrsav((char *)p->pReset), * pEntry = pText;
    unsigned char * pSeen = ABC_CALLOC(unsigned char, pTop->type_objects[SN_PI].size+1);
    while ( pEntry )
    {
        char * pNext = strchr(pEntry, ','), * pEq;
        int Bit = 0, Found = 0;
        if ( pNext ) *pNext++ = 0;
        pEq = strrchr(pEntry, '=');
        if ( !pEq || (strcmp(pEq+1, "0") && strcmp(pEq+1, "1")) ) goto bad;
        *pEq++ = 0;
        for ( size_t i = 0; i < pTop->type_objects[SN_PI].size; ++i )
        {
            sn_obj_id_t Obj = sn_vec_at(sn_obj_id_t, &pTop->type_objects[SN_PI], i);
            if ( sn_obj_width(pTop, Obj) == 1 && sn_obj_name_id(pTop, Obj) != SN_INVALID_ID &&
                 !strcmp(sn_obj_name(pTop, Obj), pEntry) )
            {
                if ( pSeen[i] || Found || Bit >= Gia_ManCiNum(pGia) ) goto bad;
                pSeen[i] = 1;
                Found = 1;
                Care = Gia_ManHashAnd(pGia, Care, Gia_ObjToLit(pGia, Gia_ManCi(pGia, Bit)) ^ (*pEq == '0'));
            }
            Bit += sn_obj_width(pTop, Obj);
        }
        if ( !Found ) goto bad;
        pEntry = pNext;
    }
    ABC_FREE(pSeen);
    ABC_FREE(pText);
    return Care;
bad:
    fprintf(p->pErr, "@cec: invalid, repeated or missing scalar input in -R %s.\n", p->pReset);
    ABC_FREE(pSeen);
    ABC_FREE(pText);
    return -1;
}

/**Function*************************************************************

  Synopsis    [Strashes two named signatures into the dual-output miter used by &cec.]

***********************************************************************/
static Gia_Man_t * Sn_CecMiter( Sn_Cec_t * p, Gia_Man_t * a, Gia_Man_t * b,
                               int * pIn, int * pOut, const sn_module_t * pTop, Vec_Int_t * vPairs )
{
    Gia_Man_t * m;
    Gia_Obj_t * pObj;
    int i, k, Care = 1, nIns = Abc_MaxInt(6, Gia_ManCiNum(a));
    if ( !Gia_ManCoNum(a) || Gia_ManCoNum(a) != Gia_ManCoNum(b) ) return NULL;
    if ( Gia_ManObjNum(a) > INT_MAX - Gia_ManObjNum(b) - 8 ) return NULL;
    m = Gia_ManStart(Gia_ManObjNum(a) + Gia_ManObjNum(b) + 8);
    m->pName = Abc_UtilStrsav((char *)"sn_cec");
    Gia_ManHashAlloc(m);
    // As in &cec, pad very small interfaces for word simulation.
    for ( i = 0; i < nIns; ++i )
    {
        int Lit = Gia_ManAppendCi(m);
        if ( i >= Gia_ManCiNum(a) ) continue;
        Gia_ManCi(a, i)->Value = Gia_ManCi(b, pIn[i])->Value = Lit;
    }
    if ( p->pReset && pTop ) Care = Sn_CecCare(p, m, pTop);
    if ( Care < 0 ) { Gia_ManHashStop(m); Gia_ManStop(m); return NULL; }
    for ( k = 0; k < 2; ++k )
    {
        Gia_Man_t * g = k ? b : a;
        Gia_ManConst0(g)->Value = 0;
        Gia_ManForEachAnd(g, pObj, i)
            pObj->Value = Gia_ManHashAnd(m, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj));
        Gia_ManForEachCo(g, pObj, i)
        {
            char * name = (char *)Vec_PtrEntry(g->vNamesOut, i);
            int Lit = Gia_ObjFanin0Copy(pObj);
            // Do not hide reset/clock wiring or macro pins behind -R.
            if ( Care != 1 && (!strncmp(name,"po:",3) || !strncmp(name,"ff-action:",10) ||
                               !strncmp(name,"latch-action:",13)) )
                Lit = Gia_ManHashAnd(m, Lit, Care);
            pObj->Value = Lit;
        }
    }
    Gia_ManHashStop(m);
    // Keep all signed drivers on the two models for replay. Only distinct
    // pairs need solver outputs, in their original observation order.
    for ( i = 0; i < Gia_ManCoNum(a); ++i )
    {
        if ( Gia_ManCo(a, i)->Value == Gia_ManCo(b, pOut[i])->Value )
            continue;
        Vec_IntPush(vPairs, i);
        Gia_ManAppendCo(m, Gia_ManCo(a, i)->Value);
        Gia_ManAppendCo(m, Gia_ManCo(b, pOut[i])->Value);
    }
    return m;
}

/**Function*************************************************************

  Synopsis    [Replays a witness on the exact unsimplified pairs and locates a named difference.]

***********************************************************************/
static int Sn_CecReplay( Sn_Cec_t * p, Gia_Man_t * m, Gia_Man_t * a, Gia_Man_t * b, int * pOut, const char * pLocal )
{
    Abc_Cex_t * c = m->pCexComb;
    Gia_Obj_t * n;
    int i, r, t;
    if ( !c || c->nRegs || c->nPis != Gia_ManCiNum(m) || c->iFrame != 0 ) return 0;
    Gia_ManConst0(m)->Value = 0;
    Gia_ManForEachCi(m, n, i)
        n->Value = Abc_InfoHasBit(c->pData, i);
    Gia_ManForEachAnd(m, n, i)
        n->Value = Gia_ObjFanin0Copy(n) & Gia_ObjFanin1Copy(n);
    for ( i = 0; i < Gia_ManCoNum(a); ++i )
    {
        r = Gia_ObjLitCopy(m, Gia_ManCo(a, i)->Value);
        t = Gia_ObjLitCopy(m, Gia_ManCo(b, pOut[i])->Value);
        if ( r == t ) continue;
        if ( pLocal )
            fprintf(p->pOut, "@cec: local difference in %s under free ports at ", pLocal);
        else
            fprintf(p->pOut, "@cec: counterexample at ");
        fprintf(p->pOut, "%s (reference %d, implementation %d).\n",
                (char *)Vec_PtrEntry(a->vNamesOut, i), r, t);
        if ( p->fVerbose )
            for ( int j = 0; j < Gia_ManCiNum(a); ++j )
                fprintf(p->pOut, "  %s = %d\n", (char *)Vec_PtrEntry(a->vNamesIn, j),
                        Abc_InfoHasBit(c->pData, j));
        if ( pLocal ) return 1;
        p->pCex = Abc_CexAlloc(0, Gia_ManCiNum(a), 1);
        p->pCex->iPo = i;
        for ( int j = 0; j < Gia_ManCiNum(a); ++j )
            if ( Abc_InfoHasBit(c->pData, j) ) Abc_InfoSetBit(p->pCex->pData, j);
        return 1;
    }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Compares the two signed literals of one observation in a shared miter.]

***********************************************************************/
static inline int Sn_CecPairEqual( Gia_Man_t * m, int i )
{
    return Gia_ObjFaninLit0p(m, Gia_ManCo(m, 2*i)) == Gia_ObjFaninLit0p(m, Gia_ManCo(m, 2*i+1));
}

/**Function*************************************************************

  Synopsis    [Reports pairs still distinct in the returned reduced miter.]

***********************************************************************/
static void Sn_CecOpenPairs( Sn_Cec_t * p, Gia_Man_t * m, Gia_Man_t * g, Vec_Int_t * vPairs )
{
    int i, k, nOpen = 0;
    if ( Gia_ManCoNum(m) != 2 * Vec_IntSize(vPairs) ) return;
    Vec_IntForEachEntry( vPairs, i, k )
    {
        if ( Sn_CecPairEqual(m, k) )
            continue;
        if ( ++nOpen <= 12 || p->fVerbose )
            fprintf(p->pOut, "@cec: unresolved %s.\n", (char *)Vec_PtrEntry(g->vNamesOut, i));
    }
    fprintf(p->pOut, "@cec: %d of %d observation pairs remain open%s.\n", nOpen, Gia_ManCoNum(g),
            nOpen > 12 && !p->fVerbose ? " (use -v for all names)" : "");
}

/**Function*************************************************************

  Synopsis    [Quotes a CSV field, including escaped Verilog identifiers.]

***********************************************************************/
static void Sn_CecField( FILE * f, const char * s )
{
    fputc('"', f);
    for ( ; *s; ++s )
    {
        if ( *s == '"' ) fputc('"', f);
        fputc(*s, f);
    }
    fputc('"', f);
}

/**Function*************************************************************

  Synopsis    [Buffers proved observations until all dependent scopes pass.]

***********************************************************************/
static void Sn_CecRecord( Sn_Cec_t * p, sn_module_id_t x, sn_module_id_t y, Gia_Man_t ** g, int * pIn, int * pOut )
{
    const char * a = sn_check_module_name(sn_design_get_module_const(p->Side[0].pDesign, x));
    const char * b = sn_check_module_name(sn_design_get_module_const(p->Side[1].pDesign, y));
    FILE * f = p->pPoints;
    int i, k;
    for ( k = 0; k < 2; ++k )
    {
        Vec_Ptr_t * vA = k ? g[0]->vNamesIn : g[0]->vNamesOut;
        Vec_Ptr_t * vB = k ? g[1]->vNamesIn : g[1]->vNamesOut;
        int * pMap = k ? pIn : pOut;
        char * pName;
        Vec_PtrForEachEntry(char *, vA, pName, i)
        {
            // Only the child definition closes these free variables.
            // Opaque outputs and state correspondences remain assumptions.
            if ( k && strncmp(pName, "child-output:", 13) ) continue;
            Sn_CecField(f, a); fputc(',', f);
            Sn_CecField(f, b); fprintf(f, ",%d,%d,", i, pMap[i]);
            Sn_CecField(f, pName); fputc(',', f);
            Sn_CecField(f, (char *)Vec_PtrEntry(vB, pMap[i])); fputc('\n', f);
        }
    }
}

/**Function*************************************************************

  Synopsis    [Releases the private CSV spool, including a named Windows file.]

***********************************************************************/
static void Sn_CecClosePoints( Sn_Cec_t * p )
{
    if ( p->pPoints ) fclose(p->pPoints);
    p->pPoints = NULL;
    if ( p->pTempName ) remove(p->pTempName);
    ABC_FREE(p->pTempName);
}

/**Function*************************************************************

  Synopsis    [Starts an empty report for one proof attempt.]

***********************************************************************/
static int Sn_CecStartPoints( Sn_Cec_t * p )
{
    Sn_CecClosePoints(p);
#ifdef _WIN32
    // The Windows CRT's tmpfile may require access to the drive root.
    {
        char Prefix[512];
        int Fd;
        if ( !Sn_TempPrefix(Prefix, sizeof(Prefix), "sn_cec_") ) return 0;
        Fd = Util_TempFileOpen(Prefix, "", &p->pTempName, 1);
        if ( Fd < 0 ) return 0;
        p->pPoints = _fdopen(Fd, "w+b");
        if ( !p->pPoints ) _close(Fd);
    }
#else
    p->pPoints = tmpfile();
#endif
    return p->pPoints != NULL;
}

/**Function*************************************************************

  Synopsis    [Publishes only complete results, never overwriting an input.]

***********************************************************************/
static int Sn_CecExport( Sn_Cec_t * p )
{
    FILE * f;
    char buf[8192];
    size_t n;
    int ok;
    if ( ferror(p->pPoints) || fseek(p->pPoints, 0, SEEK_SET) ) return 0;
#ifdef _WIN32
    {
        int Fd = _open(p->pExport, _O_CREAT | _O_EXCL | _O_BINARY | _O_WRONLY, _S_IREAD | _S_IWRITE);
        if ( Fd < 0 ) return 0;
        f = _fdopen(Fd, "wb");
        if ( !f ) { _close(Fd); remove(p->pExport); return 0; }
    }
#else
    f = fopen(p->pExport, "wx");
    if ( !f ) return 0;
#endif
    fprintf(f, "# two-state SN, arbitrary corresponding state, %s names, opaque cuts=%d, top constraints=",
            p->fPhysical ? "physical" : "logical", p->fConditional);
    Sn_CecField(f, p->pReset ? p->pReset : "");
    fprintf(f, "\nreference_module,implementation_module,reference_index,implementation_index,reference_point,implementation_point\n");
    while ( (n = fread(buf, 1, sizeof(buf), p->pPoints)) != 0 )
        if ( fwrite(buf, 1, n, f) != n ) break;
    ok = !n && !ferror(p->pPoints) && !ferror(f);
    if ( fclose(f) || !ok ) { remove(p->pExport); return 0; }
    fprintf(p->pOut, "@cec: wrote proved observation pairs to %s.\n", p->pExport);
    return 1;
}

/**Function*************************************************************

  Synopsis    [Checks structural equality before calling ordinary &cec.]

***********************************************************************/
static int Sn_CecProve( Sn_Cec_t * p, Gia_Man_t * m, Gia_Man_t * g, Vec_Int_t * vPairs )
{
    Cec_ParCec_t Pars;
    Gia_Man_t * pReduced = NULL;
    int Status, i, nPairs = Gia_ManCoNum(m) / 2;
    if ( Gia_ManCoNum(m) % 2 || Gia_ManRegNum(m) )
        return -2;
    if ( !g && !nPairs )
        return -2;
    if ( g && (!Gia_ManCoNum(g) || Vec_IntSize(vPairs) != nPairs || nPairs > Gia_ManCoNum(g)) )
        return -2;
    Cec_ManCecSetDefaultParams(&Pars);
    // The driver reports the verdict after replay. Intermediate checks
    // (including control exclusion) do not decide the top-level miter.
    Pars.fSilent = 1;
    Pars.nBTLimit = p->nConflicts;
    Pars.iOutFail = -1;
    if ( p->nSeconds )
    {
        Pars.TimeLimit = p->nSeconds - (int)((Abc_Clock() - p->Start) / CLOCKS_PER_SEC);
        if ( Pars.TimeLimit <= 0 )
        {
            fprintf(p->pOut, "@cec: time budget exhausted before this solver call.\n");
            if ( g ) Sn_CecOpenPairs(p, m, g, vPairs);
            return -1;
        }
    }
    // Internal loop and control checks have no named observation map.
    if ( !g )
    {
        for ( i = 0; i < nPairs; ++i )
            if ( !Sn_CecPairEqual(m, i) ) break;
        if ( i == nPairs ) return 1;
    }
    else if ( !nPairs )
    {
        if ( p->fVerbose ) fprintf(p->pOut, "@cec: all %d pairs match structurally.\n", Gia_ManCoNum(g));
        return 1;
    }
    else if ( p->fVerbose )
        fprintf(p->pOut, "@cec: sending %d of %d pairs to &cec.\n", nPairs, Gia_ManCoNum(g));
    Status = Cec_ManVerifyWithReport(m, &Pars, &pReduced);
    if ( Status < 0 && g ) Sn_CecOpenPairs(p, pReduced ? pReduced : m, g, vPairs);
    if ( pReduced ) Gia_ManStop(pReduced);
    return Status;
}

/**Function*************************************************************

  Synopsis    [Discharges a structural LOOP by proving its driver independent of it.]

  Description [For cut bits x, derive F(0,u) and compare against F(x,u)
               for arbitrary x and all other retained inputs u. This tests
               mixed bit patterns too. Only a proof permits substituting
               F(0,u) as the unique Boolean solution. No settling claim.]

***********************************************************************/
static bool Sn_CecTryCut( Sn_Cec_t * p, Gia_Man_t * g, int * pAlias, Vec_Int_t * vCuts, int * pCycle )
{
    Gia_Man_t * low = NULL, * m = NULL;
    Gia_Obj_t * obj;
    const char * reason = NULL;
    int * pDrivers, * pPairs;
    int i, k = 0, cycle, iCut, nBits = Vec_IntSize(vCuts);
    bool Success = false;
    *pCycle = -1;
    if ( nBits <= 0 || nBits > INT_MAX / 2 )
        return false;
    pDrivers = ABC_ALLOC(int, nBits);
    pPairs = ABC_ALLOC(int, 2*nBits);
    if ( !pDrivers || !pPairs ) goto done;
    Vec_IntForEachEntry( vCuts, iCut, i )
        if ( iCut < 0 || iCut >= Gia_ManCiNum(g) || pAlias[iCut] < 0 ) goto done;
    Vec_IntForEachEntry( vCuts, iCut, i )
    {
        pDrivers[i] = pAlias[iCut];
        pAlias[iCut] = 0;
    }
    low = sn_gia_substitute_cis(g, pAlias, pDrivers, nBits, &reason, pCycle);
    if ( !low || Gia_ManObjNum(g) > INT_MAX - Gia_ManObjNum(low) ) goto restore;
    // Copy F(0,u) back using the original literals for the retained inputs.
    Gia_ManConst0(low)->Value = 0;
    Gia_ManForEachCi(g, obj, i)
        if ( pAlias[i] < 0 )
            Gia_ManCi(low, k++)->Value = Gia_ObjToLit(g, obj);
    assert(k == Gia_ManCiNum(low));
    Gia_ManForEachAnd(low, obj, i)
        obj->Value = Gia_ManAppendAnd(g, Gia_ObjFanin0Copy(obj), Gia_ObjFanin1Copy(obj));
    Vec_IntForEachEntry( vCuts, iCut, i )
    {
        pPairs[2*i] = Gia_ObjFanin0Copy(Gia_ManCo(low, i));
        pPairs[2*i+1] = pDrivers[i];
        pAlias[iCut] = -1;
    }
    m = sn_gia_substitute_cis(g, pAlias, pPairs, 2*nBits, &reason, &cycle);
    if ( !m ) goto restore;
    while ( Gia_ManCiNum(m) < 6 ) Gia_ManAppendCi(m);
    Success = Sn_CecProve(p, m, NULL, NULL) == 1;
restore:
    Vec_IntForEachEntry( vCuts, iCut, i )
        pAlias[iCut] = Success ? pPairs[2*i] : pDrivers[i];
done:
    if ( low ) Gia_ManStop(low);
    if ( m ) Gia_ManStop(m);
    ABC_FREE(pDrivers);
    ABC_FREE(pPairs);
    return Success;
}

/**Function*************************************************************

  Synopsis    [Returns the LOOP word of one cut input, or -1 if it has none.]

***********************************************************************/
static int Sn_CecLoopWord( const sn_blast_boundary_t * b, int iCi, int * pFirst, int * pBits )
{
    const sn_blast_boundary_bit_t * bit;
    int i;
    if ( iCi < 0 || (size_t)iCi >= b->cis.size ) return -1;
    bit = &sn_vec_at(sn_blast_boundary_bit_t, &b->cis, iCi);
    if ( bit->kind != SN_BLAST_BOUNDARY_LOOP_OUTPUT || bit->owner >= b->loops.size || bit->port > (uint32_t)iCi )
        return -1;
    *pFirst = iCi - (int)bit->port;
    *pBits = (int)sn_vec_at(sn_blast_loop_t, &b->loops, bit->owner).width;
    if ( *pBits <= 0 || (size_t)*pBits > b->cis.size - *pFirst ) return -1;
    // The boundary enumerates each LOOP word in ascending port order.
    for ( i = 0; i < *pBits; ++i )
    {
        const sn_blast_boundary_bit_t * entry = &sn_vec_at(sn_blast_boundary_bit_t, &b->cis, *pFirst+i);
        if ( entry->kind != bit->kind || entry->owner != bit->owner || entry->port != (uint32_t)i ) return -1;
    }
    return (int)bit->owner;
}

/**Function*************************************************************

  Synopsis    [Tries a scalar cut, then the words blocking its extraction.]

  Description [Cutting one bit may leave another bit on the same cycle.
               Follow the cycle reported by substitution, trying each word
               once alone and then together with the words tried before.
               The joint cut handles a mapped netlist, which names every
               bit as its own word. Never treat a failed proof as
               independence.]

***********************************************************************/
static bool Sn_CecResolveLoop( void * pContext, Gia_Man_t * g, int * pAlias,
    const sn_blast_boundary_t * b, int * pCut, int * pWidth )
{
    Sn_Cec_t * p = (Sn_Cec_t *)pContext;
    Vec_Int_t * vWord = Vec_IntAlloc(16), * vAll = Vec_IntAlloc(16), * vDone = NULL;
    unsigned char * pTried = NULL;
    int i, iWord, iFirst, nBits, cycle, joint;
    Vec_IntPush(vWord, *pCut);
    if ( Sn_CecTryCut(p, g, pAlias, vWord, &cycle) )
        vDone = vWord;
    else if ( cycle >= 0 )
        pTried = ABC_CALLOC(unsigned char, b->loops.size);
    if ( pTried && Sn_CecLoopWord(b, *pCut, &iFirst, &nBits) >= 0 && nBits == 1 )
    {
        // This scalar is a complete word, already tried alone.
        pTried[sn_vec_at(sn_blast_boundary_bit_t, &b->cis, *pCut).owner] = 1;
        Vec_IntPush(vAll, *pCut);
    }
    while ( pTried && !vDone && (iWord = Sn_CecLoopWord(b, cycle, &iFirst, &nBits)) >= 0 && !pTried[iWord] )
    {
        if ( p->nSeconds && Abc_Clock() >= p->Start + (abctime)p->nSeconds * CLOCKS_PER_SEC ) break;
        pTried[iWord] = 1;
        Vec_IntClear(vWord);
        for ( i = 0; i < nBits; ++i )
        {
            Vec_IntPush(vWord, iFirst+i);
            Vec_IntPush(vAll, iFirst+i);
        }
        if ( Sn_CecTryCut(p, g, pAlias, vWord, &cycle) )
            vDone = vWord;
        else if ( Vec_IntSize(vAll) > nBits )
        {
            if ( Sn_CecTryCut(p, g, pAlias, vAll, &joint) )
                vDone = vAll;
            else if ( joint >= 0 )
                cycle = joint;
        }
    }
    if ( vDone )
    {
        *pCut = Vec_IntFindMin(vDone);
        *pWidth = Vec_IntSize(vDone);
    }
    ABC_FREE(pTried);
    Vec_IntFree(vWord);
    Vec_IntFree(vAll);
    return vDone != NULL;
}

/**Function*************************************************************

  Synopsis    [Proves each residual clear/preset conjunction identically false.]

  Description [Rewriting can obscure mutual exclusion, for example when
               an asynchronous load is implemented by two factored controls.
               Never assume the controls are exclusive merely because the
               same collision is present on both sides of a comparison.]

***********************************************************************/
static int Sn_CecExclusion( void * pContext, Gia_Man_t * g, int First, int Count )
{
    Sn_Cec_t * p = (Sn_Cec_t *)pContext;
    Vec_Int_t * vPos = Vec_IntAlloc(16);
    Gia_Man_t * cone, * m;
    int i, Status;
    for ( i = 0; i < Count; ++i )
        if ( sn_clock_co(g, First+i) ) Vec_IntPush(vPos, First+i);
    assert(Vec_IntSize(vPos));
    cone = Gia_ManDupCones(g, Vec_IntArray(vPos), Vec_IntSize(vPos), 1);
    while ( Gia_ManCiNum(cone) < 6 ) Gia_ManAppendCi(cone);
    m = Gia_ManTransformToDual(cone);
    Gia_ManStop(cone);
    Status = Sn_CecProve(p, m, NULL, NULL);
    if ( Status == 1 )
        fprintf(p->pOut, "@cec: proved clear/preset exclusion on %d state bits.\n", Vec_IntSize(vPos));
    else if ( m->pCexComb && (unsigned)m->pCexComb->iPo < (unsigned)Vec_IntSize(vPos) )
        fprintf(p->pErr, "@cec: conflicting clear/preset at state index %d.\n", Vec_IntEntry(vPos, m->pCexComb->iPo)-First);
    Gia_ManStop(m);
    Vec_IntFree(vPos);
    return Status;
}

/**Function*************************************************************

  Synopsis    [Opens feedback and accepts controls without a proof, for matching only.]

  Description [Name matching needs the interface and never calls SAT. The
               resulting functions are not compared. A zero width tells the
               extraction that nothing was proved.]

***********************************************************************/
static bool Sn_CecOpenLoop( void * pContext, Gia_Man_t * g, int * pAlias,
    const sn_blast_boundary_t * b, int * pCut, int * pWidth )
{
    (void)pContext; (void)g; (void)b;
    pAlias[*pCut] = 0;
    *pWidth = 0;
    return true;
}
static int Sn_CecSkipExclusion( void * pContext, Gia_Man_t * g, int First, int Count )
{
    (void)pContext; (void)g; (void)First; (void)Count;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Returns the first bit of each port of one direction, then the total.]

***********************************************************************/
static Vec_Int_t * Sn_CecPortBits( const sn_module_t * m, sn_obj_type_t Type )
{
    Vec_Int_t * vBits = Vec_IntAlloc((int)m->type_objects[Type].size + 1);
    int Bits = 0;
    for ( size_t i = 0; i < m->type_objects[Type].size; ++i )
    {
        Vec_IntPush(vBits, Bits);
        Bits += (int)sn_obj_width(m, sn_vec_at(sn_obj_id_t, &m->type_objects[Type], i));
    }
    Vec_IntPush(vBits, Bits);
    return vBits;
}

/**Function*************************************************************

  Synopsis    [Releases the port dependencies of one definition.]

***********************************************************************/
static void Sn_CecDepsFree( Sn_CecDeps_t * p )
{
    if ( !p ) return;
    Vec_IntFreeP(&p->vIns);
    Vec_IntFreeP(&p->vOuts);
    Vec_IntFreeP(&p->vFirst);
    Vec_IntFreeP(&p->vBits);
    ABC_FREE(p);
}

/**Function*************************************************************

  Synopsis    [Finds combinational feedback closed through child ports.]

  Description [A module proved under free child outputs decides nothing
               about a path leaving through an input of a child and coming
               back through an output of the same child. Search the AIG of
               the module extended by the port dependencies of its children,
               known because children are visited first. Opaque cuts and
               state end a path, as in the flat check. Then record the input
               bits reaching each output bit, for the parents. A definition
               with too many pairs keeps one common bound, which can only
               report more feedback. Returns 1 if acyclic, 0 on feedback
               and -1 if the ports cannot be followed.]

***********************************************************************/
static int Sn_CecFeedback( Sn_Cec_t * p, int Side, sn_module_id_t Id, Gia_Man_t * g, Vec_Int_t ** vRefs, int fRoot )
{
    const sn_design_t * d = p->Side[Side].pDesign;
    const sn_module_t * m = sn_design_get_module_const(d, Id);
    Sn_CecDeps_t * pDeps = ABC_CALLOC(Sn_CecDeps_t, 1), * pKid;
    Vec_Ptr_t * vKids = Vec_PtrAlloc(16);  // dependencies of the child in each instance slot
    Vec_Wec_t * vPins = Vec_WecAlloc(16);  // output observing each input bit of that child
    Vec_Int_t * vStack = Vec_IntAlloc(100), * vOrder = Vec_IntAlloc(1000);
    Vec_Int_t * vPis = Vec_IntAlloc(100), * vPairs = Vec_IntAlloc(100), * vOff;
    int * pSlot = ABC_FALLOC(int, m->obj_types.size + 1);
    // Per input and per output: instance slot or -2 for a top port, then the bit.
    int * pCi = ABC_FALLOC(int, 2*Gia_ManCiNum(g) + 1), * pCo = ABC_FALLOC(int, 2*Gia_ManCoNum(g) + 1);
    int * pPos = ABC_FALLOC(int, Gia_ManCiNum(g) + 1), * pInfo;
    char * pMark = NULL;
    word * pSim = NULL, Sim;
    Gia_Obj_t * pObj;
    int nObjs = Gia_ManObjNum(g), nCone = 0, nOuts, Result = -1;
    int i, j, k, iObj, iNext, Slot, Beg, End, Base, Pass;
    pDeps->vIns = Sn_CecPortBits(m, SN_PI);
    pDeps->vOuts = Sn_CecPortBits(m, SN_PO);
    nOuts = Vec_IntEntryLast(pDeps->vOuts);
    if ( g->pMuxes ) goto done;
    for ( k = 0; k < 2; ++k )
        for ( i = 0; i + 3 < Vec_IntSize(vRefs[k]); i += 4 )
        {
            int Index = Vec_IntEntry(vRefs[k], i), Inst = Vec_IntEntry(vRefs[k], i+1);
            int Port = Vec_IntEntry(vRefs[k], i+2), Bit = Vec_IntEntry(vRefs[k], i+3);
            if ( Index < 0 || Index >= (k ? Gia_ManCoNum(g) : Gia_ManCiNum(g)) ) goto done;
            if ( Inst < 0 )
            {
                Slot = -2;
                vOff = k ? pDeps->vOuts : pDeps->vIns;
            }
            else
            {
                sn_module_id_t Child;
                if ( (size_t)Inst >= m->obj_types.size || sn_obj_type(m, (sn_obj_id_t)Inst) != SN_INST ) goto done;
                Child = sn_inst_module_id(m, (sn_obj_id_t)Inst);
                if ( sn_module_is_blackbox(sn_design_get_module_const(d, Child)) ) continue;
                if ( pSlot[Inst] < 0 )
                {
                    pKid = (Sn_CecDeps_t *)Vec_PtrEntry(p->vDeps[Side], (int)Child);
                    if ( !pKid ) goto done;
                    pSlot[Inst] = Vec_PtrSize(vKids);
                    Vec_PtrPush(vKids, pKid);
                    Vec_IntFill(Vec_WecPushLevel(vPins), Vec_IntEntryLast(pKid->vIns), -1);
                }
                Slot = pSlot[Inst];
                pKid = (Sn_CecDeps_t *)Vec_PtrEntry(vKids, Slot);
                // The input of a child is an output of this cut model.
                vOff = k ? pKid->vIns : pKid->vOuts;
            }
            if ( Port < 0 || Port + 1 >= Vec_IntSize(vOff) ||
                 Bit < 0 || Bit >= Vec_IntEntry(vOff, Port+1) - Vec_IntEntry(vOff, Port) ) goto done;
            pInfo = (k ? pCo : pCi) + 2*Index;
            pInfo[0] = Slot;
            pInfo[1] = Vec_IntEntry(vOff, Port) + Bit;
            if ( k && Slot >= 0 ) Vec_IntWriteEntry(Vec_WecEntry(vPins, Slot), pInfo[1], Index);
        }
    // Depth-first search, from the outputs of the module and then from the
    // inputs of its children. An object met again while it is still open
    // closes a cycle, and the finishing order is topological. A child with
    // a common bound has one more object after the AIG, reached from each
    // of its marked outputs and reaching all its bounded inputs.
    pMark = ABC_CALLOC(char, nObjs + Vec_PtrSize(vKids) + 1);
    for ( Pass = 0; Pass < 2; ++Pass )
    {
        Gia_ManForEachCo( g, pObj, i )
        {
            if ( pCo[2*i] == -1 || (!Pass && pCo[2*i] != -2) || pMark[Gia_ObjId(g, pObj)] ) continue;
            pMark[Gia_ObjId(g, pObj)] = 1;
            Vec_IntPushTwo(vStack, Gia_ObjId(g, pObj), 0);
            while ( Vec_IntSize(vStack) )
            {
                iObj = Vec_IntEntry(vStack, Vec_IntSize(vStack)-2);
                k = Vec_IntEntry(vStack, Vec_IntSize(vStack)-1);
                pObj = iObj < nObjs ? Gia_ManObj(g, iObj) : NULL;
                pKid = NULL;
                iNext = -1;
                Slot = Beg = End = 0;
                if ( !pObj )
                {
                    Slot = iObj - nObjs;
                    pKid = (Sn_CecDeps_t *)Vec_PtrEntry(vKids, Slot);
                    End = Vec_IntSize(pKid->vBits);
                }
                else if ( Gia_ObjIsAnd(pObj) )
                {
                    if ( k < 2 ) iNext = k ? Gia_ObjFaninId1(pObj, iObj) : Gia_ObjFaninId0(pObj, iObj);
                }
                else if ( Gia_ObjIsCo(pObj) )
                {
                    if ( k < 1 ) iNext = Gia_ObjFaninId0(pObj, iObj);
                }
                else if ( Gia_ObjIsCi(pObj) && pCi[2*Gia_ObjCioId(pObj)] >= 0 )
                {
                    pInfo = pCi + 2*Gia_ObjCioId(pObj);
                    Slot = pInfo[0];
                    pKid = (Sn_CecDeps_t *)Vec_PtrEntry(vKids, Slot);
                    if ( pKid->fShared )
                    {
                        if ( k < 1 && Vec_IntEntry(pKid->vFirst, pInfo[1]) ) iNext = nObjs + Slot;
                        pKid = NULL;
                    }
                    else
                    {
                        Beg = Vec_IntEntry(pKid->vFirst, pInfo[1]);
                        End = Vec_IntEntry(pKid->vFirst, pInfo[1]+1);
                    }
                }
                if ( pKid )
                {
                    vOff = Vec_WecEntry(vPins, Slot);
                    for ( ; Beg + k < End && iNext < 0; ++k )
                        iNext = Vec_IntEntry(vOff, Vec_IntEntry(pKid->vBits, Beg + k));
                    if ( iNext >= 0 ) { iNext = Gia_ObjId(g, Gia_ManCo(g, iNext)); --k; }
                }
                if ( iNext < 0 )
                {
                    pMark[iObj] = 2;
                    Vec_IntPush(vOrder, iObj);
                    Vec_IntShrink(vStack, Vec_IntSize(vStack)-2);
                    continue;
                }
                Vec_IntWriteEntry(vStack, Vec_IntSize(vStack)-1, k+1);
                if ( pMark[iNext] == 1 )
                {
                    const char * pName = "a child";
                    for ( j = Vec_IntSize(vStack)-2; j >= 0; j -= 2 )
                    {
                        iObj = Vec_IntEntry(vStack, j);
                        if ( iObj < nObjs && Gia_ObjIsCo(Gia_ManObj(g, iObj)) )
                        {
                            pName = (char *)Vec_PtrEntry(g->vNamesOut, Gia_ObjCioId(Gia_ManObj(g, iObj)));
                            break;
                        }
                        if ( iObj == iNext ) break;
                    }
                    fprintf(p->pOut, "@cec: %s %s has combinational feedback through %s.\n",
                            Side ? "implementation" : "reference", sn_check_module_name(m), pName);
                    Result = 0;
                    goto done;
                }
                if ( pMark[iNext] == 0 )
                {
                    pMark[iNext] = 1;
                    Vec_IntPushTwo(vStack, iNext, 0);
                }
            }
        }
        if ( !Pass ) nCone = Vec_IntSize(vOrder);
    }
    Result = 1;
    if ( fRoot ) goto done;
    // Only the inputs and the logic seen from the outputs of the module matter.
    for ( i = 0; i < nCone; ++i )
    {
        iObj = Vec_IntEntry(vOrder, i);
        if ( iObj >= nObjs || !Gia_ObjIsCi(Gia_ManObj(g, iObj)) ) continue;
        j = Gia_ObjCioId(Gia_ManObj(g, iObj));
        if ( pCi[2*j] != -2 ) continue;
        pPos[j] = Vec_IntSize(vPis);
        Vec_IntPush(vPis, pCi[2*j+1]);
    }
    // Propagate 64 inputs at a time, or all of them at once for the bound.
    pSim = ABC_ALLOC(word, nObjs + Vec_PtrSize(vKids) + 1);
    pDeps->fShared = (double)nCone * (Vec_IntSize(vPis) / 64 + 1) > SN_CEC_DEPS_WORK;
    for ( Base = 0; Base < (pDeps->fShared ? 1 : Vec_IntSize(vPis)); Base += 64 )
    {
        for ( i = 0; i < nCone; ++i )
        {
            iObj = Vec_IntEntry(vOrder, i);
            pObj = iObj < nObjs ? Gia_ManObj(g, iObj) : NULL;
            pKid = NULL;
            Sim = 0;
            Slot = Beg = End = 0;
            if ( !pObj )
            {
                Slot = iObj - nObjs;
                pKid = (Sn_CecDeps_t *)Vec_PtrEntry(vKids, Slot);
                End = Vec_IntSize(pKid->vBits);
            }
            else if ( Gia_ObjIsAnd(pObj) )
                Sim = pSim[Gia_ObjFaninId0(pObj, iObj)] | pSim[Gia_ObjFaninId1(pObj, iObj)];
            else if ( Gia_ObjIsCo(pObj) )
                Sim = pSim[Gia_ObjFaninId0(pObj, iObj)];
            else if ( Gia_ObjIsCi(pObj) )
            {
                pInfo = pCi + 2*Gia_ObjCioId(pObj);
                j = pPos[Gia_ObjCioId(pObj)];
                if ( pInfo[0] == -2 && pDeps->fShared )
                    Sim = 1;
                else if ( pInfo[0] == -2 && j >= Base && j < Base + 64 )
                    Sim = (word)1 << (j - Base);
                if ( pInfo[0] >= 0 )
                {
                    Slot = pInfo[0];
                    pKid = (Sn_CecDeps_t *)Vec_PtrEntry(vKids, Slot);
                    if ( pKid->fShared )
                    {
                        if ( Vec_IntEntry(pKid->vFirst, pInfo[1]) ) Sim = pSim[nObjs + Slot];
                        pKid = NULL;
                    }
                    else
                    {
                        Beg = Vec_IntEntry(pKid->vFirst, pInfo[1]);
                        End = Vec_IntEntry(pKid->vFirst, pInfo[1]+1);
                    }
                }
            }
            if ( pKid )
            {
                vOff = Vec_WecEntry(vPins, Slot);
                for ( k = Beg; k < End; ++k )
                    if ( Vec_IntEntry(vOff, Vec_IntEntry(pKid->vBits, k)) >= 0 )
                        Sim |= pSim[Gia_ObjId(g, Gia_ManCo(g, Vec_IntEntry(vOff, Vec_IntEntry(pKid->vBits, k))))];
            }
            pSim[iObj] = Sim;
        }
        Gia_ManForEachCo( g, pObj, i )
        {
            if ( pCo[2*i] != -2 || !(Sim = pSim[Gia_ObjId(g, pObj)]) ) continue;
            if ( pDeps->fShared ) { Vec_IntPush(vPairs, pCo[2*i+1]); continue; }
            for ( k = 0; Sim; ++k, Sim >>= 1 )
                if ( Sim & 1 ) Vec_IntPushTwo(vPairs, pCo[2*i+1], Vec_IntEntry(vPis, Base + k));
        }
        if ( !pDeps->fShared && Vec_IntSize(vPairs) > 2 * SN_CEC_DEPS_MAX )
        {
            // Start again with the bound.
            pDeps->fShared = 1;
            Vec_IntClear(vPairs);
            Base = -64;
        }
    }
    pDeps->vFirst = Vec_IntStart(nOuts + 1);
    if ( pDeps->fShared )
    {
        Vec_IntForEachEntry( vPairs, k, i )
            Vec_IntWriteEntry(pDeps->vFirst, k, 1);
        pDeps->vBits = Vec_IntDup(vPis);
    }
    else
    {
        // Group the pairs by output bit.
        for ( i = 0; i < Vec_IntSize(vPairs); i += 2 )
            Vec_IntAddToEntry(pDeps->vFirst, Vec_IntEntry(vPairs, i) + 1, 1);
        for ( i = 0; i < nOuts; ++i )
            Vec_IntAddToEntry(pDeps->vFirst, i + 1, Vec_IntEntry(pDeps->vFirst, i));
        pDeps->vBits = Vec_IntStart(Vec_IntSize(vPairs) / 2);
        vOff = Vec_IntDup(pDeps->vFirst);
        for ( i = 0; i < Vec_IntSize(vPairs); i += 2 )
        {
            k = Vec_IntEntry(vPairs, i);
            Vec_IntWriteEntry(pDeps->vBits, Vec_IntEntry(vOff, k), Vec_IntEntry(vPairs, i+1));
            Vec_IntAddToEntry(vOff, k, 1);
        }
        Vec_IntFree(vOff);
    }
    Vec_PtrWriteEntry(p->vDeps[Side], (int)Id, pDeps);
    pDeps = NULL;
done:
    if ( Result < 0 )
        fprintf(p->pOut, "@cec: cannot follow the child ports of %s %s.\n",
                Side ? "implementation" : "reference", sn_check_module_name(m));
    Sn_CecDepsFree(pDeps);
    Vec_PtrFree(vKids);
    Vec_WecFree(vPins);
    Vec_IntFree(vStack);
    Vec_IntFree(vOrder);
    Vec_IntFree(vPis);
    Vec_IntFree(vPairs);
    ABC_FREE(pSlot);
    ABC_FREE(pCi);
    ABC_FREE(pCo);
    ABC_FREE(pPos);
    ABC_FREE(pMark);
    ABC_FREE(pSim);
    return Result;
}

/**Function*************************************************************

  Synopsis    [Checks all paired endpoints in one scope. -2 denotes a refusal.]

***********************************************************************/
static int Sn_CecScope( Sn_Cec_t * p, sn_module_id_t x, sn_module_id_t y, int fChildren )
{
    Gia_Man_t * g[2] = {NULL, NULL}, * m = NULL;
    Vec_Int_t * vRefs[2] = {NULL, NULL}, * vPairs = NULL;
    int * pIn = NULL, * pOut = NULL;
    sn_clock_options_t Opt;
    bool fOpaque = false;
    const sn_module_t * top = sn_design_get_module_const(p->Side[0].pDesign, x);
    int fRoot = x == p->Side[0].Top && y == p->Side[1].Top;
    int Status = -2, i, nIn = 0, nOut = 0, nRegIn = 0, nRegOut = 0;
    memset(&Opt, 0, sizeof(Opt));
    Opt.transition = Opt.named_states = Opt.state_actions = Opt.cec = true;
    Opt.allow_macros = p->fMacros != 0;
    Opt.physical_names = p->fPhysical != 0;
    Opt.opaque_used = &fOpaque;
    // Matching only needs the interface and never calls SAT.
    Opt.prove_exclusion = p->fMatchOnly ? Sn_CecSkipExclusion : Sn_CecExclusion;
    Opt.resolve_loop = p->fMatchOnly ? Sn_CecOpenLoop : Sn_CecResolveLoop;
    Opt.exclusion_context = p;
    Opt.module_cuts = fChildren != 0;
    Opt.verbose = p->fVerbose != 0;
    for ( i = 0; i < 2; ++i )
    {
        sn_design_t * d = p->Side[i].pDesign;
        sn_module_id_t id = i ? y : x;
        const char * reason = NULL;
        const char * name = sn_check_module_name(sn_design_get_module_const(d, id));
        // A definition paired more than once keeps its first analysis.
        int fPorts = fChildren && !p->fMatchOnly && !Vec_PtrEntry(p->vDeps[i], (int)id);
        fprintf(p->pOut, "@cec: %s %s%s.\n", i ? "implementation" : "reference", name,
                fChildren ? " (child ports cut)" : "");
        Opt.port_refs[0] = vRefs[0] = fPorts ? Vec_IntAlloc(100) : NULL;
        Opt.port_refs[1] = vRefs[1] = fPorts ? Vec_IntAlloc(100) : NULL;
        Opt.cec_side = i ? "implementation" : "reference";
        Opt.cell_cuts = p->fCells ? p->Side[i].pCuts : NULL;
        g[i] = sn_design_clock_abstract(d, id, Opt, p->pOut, &reason);
        if ( !g[i] )
        {
            // A control or feedback proof cut short by -T decides nothing.
            if ( p->nSeconds && Abc_Clock() >= p->Start + (abctime)p->nSeconds * CLOCKS_PER_SEC )
            {
                fprintf(p->pOut, "@cec: time limit reached while extracting %s.\n", name);
                Status = -1;
            }
            else
                fprintf(p->pErr, "@cec: cannot extract %s: %s.\n", name, reason ? reason : "invalid signature");
            goto done;
        }
        if ( Gia_ManRegNum(g[i]) || !Gia_ManCoNum(g[i]) ||
             Gia_ManCiNum(g[i]) != Vec_PtrSize(g[i]->vNamesIn) ||
             Gia_ManCoNum(g[i]) != Vec_PtrSize(g[i]->vNamesOut) )
        { fprintf(p->pErr, "@cec: incomplete or empty interface.\n"); goto done; }
        // Free child outputs do not cover feedback through a child.
        if ( fPorts && Sn_CecFeedback(p, i, id, g[i], vRefs, fRoot) != 1 ) goto done;
        Vec_IntFreeP(&vRefs[0]);
        Vec_IntFreeP(&vRefs[1]);
    }
    pIn = Sn_CecAlign(p, g[0]->vNamesIn, g[1]->vNamesIn, "input", &nRegIn);
    pOut = Sn_CecAlign(p, g[0]->vNamesOut, g[1]->vNamesOut, "observation", &nRegOut);
    if ( !pIn || !pOut ) goto done;
    if ( nRegIn || nRegOut )
        fprintf(p->pOut, "@cec: _reg suffix matched %d state input%s and %d observations.\n",
                nRegIn, nRegIn == 1 ? "" : "s", nRegOut);
    p->fConditional |= fOpaque;
    for ( i = 0; i < Gia_ManCiNum(g[0]); ++i )
        nIn += pIn[i] != i;
    for ( i = 0; i < Gia_ManCoNum(g[0]); ++i )
        nOut += pOut[i] != i;
    fprintf(p->pOut, "@cec: matched %d inputs and %d observations by name (%d and %d reordered).\n",
            Gia_ManCiNum(g[0]), Gia_ManCoNum(g[0]), nIn, nOut);
    if ( p->fMatchOnly && !(p->pReset && fRoot) ) { Status = 1; goto done; }
    vPairs = Vec_IntAlloc(16);
    m = Sn_CecMiter(p, g[0], g[1], pIn, pOut, fRoot ? top : NULL, vPairs);
    if ( !m ) goto done;
    if ( p->fMatchOnly ) { Status = 1; goto done; }
    Status = Sn_CecProve(p, m, g[0], vPairs);
    if ( Status == 0 && !Sn_CecReplay(p, m, g[0], g[1], pOut, fChildren ? sn_check_module_name(top) : NULL) )
    {
        fprintf(p->pErr, "@cec: no replayable witness, withholding mismatch verdict.\n");
        Status = -1;
    }
    if ( Status == 1 ) ++p->nModules;
    if ( Status == 1 && p->pPoints ) Sn_CecRecord(p, x, y, g, pIn, pOut);
done:
    ABC_FREE(pIn);
    ABC_FREE(pOut);
    Vec_IntFreeP(&vPairs);
    Vec_IntFreeP(&vRefs[0]);
    Vec_IntFreeP(&vRefs[1]);
    if ( m ) Gia_ManStop(m);
    for ( i = 0; i < 2; ++i ) if ( g[i] ) Gia_ManStop(g[i]);
    return Status;
}

/**Function*************************************************************

  Synopsis    [Collects definition pairs by matched occurrences, including specializations.]

  Description [A definition can be paired with more than one specialization.
               Every child pin remains an obligation at its parent.]

***********************************************************************/
static int Sn_CecChildren( Sn_Cec_t * p, const sn_module_t * a, const sn_module_t * b, Vec_Int_t * vPairs )
{
    Vec_Ptr_t * vNames[2];
    int * pPerm, i, k, Good = 1;
    for ( k = 0; k < 2; ++k )
    {
        const sn_module_t * m = k ? b : a;
        vNames[k] = Vec_PtrAlloc(m->type_objects[SN_INST].size);
        for ( size_t j = 0; j < m->type_objects[SN_INST].size; ++j )
        {
            sn_obj_id_t obj = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], j);
            const char * name = sn_obj_name_id(m, obj) == SN_INVALID_ID ? NULL : sn_obj_name(m, obj);
            if ( !name || !*name ) Good = 0;
            Vec_PtrPush(vNames[k], (void *)name);
        }
    }
    pPerm = Good ? Sn_CecAlign(p, vNames[0], vNames[1], "child instance", NULL) : NULL;
    if ( !pPerm ) Good = 0;
    for ( i = 0; Good && i < Vec_PtrSize(vNames[0]); ++i )
    {
        sn_module_id_t x = sn_inst_module_id(a, sn_vec_at(sn_obj_id_t, &a->type_objects[SN_INST], i));
        sn_module_id_t y = sn_inst_module_id(b, sn_vec_at(sn_obj_id_t, &b->type_objects[SN_INST], pPerm[i]));
        const sn_module_t * c = sn_design_get_module_const(a->design, x);
        const sn_module_t * d = sn_design_get_module_const(b->design, y);
        if ( sn_module_is_blackbox(c) || sn_module_is_blackbox(d) )
        {
            Good = p->fMacros && sn_module_is_blackbox(c) && sn_module_is_blackbox(d)
                && !strcmp(sn_check_module_name(c), sn_check_module_name(d));
            if ( !Good ) fprintf(p->pErr, "@cec: incompatible or unauthorized opaque child.\n");
        }
        else Vec_IntPushTwo(vPairs, (int)x, (int)y);
    }
    ABC_FREE(pPerm);
    Vec_PtrFree(vNames[0]);
    Vec_PtrFree(vNames[1]);
    return Good;
}

/**Function*************************************************************

  Synopsis    [Proves one module pair once, after the pairs of its children.]

  Description [Children come first because the feedback check of a parent
               uses their port dependencies.]

***********************************************************************/
static int Sn_CecVisit( Sn_Cec_t * p, Abc_Nam_t * pSeen, sn_module_id_t x, sn_module_id_t y )
{
    const sn_module_t * a = sn_design_get_module_const(p->Side[0].pDesign, x);
    const sn_module_t * b = sn_design_get_module_const(p->Side[1].pDesign, y);
    int fRoot = x == p->Side[0].Top && y == p->Side[1].Top;
    Vec_Int_t * vPairs;
    char Key[64];
    int Found, i, Status = 1;
    snprintf(Key, sizeof(Key), "%u/%u", x, y);
    Abc_NamStrFindOrAdd(pSeen, Key, &Found);
    if ( Found ) return 1;
    vPairs = Vec_IntAlloc(16);
    if ( !Sn_CecChildren(p, a, b, vPairs) ) Status = -2;
    for ( i = 0; Status == 1 && i < Vec_IntSize(vPairs); i += 2 )
        Status = Sn_CecVisit(p, pSeen, (sn_module_id_t)Vec_IntEntry(vPairs, i), (sn_module_id_t)Vec_IntEntry(vPairs, i+1));
    // Without behavioral children, the root has no artificial cut
    // inputs. Its replayed witness already applies to the whole design.
    if ( Status == 1 )
        Status = Sn_CecScope(p, x, y, !fRoot || Vec_IntSize(vPairs) > 0);
    Vec_IntFree(vPairs);
    return Status;
}

/**Function*************************************************************

  Synopsis    [Proves each corresponding module pair once under free input ports.]

***********************************************************************/
static int Sn_CecHierarchy( Sn_Cec_t * p )
{
    Sn_CecSide_t Original = p->Side[0];
    Abc_Nam_t * seen = Abc_NamStart(100, 20);
    int Status = 1, i, k;
    if ( p->Wrap )
    {
        // A flat retry always goes back to the unwrapped original.
        p->Side[0].pDesign = sn_design_dup(Original.pDesign);
        if ( !p->Side[0].pDesign || Sn_CecWrapArith(p->Side[0].pDesign, &p->Side[0].Top,
                p->Wrap, p->pOut, p->pErr) < 0 )
            Status = -2;
    }
    if ( Status == 1 )
    {
        for ( k = 0; k < 2; ++k )
            p->vDeps[k] = Vec_PtrStart((int)p->Side[k].pDesign->modules.size);
        Status = Sn_CecVisit(p, seen, p->Side[0].Top, p->Side[1].Top);
        for ( k = 0; k < 2; ++k )
        {
            for ( i = 0; i < Vec_PtrSize(p->vDeps[k]); ++i )
                Sn_CecDepsFree((Sn_CecDeps_t *)Vec_PtrEntry(p->vDeps[k], i));
            Vec_PtrFreeP(&p->vDeps[k]);
        }
    }
    Abc_NamStop(seen);
    if ( p->Wrap )
    {
        sn_design_destroy(p->Side[0].pDesign);
        p->Side[0] = Original;
    }
    return Status;
}

/**Function*************************************************************

  Synopsis    [Parses a nonnegative command argument with overflow checking.]

***********************************************************************/
static int Sn_CecNumber( const char * pText, int * pValue )
{
    char * end;
    long value;
    errno = 0;
    value = strtol(pText, &end, 10);
    if ( errno || !*pText || *end || value < 0 || value > INT_MAX ) return 0;
    *pValue = (int)value;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Name-matched compositional CEC over the two-state SN interpretation.]

***********************************************************************/
int Sn_CommandCec( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Cec_t run, * p = &run;
    Abc_Cex_t * empty = NULL;
    int c, nFiles, Status = -2, Ret = 1, fKeep = 0, fStop = 0;
    memset(p, 0, sizeof(*p));
    p->pOut = Abc_FrameReadOut(pAbc);
    p->pErr = Abc_FrameReadErr(pAbc);
    pAbc->Status = -1;
    pAbc->nFrames = 0;
    Abc_FrameReplaceCex(pAbc, &empty);
    Vec_IntFreeP(&pAbc->vStatuses);
    // Accept the original spelling in existing synthesis scripts.
    if ( argc == 2 && (!strcmp(argv[1], "-s") || !strcmp(argv[1], "-S")) )
    {
        Sn_Man_t * pSn = Sn_AbcGetMan(pAbc);
        if ( !pSn || pSn->Revision != pSn->CecReadRevision )
        {
            fprintf(p->pErr, "@cec: use -s immediately after reading a design, before synthesis.\n");
            return 1;
        }
        pSn->fCecSave = 1;
        fprintf(p->pOut, "@cec: will retain this design on the first change. No comparison performed.\n");
        return 0;
    }
    p->Read.vDefines = Vec_PtrAlloc(4);
    p->Read.vBlackboxes = Vec_PtrAlloc(4);
    p->Read.vLibraries = Vec_PtrAlloc(4);
    p->Read.fPreserveState = p->Read.fStrictModules = 1;
    p->vExtra = Vec_PtrAlloc(4);
    p->nConflicts = 1000;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "M:D:F:B:L:G:T:C:R:O:A:acubpmkenvh")) != EOF )
    {
        switch ( c )
        {
        case 'M': p->Read.pTop = globalUtilOptarg; break;
        case 'D': Vec_PtrPush(p->Read.vDefines, (void *)globalUtilOptarg); break;
        case 'F': Vec_PtrPush(p->vExtra, (void *)globalUtilOptarg); break;
        case 'B': Vec_PtrPush(p->Read.vBlackboxes, (void *)globalUtilOptarg); p->fMacros = 1; break;
        case 'L': Vec_PtrPush(p->Read.vLibraries, Abc_UtilStrsav((char *)globalUtilOptarg)); break;
        case 'G': if ( !Sn_ReadLibList(p->Read.vLibraries, globalUtilOptarg) ) goto done; break;
        case 'T': if ( !Sn_CecNumber(globalUtilOptarg, &p->nSeconds) ) goto usage; break;
        case 'C': if ( !Sn_CecNumber(globalUtilOptarg, &p->nConflicts) ) goto usage; break;
        case 'R': if ( p->pReset ) goto usage; p->pReset = globalUtilOptarg; break;
        case 'O': if ( p->pExport ) goto usage; p->pExport = globalUtilOptarg; break;
        case 'A':
            if ( !strcmp(globalUtilOptarg, "mul") ) p->Wrap = SN_WRAP_MUL;
            else if ( !strcmp(globalUtilOptarg, "mul,add") ) p->Wrap = SN_WRAP_MUL | SN_WRAP_ADD;
            else if ( !strcmp(globalUtilOptarg, "mul,mod") ) p->Wrap = SN_WRAP_MUL | SN_WRAP_MOD;
            else if ( !strcmp(globalUtilOptarg, "mul,add,mod") ) p->Wrap = SN_WRAP_MUL | SN_WRAP_ADD | SN_WRAP_MOD;
            else goto usage;
            break;
        case 'a': p->fLower ^= 1; break;
        case 'c': p->fMulti ^= 1; break;
        case 'u': p->fMacros = 1; break;
        case 'b': p->fCells ^= 1; break;
        case 'p': p->fPhysical ^= 1; break;
        case 'm': p->fHier ^= 1; break;
        case 'k': fKeep ^= 1; break;
        case 'e': fStop ^= 1; break;
        case 'n': p->fMatchOnly ^= 1; break;
        case 'v': p->fVerbose ^= 1; break;
        default: goto usage;
        }
    }
    nFiles = argc - globalUtilOptind;
    if ( nFiles > 2 || (p->fMulti && !p->fLower) || (fKeep && !p->fHier) || (p->pExport && p->fMatchOnly) ||
         (p->Wrap && (!nFiles || !p->fHier)) ||
         (!nFiles && (Vec_PtrSize(p->Read.vDefines) || Vec_PtrSize(p->vExtra) ||
                      Vec_PtrSize(p->Read.vLibraries) || Vec_PtrSize(p->Read.vBlackboxes))) )
        goto usage;
    c = Sn_CecInputs(p, Sn_AbcGetMan(pAbc), nFiles, argv + globalUtilOptind);
    if ( c < 0 ) { Ret = 0; goto done; }
    if ( !c )
    { fprintf(p->pErr, "@cec: could not prepare the two designs. Comparison not performed.\n"); goto done; }
    if ( !Sn_CecCheckCells(p) )
    { fprintf(p->pErr, "@cec: Liberty inventory prevents comparison. No proof performed.\n@cec: comparison refused.\n"); goto done; }
    if ( p->pExport && !Sn_CecStartPoints(p) )
    { fprintf(p->pErr, "@cec: cannot buffer proof report.\n"); goto done; }
    fprintf(p->pOut, "@cec: two-state SN, %s names, arbitrary corresponding state. No initial-state or timing claim.\n",
            p->fPhysical ? "physical instance" : "logical state");
    fprintf(p->pOut, "@cec: comparing outputs, state updates, clocks/gates, async activity and forced values.\n");
    if ( p->pReset )
        fprintf(p->pOut, "@cec: outputs and updates constrained by %s. Async controls, triggers and box pins remain unconstrained.\n", p->pReset);
    p->Start = Abc_Clock();
    if ( p->fHier ) Status = Sn_CecHierarchy(p);
    if ( p->fHier && Status != 1 && !p->pCex )
    {
        // A free child input may actually be tied by a parent. A local
        // witness does not establish a difference at the selected root.
        if ( p->Wrap && !p->nSeconds && !fKeep )
        {
            fprintf(p->pOut, "@cec: skipping unlimited flat retry of wrapped arithmetic. Use -T to allow a bounded retry.\n");
            fKeep = 1;
        }
        if ( p->nSeconds && Abc_Clock() >= p->Start + (abctime)p->nSeconds * CLOCKS_PER_SEC )
            fKeep = 1;
        fprintf(p->pOut, "@cec: local proof incomplete%s.\n", fKeep ? "" : ", retrying the complete flat scope");
        if ( Status == 0 ) Status = -1;
        p->fConditional = p->nModules = 0;
        if ( p->pPoints && !fKeep && !Sn_CecStartPoints(p) )
        { fprintf(p->pErr, "@cec: cannot reset proof report.\n"); goto done; }
    }
    if ( !p->fHier || (Status != 1 && !fKeep && !p->pCex) )
        Status = Sn_CecScope(p, p->Side[0].Top, p->Side[1].Top, 0);
    if ( p->fConditional )
        fprintf(p->pOut, "@cec: CONDITIONAL on equivalent opaque devices with shared outputs. Box inputs checked as observations.\n");
    if ( p->fMatchOnly && Status == 1 )
    {
        fprintf(p->pOut, "@cec: names matched. No functional proof requested.\n");
        Ret = 0;
        goto done;
    }
    pAbc->Status = Status < 0 ? -1 : Status;
    if ( p->pCex ) Abc_FrameReplaceCex(pAbc, &p->pCex);
    if ( Status == 1 )
    {
        fprintf(p->pOut, "@cec: Networks are equivalent. Proved %d scope(s) in %.2f s.\n", p->nModules,
                (double)(Abc_Clock() - p->Start) / CLOCKS_PER_SEC);
        if ( p->pExport && !Sn_CecExport(p) )
        { fprintf(p->pErr, "@cec: cannot create %s. Use a new writable file.\n", p->pExport); goto done; }
        Ret = 0;
    }
    else if ( Status == 0 ) fprintf(p->pOut, "@cec: Networks are NOT EQUIVALENT.\n");
    else if ( Status == -1 ) fprintf(p->pOut, "@cec: UNDECIDED.\n");
    else fprintf(p->pErr, "@cec: comparison refused.\n");
    // As in &cec, a completed solver invocation returns command success.
    // Invalid inputs, failed exports and refusals remain command errors.
    if ( (Status == 0 || Status == -1) && !fStop && !p->fMatchOnly ) Ret = 0;
    goto done;
usage:
    Abc_Print(-2, "usage: @cec -s | @cec [-M top] [-D def] [-F file] [-B box] [-L lib] [-G list] [-R list] [-O file] [-A ops] [-TC num] [-acubpmkenvh] [ref [impl]]\n"
                  "\t          name-matched combinational equivalence of SN designs using &cec\n"
                  "\t          try a trailing _reg on unmatched FF and latch names after exact matches\n"
                  "\t-s       : retain the current read for later checks, before synthesis\n"
                  "\t-M <str> : select top module [default = design top]\n"
                  "\t-D <str> : HDL macro definition, repeatable\n"
                  "\t-F <str> : additional HDL source for each HDL operand, repeatable\n"
                  "\t-B <str> : abstract a declared HDL module, repeatable (implies -u)\n"
                  "\t-L <str> : Liberty file for HDL import, repeatable (requires -M)\n"
                  "\t-G <str> : list of Liberty files for HDL import\n"
                  "\t-R <str> : scalar input constraints on outputs/updates, e.g. rst_n=1\n"
                  "\t-O <str> : write proved observation pairs to a new CSV file\n"
                  "\t-A <str> : reproduce @wrap_arith on a reference file with -m (mul[,add][,mod])\n"
                  "\t-T <num> : approximate proof time limit in seconds [default = 0, unlimited]\n"
                  "\t           unfinished sweeps are discarded on timeout (legacy fallback may overrun)\n"
                  "\t-C <num> : SAT conflicts per node [default = 1000]\n"
                  "\t-a       : toggle lowering all native memories on both sides [default = no]\n"
                  "\t-c       : toggle same-clock multi-write lowering with -a [default = no]\n"
                  "\t-u       : allow declared opaque modules as conditional cuts [default = no]\n"
                  "\t-b       : toggle conditional cuts for matching unsupported Liberty cells [default = no]\n"
                  "\t-p       : toggle physical cell names, ignoring sn_state_name [default = no]\n"
                  "\t-m       : toggle per-module proofs (flat retry for wrapped arithmetic needs -T) [default = no]\n"
                  "\t-k       : toggle keeping -m hierarchical without flat fallback [default = no]\n"
                  "\t-e       : toggle stopping the command chain on mismatch or undecided [default = no]\n"
                  "\t-n       : toggle matching names only, without SAT or CEC [default = no]\n"
                  "\t-v       : toggle detailed names and witness output [default = no]\n"
                  "\t-h       : print the command usage\n"
                  "\tref impl : HDL or binary SN. One file compares with current SN.\n"
                  "\t           No files compares saved and current SN (after @put for GIA edits).\n"
                  "\t           Diagnostics can include design names even with set snprofile.\n"
                  "\tExample: @slang -s -p design.sv; @cec -s; @blast -c; &dc2; @put; @cec\n"
                  "\tExample: @cec -M top -L cells.lib rtl.sv mapped.v\n");
done:
    Sn_CecClosePoints(p);
    if ( p->pCex ) Abc_CexFree(p->pCex);
    for ( int i = 0; i < 2; ++i )
    {
        ABC_FREE(p->Side[i].pCuts);
        if ( p->Side[i].fOwned ) sn_design_destroy(p->Side[i].pDesign);
    }
    Vec_PtrFree(p->vExtra);
    Vec_PtrFree(p->Read.vDefines);
    Vec_PtrFree(p->Read.vBlackboxes);
    Vec_PtrFreeFree(p->Read.vLibraries);
    return Ret;
}

ABC_NAMESPACE_IMPL_END
