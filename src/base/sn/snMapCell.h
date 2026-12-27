/**CFile****************************************************************

  FileName    [snMapCell.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [In-process natural-hierarchy standard-cell mapping.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snMapCell.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snMapCell_h
#define ABC__base__sn__snMapCell_h

#include "snNtk.h"
#include "snBlast.h"
#include "snPortConst.h"
#include "snAigClass.h"
#include "snStructure.h"

ABC_NAMESPACE_HEADER_START

// The callback borrows the MiniAIG and returns an owned mapped ABC network.
// Its ports must retain sn_partition_{i,o}<index> names in their original
// order. This is a correspondence guard, not an equivalence proof.
typedef Abc_Ntk_t* (*sn_map_cell_partition_fn)(void*, sn_module_id_t, const char*, Mini_Aig_t*);

typedef struct sn_map_cell_stats_t
{
    uint32_t mapped_modules, primitive_modules, empty_modules;
    uint64_t input_ands, mapping_ands, constant_loop_bits, output_cells;
    uint32_t reused_modules, reused_structures, cached_partitions;
    uint64_t reused_ands, constant_inputs, constant_outputs;
    sn_module_id_t failed_module;
} sn_map_cell_stats_t;

typedef struct sn_map_cell_profile_t
{
    abctime blast, fold, rebuild, slowest, constants, classes, index, construct, replace;
    sn_module_id_t slowest_module;
} sn_map_cell_profile_t;

static inline void sn_map_cell_port_name(char* name, size_t size, bool output, size_t index)
{
    snprintf(name, size, "sn_partition_%c%zu", output ? 'o' : 'i', index);
}

/**Function*************************************************************

  Synopsis    [Cofactors proved loop constants in a private AIG, retaining every boundary slot.]

***********************************************************************/
static inline bool sn_map_cell_fold_loop_constants(const sn_design_t* design,
    const sn_blast_boundary_t* boundary, Mini_Aig_t** aig, uint64_t* folded, const char** reason)
{
    Mini_Aig_t* source = *aig;
    Mini_Aig_t* result = NULL;
    int *inputs = NULL, *outputs = NULL, *copies = NULL;
    size_t i, ci = 0, co = 0;
    uint64_t count = 0;
    int node;
    bool success = false;
    *folded = 0;
    *reason = NULL;
    if (!boundary->loops.size) return true;
    *reason = "constant-loop boundary correspondence disagrees";
    if (!source || Mini_AigRegNum(source) || boundary->cis.size != (size_t)Mini_AigPiNum(source) ||
        boundary->cos.size != (size_t)Mini_AigPoNum(source)) return false;
    inputs = (int*)malloc(boundary->cis.size * sizeof(int));
    outputs = (int*)malloc(boundary->cos.size * sizeof(int));
    *reason = "constant-loop cofactor allocation failed";
    if ((!inputs && boundary->cis.size) || (!outputs && boundary->cos.size)) goto cleanup;
    for (i = 0; i < boundary->cis.size; ++i) inputs[i] = -1;
    for (i = 0; i < boundary->cos.size; ++i) outputs[i] = -1;
    *reason = "constant-loop boundary correspondence disagrees";
    for (i = 0; i < boundary->cis.size; ++i)
    {
        const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, &boundary->cis, i);
        const sn_blast_loop_t* loop;
        const sn_blast_boundary_bit_t* output;
        sn_module_id_t module;
        size_t endpoint;
        int value;
        if (bit->kind != SN_BLAST_BOUNDARY_LOOP_OUTPUT) continue;
        if (bit->owner >= boundary->loops.size || bit->signal.occurrence >= boundary->occurrences.size) goto cleanup;
        loop = &sn_vec_at(sn_blast_loop_t, &boundary->loops, bit->owner);
        if (loop->occurrence != bit->signal.occurrence || loop->loop_out != bit->signal.object ||
            bit->signal.bit >= loop->width) goto cleanup;
        endpoint = (size_t)loop->co_begin + bit->signal.bit;
        if (endpoint >= boundary->cos.size) goto cleanup;
        output = &sn_vec_at(sn_blast_boundary_bit_t, &boundary->cos, endpoint);
        if (output->kind != SN_BLAST_BOUNDARY_LOOP_INPUT || output->owner != bit->owner ||
            output->signal.occurrence != bit->signal.occurrence || output->signal.bit != bit->signal.bit) goto cleanup;
        module = sn_vec_at(sn_blast_occurrence_t, &boundary->occurrences, bit->signal.occurrence).module;
        if (module >= design->modules.size) goto cleanup;
        value = sn_wire_constant(sn_design_get_module_const(design, module), bit->signal.object, bit->signal.bit);
        if (value < 0) continue;
        inputs[i] = outputs[endpoint] = value;
        ++count;
    }
    if (!count) { success = true; goto cleanup; }
    *reason = "constant-loop cofactor allocation failed";
    copies = (int*)malloc((size_t)Mini_AigNodeNum(source) * sizeof(int));
    if (!copies) goto cleanup;
    result = Mini_AigStart();
    copies[0] = 0;
    for (node = 1; node < Mini_AigNodeNum(source); ++node)
    {
        int literal;
        if (Mini_AigNodeIsPi(source, node))
        {
            literal = Mini_AigCreatePi(result);
            copies[node] = inputs[ci] < 0 ? literal : inputs[ci];
            ++ci;
        }
        else
        {
            int fanin = Mini_AigNodeFanin0(source, node);
            literal = copies[fanin >> 1] ^ (fanin & 1);
            if (Mini_AigNodeIsPo(source, node))
            {
                *reason = "proved loop constant disagrees with its extracted output";
                if (outputs[co] >= 0 && outputs[co] != literal) goto cleanup;
                Mini_AigCreatePo(result, literal);
                copies[node] = literal;
                ++co;
            }
            else
            {
                fanin = Mini_AigNodeFanin1(source, node);
                copies[node] = Mini_AigAndProp(result, literal, copies[fanin >> 1] ^ (fanin & 1));
            }
        }
    }
    assert(ci == boundary->cis.size && co == boundary->cos.size);
    Mini_AigStop(source);
    *aig = result;
    result = NULL;
    *folded = count;
    success = true;
cleanup:
    if (result) Mini_AigStop(result);
    free(copies);
    free(outputs);
    free(inputs);
    if (success) *reason = NULL;
    return success;
}

/**Function*************************************************************

  Synopsis    [Extracts the exact partition supplied to the cell mapper.]

***********************************************************************/
static inline Mini_Aig_t* sn_map_cell_partition(const sn_design_t* d, sn_module_id_t id,
    sn_port_facts_t* facts, sn_blast_boundary_t* boundary, uint64_t* raw, uint64_t* folded,
    const char** reason, sn_map_cell_profile_t* profile, bool opaque_multistate)
{
    abctime start = profile ? Abc_ClockHr() : 0;
    sn_blast_options_t options = sn_blast_default_options();
    options.abstract_instances = true;
    options.opaque_sequential_gates = true;
    options.opaque_multistate_gates = opaque_multistate;
    if (facts)
    {
        options.port_constant = sn_port_constant;
        options.port_context = facts;
    }
    Mini_Aig_t* aig = sn_design_blast_hier_boundary_options(d,id,options,NULL,boundary);
    abctime blasted = profile ? Abc_ClockHr() : 0;
    if (profile) profile->blast += blasted - start;
    if (!aig) { *reason = "partition extraction failed"; return NULL; }
    *raw = (uint64_t)Mini_AigAndNum(aig);
    *folded = 0;
    bool memory = false;
    for (size_t i = 0; i < boundary->cis.size; ++i)
        memory |= sn_vec_at(sn_blast_boundary_bit_t, &boundary->cis, i).kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT;
    for (size_t i = 0; i < boundary->cos.size; ++i)
        memory |= sn_vec_at(sn_blast_boundary_bit_t, &boundary->cos, i).kind == SN_BLAST_BOUNDARY_MEMORY_INPUT;
    if (memory)
    {
        *reason = "generic memories must be mapped before hierarchical cell mapping";
        Mini_AigStop(aig);
        return NULL;
    }
    if (boundary->cos.size && !sn_map_cell_fold_loop_constants(d,boundary,&aig,folded,reason))
    {
        Mini_AigStop(aig);
        return NULL;
    }
    if (profile) profile->fold += Abc_ClockHr() - blasted;
    return aig;
}

typedef struct sn_map_partition_t
{
    sn_blast_boundary_t boundary;
    Mini_Aig_t* aig;
    uint64_t raw, folded;
} sn_map_partition_t;

typedef struct sn_map_class_t
{
    sn_module_id_t id, representative, source;
    bool repeated;
    sn_map_partition_t* saved;
    unsigned ands;
} sn_map_class_t;

static inline int sn_map_class_compare(const void* a, const void* b)
{
    const sn_map_class_t* x = (const sn_map_class_t*)a;
    const sn_map_class_t* y = (const sn_map_class_t*)b;
    if (x->representative != y->representative) return x->representative < y->representative ? -1 : 1;
    return (x->id > y->id) - (x->id < y->id);
}

/**Function*************************************************************

  Synopsis    [Finds identical word-level partitions before bit blasting.]

***********************************************************************/
static inline void sn_map_cell_structures(const sn_design_t* d, const uint8_t* reachable,
    const sn_port_facts_t* facts, sn_map_class_t* order)
{
    st__table* table = st__init_table(Sn_StructCompare, Sn_StructHash);
    for (sn_module_id_t id = 0; id < d->modules.size; ++id)
    {
        const sn_module_t* m = sn_design_get_module_const(d, id);
        order[id].id = order[id].representative = order[id].source = id;
        if (!reachable[id] || sn_module_is_technology_primitive(m)) continue;
        const uint32_t* ports = facts ? facts->ports[id] : NULL;
        size_t count = ports ? ports[m->type_objects[SN_PI].size] - ports[0] : 0;
        order[id].source = Sn_StructFind(table, m, count ? facts->values + ports[0] : NULL, count);
        if (order[id].source != id) order[order[id].source].repeated = true;
    }
    Sn_StructFree(table);
}

/**Function*************************************************************

  Synopsis    [Bounds the memory retained between classification and mapping.]

***********************************************************************/
static inline size_t sn_map_partition_bytes(const sn_blast_boundary_t* b, const Mini_Aig_t* aig)
{
    return sizeof(sn_map_partition_t) + sizeof(*aig) + (size_t)aig->nCap * sizeof(int) +
        b->occurrences.cap * sizeof(sn_blast_occurrence_t) + b->primitives.cap * sizeof(sn_blast_primitive_t) +
        b->registers.cap * sizeof(sn_blast_register_t) + b->loops.cap * sizeof(sn_blast_loop_t) +
        (b->cis.cap + b->cos.cap) * sizeof(sn_blast_boundary_bit_t);
}

/**Function*************************************************************

  Synopsis    [Groups equal partitions so only one mapped network is retained.]

***********************************************************************/
static inline bool sn_map_cell_classes(sn_design_t* d, const uint8_t* reachable, sn_port_facts_t* facts,
    sn_map_class_t* order, sn_map_cell_stats_t* stats, const char** reason, sn_profile_t* monitor,
    bool opaque_multistate)
{
    st__table* classes = st__init_table(Sn_AigKeyCompare,Sn_AigKeyHash);
    bool ok = classes != NULL;
    size_t remaining = 32u << 20;
    sn_map_cell_structures(d, reachable, facts, order);
    for (sn_module_id_t id = 0; ok && id < d->modules.size; ++id)
    {
        if (monitor) sn_profile_progress(monitor, "classify", "definitions", id, d->modules.size);
        if (!reachable[id] || sn_module_is_technology_primitive(sn_design_get_module_const(d,id))) continue;
        const sn_map_class_t* source = &order[order[id].source];
        if (source->id != id)
        {
            order[id].representative = source->representative;
            order[id].ands = source->ands;
            order[id].saved = source->saved;
            ++stats->reused_structures;
            continue;
        }
        sn_blast_boundary_t boundary;
        sn_blast_boundary_init(&boundary);
        uint64_t raw, folded;
        stats->failed_module = id;
        Mini_Aig_t* aig = sn_map_cell_partition(d,id,facts,&boundary,&raw,&folded,reason,NULL,opaque_multistate);
        ok = aig != NULL;
        if (ok && boundary.cos.size)
        {
            Gia_Man_t* gia = Gia_ManFromMiniAig(aig,NULL,0);
            Sn_AigKey_t* key = gia ? Sn_AigClassAdd(classes,gia,id) : NULL;
            if (!key) { ok = false; *reason = "cannot classify partition AIG"; }
            else { order[id].representative = key->Representative; order[id].ands = (unsigned)key->Ands; }
            if (gia) Gia_ManStop(gia);
            // With child instances cut, only the root module ID changes.
            // Save only repeated small partitions, keeping the ordinary
            // re-extraction path available when the budget is exhausted.
            size_t bytes = sn_map_partition_bytes(&boundary, aig);
            if (ok && order[id].repeated && boundary.occurrences.size == 1 && bytes <= remaining)
            {
                sn_map_partition_t* part = (sn_map_partition_t*)malloc(sizeof(*part));
                if (part)
                {
                    part->boundary = boundary;
                    part->aig = aig;
                    part->raw = raw;
                    part->folded = folded;
                    order[id].saved = part;
                    remaining -= bytes;
                    continue;
                }
            }
        }
        if (aig) Mini_AigStop(aig);
        sn_blast_boundary_destroy(&boundary);
    }
    Sn_AigClassesFree(classes);
    if (ok) qsort(order, d->modules.size, sizeof(*order), sn_map_class_compare);
    return ok;
}

// Like sn_design_map_lut_hierarchy, retains each shared module definition and
// treats child instances as cuts. Unlike the LUT harness, generic memories
// refuse instead of silently leaving an unmapped partition. The caller must
// supply a private design copy and install it only after this function succeeds.
// Mapping is deliberately serial/in-process; no BLIF or worker protocol here.
static inline bool sn_design_map_cell_hierarchy_bound(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason, sn_map_cell_profile_t* profile,
    bool propagate, bool reuse, FILE* progress, sn_mio_binding_t* checked, sn_profile_t* monitor,
    bool mapper_checked_ports, bool opaque_multistate)
{
    size_t count = design->modules.size;
    uint8_t* reachable = (uint8_t*)calloc(count, 1);
    sn_vec_t pending;
    bool success = false;
    sn_port_facts_t facts = {NULL, NULL, 0, 0, 0};
    sn_port_facts_t* constants = propagate ? &facts : NULL;
    sn_ntk_gates_t gates = {NULL, NULL, 0};
    sn_map_class_t* order = NULL;
    Abc_Ntk_t* network = NULL;
    sn_ntk_plan_t plan;
    memset(&plan, 0, sizeof(plan));
    abctime started = 0;
    memset(stats, 0, sizeof(*stats));
    if (profile) memset(profile, 0, sizeof(*profile));
    stats->failed_module = SN_INVALID_ID;
    *reason = "invalid library or allocation failure";
    sn_vec_init(&pending);
    if (!reachable || root >= count || !mio || !map || !design->library) goto cleanup;
    *sn_vec_push(sn_module_id_t, &pending) = root;
    while (pending.size)
    {
        sn_module_id_t id = sn_vec_at(sn_module_id_t, &pending, --pending.size);
        if (reachable[id]) continue;
        reachable[id] = 1;
        const sn_module_t* module = sn_design_get_module_const(design, id);
        for (size_t i = 0; i < module->type_objects[SN_INST].size; ++i)
            *sn_vec_push(sn_module_id_t, &pending) = sn_inst_module_id(module,
                sn_vec_at(sn_obj_id_t, &module->type_objects[SN_INST], i));
    }
    for (sn_module_id_t id = 0; id < count; ++id)
    {
        sn_module_t* module = sn_design_get_module(design, id);
        module->copy_ids.size = 0;
        module->copy_module = SN_INVALID_ID;
    }
    if (profile && propagate) started = Abc_ClockHr();
    if (propagate && !sn_port_facts_build(&facts,design,root,reachable))
    {
        *reason = "port constant analysis exceeded capacity";
        goto cleanup;
    }
    if (profile && propagate) profile->constants = Abc_ClockHr() - started;
    stats->constant_inputs = facts.inputs;
    stats->constant_outputs = facts.outputs;
    if (reuse)
    {
        if (profile) started = Abc_ClockHr();
        order = (sn_map_class_t*)calloc(count, sizeof(*order));
        if (!order || !sn_map_cell_classes(design,reachable,constants,order,stats,reason,monitor,opaque_multistate))
            goto cleanup;
        if (profile) profile->classes = Abc_ClockHr() - started;
    }
    sn_design_begin_rebuild(design);
    if (profile) started = Abc_ClockHr();
    if (!sn_ntk_gates_init(&gates, mio, checked))
    {
        *reason = "cannot index the selected mapping library";
        goto cleanup;
    }
    if (profile) profile->index = Abc_ClockHr() - started;
    for (sn_module_id_t index = 0; index < count; ++index)
    {
        if (monitor) sn_profile_progress(monitor, "map", "definitions", index, count);
        sn_module_id_t id = reuse ? order[index].id : index;

        if (!reachable[id]) continue;
        const sn_module_t* module = sn_design_get_module_const(design, id);
        if (sn_module_is_technology_primitive(module)) { ++stats->primitive_modules; continue; }
        abctime start = profile ? Abc_ClockHr() : 0;
        stats->failed_module = id;
        sn_name_id_t original_name = module->name;
        sn_blast_boundary_t boundary;
        sn_blast_boundary_init(&boundary);
        uint64_t raw, folded;
        sn_map_partition_t* part = reuse ? order[index].saved : NULL;
        Mini_Aig_t* aig;
        if (part)
        {
            // Borrow descriptors for this build only. The builder reads names,
            // state metadata and source annotations from the current module.
            boundary = part->boundary;
            sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, 0).module = id;
            raw = part->raw;
            folded = part->folded;
            aig = part->aig;
            ++stats->cached_partitions;
        }
        else
            aig = sn_map_cell_partition(design,id,constants,&boundary,&raw,&folded,reason,profile,opaque_multistate);
        if (!aig) { sn_blast_boundary_destroy(&boundary); goto cleanup; }
        if (!boundary.cos.size)
        {
            ++stats->empty_modules;
            Mini_AigStop(aig);
            sn_blast_boundary_destroy(&boundary);
            continue;
        }
        stats->input_ands += raw;
        stats->constant_loop_bits += folded;
        stats->mapping_ands += (uint64_t)Mini_AigAndNum(aig);
        if (reuse && id != order[index].representative)
        {
            assert(network);
            ++stats->reused_modules;
            stats->reused_ands += order[index].ands;
            if (progress)
            {
                fprintf(progress,"@map_cell module %u %s: %d ANDs, %d inputs, %d outputs\n",
                    id,sn_name_get(&design->names, original_name),Mini_AigAndNum(aig),Mini_AigPiNum(aig),Mini_AigPoNum(aig));
                fprintf(progress,"@map_cell module %u reuses mapper result from m%u\n",id,order[index].representative);
            }
        }
        else
        {
            sn_ntk_plan_destroy(&plan);
            if (network) Abc_NtkDelete(network);
            network = map(context, id, sn_name_get(&design->names, original_name), aig);
        }
        abctime mapped = profile ? Abc_ClockHr() : 0;
        if (!part) Mini_AigStop(aig);
        bool ports = network && (size_t)Abc_NtkCiNum(network) == boundary.cis.size &&
                     (size_t)Abc_NtkCoNum(network) == boundary.cos.size;
        // Only the built-in mapper checks names on the GIA itself. Other
        // callbacks must still return the documented ordered network names.
        if (ports && !plan.state.nodes && !mapper_checked_ports)
        {
            Abc_Obj_t* port;
            int index;
            char name[64];
            Abc_NtkForEachCi(network, port, index)
            {
                sn_map_cell_port_name(name, sizeof(name), false, (size_t)index);
                ports &= strcmp(name, Abc_ObjName(port)) == 0;
            }
            Abc_NtkForEachCo(network, port, index)
            {
                sn_map_cell_port_name(name, sizeof(name), true, (size_t)index);
                ports &= strcmp(name, Abc_ObjName(port)) == 0;
            }
        }
        sn_module_id_t replacement = SN_INVALID_ID;
        if (ports)
        {
            char temporary_name[80];
            unsigned suffix = 0;
            do { snprintf(temporary_name, sizeof(temporary_name), "__sn_cell_partition_%u_%u", id, suffix++); }
            while (sn_design_find_module(design, temporary_name) != SN_INVALID_ID);
            if (profile) started = Abc_ClockHr();
            if (plan.state.nodes ||
                sn_ntk_plan_prepare(&plan, design, network, mio, &boundary, reason, gates.index, NULL))
                replacement = sn_ntk_plan_build(&plan, design, id, &boundary, temporary_name, true, reason, NULL);
            if (profile) profile->construct += Abc_ClockHr() - started;
        }
        else *reason = "mapping failed or changed partition port correspondence";
        if (!part) sn_blast_boundary_destroy(&boundary);
        if (!reuse || index + 1 == count || order[index].representative != order[index+1].representative)
        {
            sn_ntk_plan_destroy(&plan);
            if (network) Abc_NtkDelete(network);
            network = NULL;
        }
        if (replacement == SN_INVALID_ID) goto cleanup;
        stats->output_cells += sn_design_get_module_const(design, replacement)->type_objects[SN_GATE].size;
        if (profile) started = Abc_ClockHr();
        sn_design_replace_appended_module(design, id, original_name, replacement);
        if (profile)
        {
            abctime end = Abc_ClockHr();
            profile->replace += end - started;
            profile->rebuild += end - mapped;
            if (!stats->mapped_modules || end - start > profile->slowest)
            {
                profile->slowest = end - start;
                profile->slowest_module = id;
            }
        }
        ++stats->mapped_modules;
    }
    stats->failed_module = SN_INVALID_ID;
    *reason = NULL;
    success = true;
cleanup:
    sn_design_end_rebuild(design);
    sn_ntk_plan_destroy(&plan);
    sn_ntk_gates_destroy(&gates);
    if (network) Abc_NtkDelete(network);
    if (order)
        for (size_t i = 0; i < count; ++i)
            if (order[i].saved && order[i].id == order[i].source)
            {
                sn_blast_boundary_destroy(&order[i].saved->boundary);
                Mini_AigStop(order[i].saved->aig);
                free(order[i].saved);
            }
    free(order);
    sn_port_facts_free(&facts);
    sn_vec_destroy(&pending);
    free(reachable);
    return success;
}

static inline bool sn_design_map_cell_hierarchy_options(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason, sn_map_cell_profile_t* profile,
    bool propagate, bool reuse, FILE* progress)
{
    return sn_design_map_cell_hierarchy_bound(design, root, mio, map, context, stats, reason, profile,
                                               propagate, reuse, progress, NULL, NULL, false, false);
}

static inline bool sn_design_map_cell_hierarchy_profile(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason, sn_map_cell_profile_t* profile)
{
    return sn_design_map_cell_hierarchy_options(design,root,mio,map,context,stats,reason,profile,false,false,NULL);
}

static inline bool sn_design_map_cell_hierarchy(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason)
{
    return sn_design_map_cell_hierarchy_profile(design, root, mio, map, context, stats, reason, NULL);
}

ABC_NAMESPACE_HEADER_END
#endif
