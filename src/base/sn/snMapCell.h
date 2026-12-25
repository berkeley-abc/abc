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
#include "snWireConst.h"

ABC_NAMESPACE_HEADER_START

// The callback borrows the MiniAIG and returns an owned mapped ABC network.
// Its ports must retain sn_partition_{i,o}<index> names in their original
// order. This is a correspondence guard, not an equivalence proof.
typedef Abc_Ntk_t* (*sn_map_cell_partition_fn)(void*, sn_module_id_t, const char*, Mini_Aig_t*);

typedef struct sn_map_cell_stats_t
{
    uint32_t mapped_modules, primitive_modules, empty_modules;
    uint64_t input_ands, mapping_ands, constant_loop_bits, output_cells;
    sn_module_id_t failed_module;
} sn_map_cell_stats_t;

typedef struct sn_map_cell_profile_t
{
    abctime blast, fold, rebuild, slowest;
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

// Like sn_design_map_lut_hierarchy, retains each shared module definition and
// treats child instances as cuts. Unlike the LUT harness, generic memories
// refuse instead of silently leaving an unmapped partition. The caller must
// supply a private design copy and install it only after this function succeeds.
// Mapping is deliberately serial/in-process; no BLIF or worker protocol here.
static inline bool sn_design_map_cell_hierarchy_profile(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason, sn_map_cell_profile_t* profile)
{
    size_t count = design->modules.size;
    uint8_t* reachable = (uint8_t*)calloc(count, 1);
    sn_vec_t pending;
    bool success = false;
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
    for (sn_module_id_t id = 0; id < count; ++id)
    {
        if (!reachable[id]) continue;
        const sn_module_t* module = sn_design_get_module_const(design, id);
        if (sn_module_is_technology_primitive(module)) { ++stats->primitive_modules; continue; }
        abctime start = profile ? Abc_ClockHr() : 0;
        stats->failed_module = id;
        sn_name_id_t original_name = module->name;
        sn_blast_options_t options = sn_blast_default_options();
        options.mode = SN_BLAST_COMB;
        options.abstract_instances = true;
        options.opaque_sequential_gates = true;
        sn_blast_boundary_t boundary;
        sn_blast_boundary_init(&boundary);
        Mini_Aig_t* aig = sn_design_blast_hier_boundary_options(design, id, options, NULL, &boundary);
        abctime blasted = profile ? Abc_ClockHr() : 0;
        if (profile) profile->blast += blasted - start;
        bool memory = false;
        for (size_t i = 0; i < boundary.cis.size; ++i)
            memory |= sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, i).kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT;
        for (size_t i = 0; i < boundary.cos.size; ++i)
            memory |= sn_vec_at(sn_blast_boundary_bit_t, &boundary.cos, i).kind == SN_BLAST_BOUNDARY_MEMORY_INPUT;
        if (!aig || memory)
        {
            *reason = memory ? "generic memories must be mapped before hierarchical cell mapping" : "partition extraction failed";
            if (aig) Mini_AigStop(aig);
            sn_blast_boundary_destroy(&boundary);
            goto cleanup;
        }
        if (!boundary.cos.size)
        {
            ++stats->empty_modules;
            Mini_AigStop(aig);
            sn_blast_boundary_destroy(&boundary);
            continue;
        }
        stats->input_ands += (uint64_t)Mini_AigAndNum(aig);
        uint64_t folded = 0;
        if (!sn_map_cell_fold_loop_constants(design, &boundary, &aig, &folded, reason))
        {
            Mini_AigStop(aig);
            sn_blast_boundary_destroy(&boundary);
            goto cleanup;
        }
        stats->constant_loop_bits += folded;
        stats->mapping_ands += (uint64_t)Mini_AigAndNum(aig);
        if (profile) profile->fold += Abc_ClockHr() - blasted;
        Abc_Ntk_t* network = map(context, id, sn_name_get(&design->names, original_name), aig);
        abctime mapped = profile ? Abc_ClockHr() : 0;
        Mini_AigStop(aig);
        bool ports = network && (size_t)Abc_NtkCiNum(network) == boundary.cis.size &&
                     (size_t)Abc_NtkCoNum(network) == boundary.cos.size;
        if (ports)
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
            replacement = sn_design_add_mapped_network_impl(design, id, network, mio, &boundary, temporary_name,
                                                            true, reason);
        }
        else *reason = "mapping failed or changed partition port correspondence";
        if (network) Abc_NtkDelete(network);
        sn_blast_boundary_destroy(&boundary);
        if (replacement == SN_INVALID_ID) goto cleanup;
        stats->output_cells += sn_design_get_module_const(design, replacement)->type_objects[SN_GATE].size;
        sn_design_replace_appended_module(design, id, original_name, replacement);
        if (profile)
        {
            abctime end = Abc_ClockHr();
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
    sn_vec_destroy(&pending);
    free(reachable);
    return success;
}

static inline bool sn_design_map_cell_hierarchy(sn_design_t* design, sn_module_id_t root,
    Mio_Library_t* mio, sn_map_cell_partition_fn map, void* context,
    sn_map_cell_stats_t* stats, const char** reason)
{
    return sn_design_map_cell_hierarchy_profile(design, root, mio, map, context, stats, reason, NULL);
}

ABC_NAMESPACE_HEADER_END
#endif
