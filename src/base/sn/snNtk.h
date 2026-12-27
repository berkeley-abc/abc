/**CFile****************************************************************

  FileName    [snNtk.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Checked physical-cell reconstruction from an ABC network.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snNtk.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snNtk_h
#define ABC__base__sn__snNtk_h

#include "base/abc/abc.h"
#include "snMio.h"
#include "snMiniGate.h"

ABC_NAMESPACE_HEADER_START

// One record per ABC node; twins share a physical owner, not a logic output.
// The checked mapping stores numeric node IDs, independent of cell names.
typedef struct sn_ntk_node_t
{
    const sn_mio_binding_t* binding;
    uint32_t owner, inputs;
    sn_obj_id_t object;
    bool present, paired;
} sn_ntk_node_t;

typedef struct sn_ntk_context_t
{
    sn_ntk_node_t* nodes;
    uint32_t count;
    uint64_t next_name; // monotonic across all nodes in one reconstruction
} sn_ntk_context_t;

typedef struct sn_ntk_plan_t
{
    sn_ntk_context_t state;
    sn_gate_layout_t layout;
    uint32_t* pins;
} sn_ntk_plan_t;

static inline void sn_ntk_plan_destroy(sn_ntk_plan_t* plan)
{
    free(plan->state.nodes);
    free(plan->layout.fanin_indices);
    free(plan->layout.fanin_counts);
    free(plan->layout.gate_ids);
    free(plan->pins);
    memset(plan, 0, sizeof(*plan));
}

static inline sn_obj_id_t sn_ntk_construct(void* context, sn_module_t* module, uint32_t id,
                                          const sn_obj_id_t* inputs)
{
    sn_ntk_context_t* state = (sn_ntk_context_t*)context;
    const sn_mio_binding_t* binding = state->nodes[id].binding;
    sn_ntk_node_t* owner = &state->nodes[state->nodes[id].owner];
    if (!binding) // explicit ABC barrier buffer, not a physical library buffer
        return inputs[0];
    if (owner->object == SN_INVALID_ID)
    {
        if (binding->kind == SN_MIO_CONST0 || binding->kind == SN_MIO_CONST1)
        {
            uint32_t value = binding->kind == SN_MIO_CONST1;
            owner->object = sn_module_add_const(module, 1, false, &value, NULL);
        }
        else
        {
            sn_obj_id_t pins[SN_MIO_TRUTH_MAX_INPUTS];
            char name[64];
            for (uint32_t i = 0; i < binding->input_count; ++i)
                pins[i] = inputs[binding->inputs[i]];
            // The name pool is design-wide. Restarting at the local object
            // count for every gate repeatedly scans names from earlier mapped
            // modules, making hierarchical reconstruction quadratic.
            do { snprintf(name, sizeof(name), "__sn_mapped_%llu", (unsigned long long)state->next_name++); }
            while (sn_name_find(&module->design->names, name) != SN_INVALID_ID);
            owner->object = sn_module_add_library_gate(module, binding->cell, pins, name, NULL);
        }
    }
    if (binding->kind != SN_MIO_CELL || sn_gate_output_count(module, owner->object) == 1)
        return owner->object;
    return sn_owner_output(module, owner->object, binding->output);
}

// A hierarchy pass uses one library pair. Checked entries are in library
// traversal order. Gate pointers remain stable when a mapper renumbers cells.
// Standalone reconstruction owns its bindings and checks only gates it uses.
typedef struct sn_ntk_gates_t
{
    st__table* index;
    sn_mio_binding_t* owned;
    int count;
} sn_ntk_gates_t;

static inline bool sn_ntk_gates_init(sn_ntk_gates_t* gates, Mio_Library_t* mio, sn_mio_binding_t* checked)
{
    Mio_Gate_t* gate;
    int i = 0;
    gates->count = Mio_LibraryReadGateNum(mio);
    gates->index = st__init_table(st__ptrcmp, st__ptrhash);
    if (!checked)
        gates->owned = (sn_mio_binding_t*)calloc((size_t)gates->count, sizeof(*gates->owned));
    if (!gates->index || (!checked && !gates->owned))
        return false;
    Mio_LibraryForEachGate(mio, gate)
    {
        if (i >= gates->count || (checked && checked[i].kind == SN_MIO_UNBOUND))
            return false;
        sn_mio_binding_t* entry = checked ? &checked[i] : &gates->owned[i];
        if (st__insert(gates->index, (char*)gate, (char*)entry) != 0)
            return false;
        ++i;
    }
    return true;
}

static inline void sn_ntk_gates_destroy(sn_ntk_gates_t* gates)
{
    if (gates->index) st__free_table(gates->index);
    if (gates->owned)
        for (int i = 0; i < gates->count; ++i)
            sn_mio_binding_destroy(&gates->owned[i]);
    free(gates->owned);
}

/**Function*************************************************************

  Synopsis    [Validates a mapped network once and records the gate connections.]

  Description [The plan borrows Mio bindings until all definitions in its
  class have been rebuilt. It owns the node IDs, topology and pin order.
  Check every node, twin and output before changing the design.]

***********************************************************************/
static inline bool sn_ntk_plan_prepare(sn_ntk_plan_t* plan, sn_design_t* design, Abc_Ntk_t* network,
    Mio_Library_t* mio, const sn_blast_boundary_t* boundary, const char** reason,
    st__table* gates, sn_profile_t* profile)
{
    sn_ntk_context_t* state = &plan->state;
    sn_gate_layout_t* layout = &plan->layout;
    int* indices = NULL;
    Vec_Ptr_t* nodes = NULL;
    size_t pin_count = 0;
    uint32_t* cursor = NULL;
    bool result = false;
    Abc_Obj_t *node, *fanin;
    int i, k;
    *reason = "expected a combinational mapped network bound to the current SN/Mio library";
    if (!design->library || !network || !mio || !Abc_NtkIsLogic(network) || !Abc_NtkHasMapping(network) ||
        network->pManFunc != mio || Abc_NtkLatchNum(network) || Abc_NtkBoxNum(network) ||
        (size_t)Abc_NtkCiNum(network) != boundary->cis.size ||
        (size_t)Abc_NtkCoNum(network) != boundary->cos.size || !sn_library_compile(design->library))
        return result;
    if (!Abc_NtkIsAcyclic(network))
    {
        *reason = "mapped network has a combinational cycle";
        return result;
    }
    *reason = "out of memory preparing mapped-network reconstruction";
    state->count = (uint32_t)Abc_NtkObjNumMax(network);
    state->nodes = (sn_ntk_node_t*)calloc(state->count, sizeof(*state->nodes));
    indices = (int*)malloc((size_t)state->count * sizeof(*indices));
    if (!state->nodes || !indices)
        goto cleanup;
    for (uint32_t id = 0; id < state->count; ++id)
    {
        indices[id] = -1;
        state->nodes[id].owner = id;
        state->nodes[id].object = SN_INVALID_ID;
    }
    nodes = Abc_NtkDfs(network, 0);
    Abc_NtkForEachCi(network, node, i)
        indices[Abc_ObjId(node)] = i;
    Vec_PtrForEachEntry(Abc_Obj_t*, nodes, node, i)
    {
        if (profile && !(i & 4095)) sn_profile_progress(profile, "validate", "nodes", i, Vec_PtrSize(nodes));
        uint32_t id = (uint32_t)Abc_ObjId(node);
        sn_mio_binding_t* binding = NULL;
        state->nodes[id].present = true;
        state->nodes[id].inputs = (uint32_t)Abc_ObjFaninNum(node);
        *reason = "mapped nodes must not carry complemented edges";
        if (Abc_ObjFaninC0(node) || Abc_ObjFaninC1(node))
            goto cleanup;
        *reason = "mapped network is not topological";
        Abc_ObjForEachFanin(node, fanin, k)
            if (indices[Abc_ObjId(fanin)] < 0)
                goto cleanup;
        if (state->nodes[id].inputs > SIZE_MAX / sizeof(uint32_t) - pin_count) goto cleanup;
        pin_count += state->nodes[id].inputs;
        indices[id] = Abc_NtkCiNum(network) + i;
        if (Abc_ObjIsBarBuf(node))
            continue;
        *reason = "node gate does not belong to the selected mapping library";
        if (!st__lookup(gates, (char*)node->pData, (char**)&binding))
            goto cleanup;
        if (binding->kind == SN_MIO_UNBOUND &&
            !sn_mio_bind_gate(design->library, (Mio_Gate_t*)node->pData, binding))
        {
            *reason = binding->reason;
            goto cleanup;
        }
        *reason = "mapped node has the wrong number of physical inputs";
        if (binding->input_count != state->nodes[id].inputs)
            goto cleanup;
        state->nodes[id].binding = binding;
    }
    // Pair in physical object order, never DFS order: FetchTwinNode looks only
    // forward, so the second output of one pair can appear to twin with the
    // first output of the next pair. Consume both, including unused outputs.
    // Reciprocal gate links and physical pin connections must also agree.
    Abc_NtkForEachNode(network, node, i)
    {
        uint32_t id = (uint32_t)Abc_ObjId(node);
        if (Abc_ObjIsBarBuf(node) || state->nodes[id].paired)
            continue;
        Abc_Obj_t* twin = Abc_NtkFetchTwinNode(node);
        if (!twin)
            continue;
        uint32_t other = (uint32_t)Abc_ObjId(twin);
        if (state->nodes[other].paired ||
            Mio_GateReadTwin((Mio_Gate_t*)twin->pData) != (Mio_Gate_t*)node->pData)
            continue;
        state->nodes[id].paired = state->nodes[other].paired = true;
        if (!state->nodes[id].present || !state->nodes[other].present)
            continue;
        const sn_mio_binding_t* left = state->nodes[id].binding;
        const sn_mio_binding_t* right = state->nodes[other].binding;
        *reason = "twin nodes disagree on their physical cell or pin connections";
        if (!left || !right || left->kind != SN_MIO_CELL || right->kind != SN_MIO_CELL ||
            left->cell != right->cell || left->output == right->output || left->input_count != right->input_count)
            goto cleanup;
        for (uint32_t p = 0; p < left->input_count; ++p)
            if (Abc_ObjFanin(node, (int)left->inputs[p]) != Abc_ObjFanin(twin, (int)right->inputs[p]))
                goto cleanup;
        state->nodes[other].owner = id;
    }
    *reason = "out of memory indexing mapped connections";
    layout->ci_count = (uint32_t)Abc_NtkCiNum(network);
    layout->co_count = (uint32_t)Abc_NtkCoNum(network);
    layout->node_count = (uint32_t)Vec_PtrSize(nodes);
    if (layout->co_count > SIZE_MAX / sizeof(uint32_t) - pin_count) goto cleanup;
    plan->pins = (uint32_t*)calloc(pin_count + layout->co_count, sizeof(uint32_t));
    if ((pin_count || layout->co_count) && !plan->pins) goto cleanup;
    layout->fanin_counts = (uint32_t*)calloc(layout->node_count, sizeof(uint32_t));
    layout->fanin_indices = (const uint32_t**)calloc(layout->node_count, sizeof(uint32_t*));
    layout->gate_ids = (uint32_t*)calloc(layout->node_count, sizeof(uint32_t));
    if (layout->node_count && (!layout->fanin_counts || !layout->fanin_indices || !layout->gate_ids))
        goto cleanup;
    cursor = plan->pins;
    Vec_PtrForEachEntry(Abc_Obj_t*, nodes, node, i)
    {
        layout->gate_ids[i] = (uint32_t)Abc_ObjId(node);
        layout->fanin_counts[i] = (uint32_t)Abc_ObjFaninNum(node);
        layout->fanin_indices[i] = cursor;
        Abc_ObjForEachFanin(node, fanin, k)
            *cursor++ = (uint32_t)indices[Abc_ObjId(fanin)];
    }
    layout->output_indices = cursor;
    Abc_NtkForEachCo(network, node, i)
    {
        *reason = "mapped output has an absent or complemented driver";
        if (Abc_ObjFaninNum(node) != 1 || Abc_ObjFaninC0(node) || indices[Abc_ObjFaninId0(node)] < 0)
            goto cleanup;
        *cursor++ = (uint32_t)indices[Abc_ObjFaninId0(node)];
    }
    sn_profile_phase(profile, "resolve");
    *reason = NULL;
    result = true;
cleanup:
    free(indices);
    if (nodes) Vec_PtrFree(nodes);
    return result;
}

/**Function*************************************************************

  Synopsis    [Replays a verified mapping with fresh object IDs and local names.]

***********************************************************************/
static inline sn_module_id_t sn_ntk_plan_build(sn_ntk_plan_t* plan, sn_design_t* design, sn_module_id_t source,
    const sn_blast_boundary_t* boundary, const char* name, bool reuse_scalars, const char** reason,
    sn_profile_t* profile)
{
    sn_ntk_context_t* state = &plan->state;
    state->next_name = design->names.names.size;
    for (uint32_t i = 0; i < plan->layout.node_count; ++i)
        state->nodes[plan->layout.gate_ids[i]].object = SN_INVALID_ID;
    sn_module_id_t result = sn_gate_build(design, source, boundary, name, &plan->layout, NULL,
                                           sn_ntk_construct, state, reuse_scalars, profile);
    *reason = result == SN_INVALID_ID ? "checked mapped-network reconstruction failed" : NULL;
    return result;
}

static inline sn_module_id_t sn_design_add_mapped_network_impl(sn_design_t* design, sn_module_id_t source,
    Abc_Ntk_t* network, Mio_Library_t* mio, const sn_blast_boundary_t* boundary, const char* name,
    bool reuse_scalars, const char** reason, sn_profile_t* profile)
{
    sn_ntk_gates_t gates = {NULL, NULL, 0};
    sn_module_id_t result = SN_INVALID_ID;
    *reason = "cannot index the selected mapping library";
    sn_ntk_plan_t plan;
    memset(&plan, 0, sizeof(plan));
    if (mio && sn_ntk_gates_init(&gates, mio, NULL) &&
        sn_ntk_plan_prepare(&plan, design, network, mio, boundary, reason, gates.index, profile))
        result = sn_ntk_plan_build(&plan, design, source, boundary, name, reuse_scalars, reason, profile);
    sn_ntk_plan_destroy(&plan);
    sn_ntk_gates_destroy(&gates);
    return result;
}

/**Function*************************************************************

  Synopsis    [Reconstructs a mapped main network with its original boundary slices.]

***********************************************************************/
static inline sn_module_id_t sn_design_add_mapped_network(sn_design_t* design, sn_module_id_t source,
    Abc_Ntk_t* network, Mio_Library_t* mio, const sn_blast_boundary_t* boundary, const char* name,
    const char** reason)
{
    return sn_design_add_mapped_network_impl(design, source, network, mio, boundary, name, false, reason, NULL);
}

ABC_NAMESPACE_HEADER_END
#endif
