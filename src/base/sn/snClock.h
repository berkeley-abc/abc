/**CFile****************************************************************

  FileName    [snClock.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Checked clock projection and typed state-action proof signatures.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snClock.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snClock_h
#define ABC__base__sn__snClock_h

#include "snStitch.h"
#include "snSeq.h"

ABC_NAMESPACE_HEADER_START

typedef struct sn_clock_options_t
{
    bool transition; // free corresponding state, not a zero-start sequential AIG
    bool assume_zero; // explicit analysis assumption for unspecified initial bits
    const int* pi_values; // top PI bits in interface order: -1 free, 0/1 constrained
    size_t pi_count;
    bool allow_macros; // explicitly conditional relation, with named opaque cuts
    bool named_states; // physical instance/register identity instead of candidate index-order pairing
    // Separate combinational proof signature: retain arbitrary clocks and emit
    // each state's guarded update AND trigger function. Not a time-step model,
    // sequential AIG, or delta-cycle/glitch proof. Requires transition + names.
    bool state_actions;
    bool cec; // compare async actions as functions, allow stateless designs
    const char* cec_side; // diagnostic only
    bool physical_names; // ignore logical aliases on physical cells
    bool* opaque_used; // record actual opaque cuts separately from proved children
    const uint64_t* cell_cuts; // @cec only, prechecked unsupported Liberty cells by ID
    bool module_cuts; // caller proves paired child definitions separately
    int (*prove_exclusion)(void*, Gia_Man_t*, int, int); // 1 proved, 0 overlap, -1 unknown
    bool (*resolve_loop)(void*, Gia_Man_t*, int*, const sn_blast_boundary_t*, int*, int*);
    void* exclusion_context;
    // Optional structure of the named top ports and instance pins, inputs
    // then outputs: name index, instance or -1, port index, bit.
    Vec_Int_t* port_refs[2];
    // Complementary views for one shared primary reset: 1 = reset actions;
    // 2 = outputs/actions with every asynchronous state proved asserted.
    unsigned reset_mode;
    bool verbose; // per-bit identity/phase manifest; summaries always printed
    // Opt-in SEC extraction; ordinary @blast behavior is unchanged. The caller
    // owns init_bits (raw 0/1/X, one per state bit) and optional clock metadata.
    bool sec_raw;
    bool sec_free_init; // SEC startup-reset model keeps unspecified state nondeterministic
    Vec_Str_t* init_bits;
    Vec_Ptr_t* sec_state_keys; // optional owned source identity/layout strings, one per raw state bit
    Vec_Ptr_t* sec_display_names; // optional owned physical names; reporting only, never used for pairing
    int* clock_input;
    int* clock_edge;
} sn_clock_options_t;

typedef struct sn_clock_state_t
{
    uint32_t occurrence, object, bit;
    int next, clock, phase, async_control, async_value, collision;
    bool cell, explicit_init, latch, async_state;
} sn_clock_state_t;

static inline int sn_clock_co(Gia_Man_t* gia, uint32_t index)
{
    assert(index < (uint32_t)Gia_ManCoNum(gia));
    return Gia_ObjFaninLit0p(gia, Gia_ManCo(gia, (int)index));
}

static inline int sn_clock_control(Gia_Man_t* gia, const sn_blast_register_t* reg,
                                   uint32_t slot, int absent)
{
    return reg->control_co_begin[slot] == SN_INVALID_ID ? absent : sn_clock_co(gia, reg->control_co_begin[slot]);
}

/**Function*************************************************************

  Synopsis    [Returns the first pair of conflicting positions, if any.]

***********************************************************************/
static inline bool sn_clock_names_unique(Vec_Ptr_t* names, int* pair)
{
    sn_name_mgr_t seen;
    bool unique = true;
    sn_name_mgr_init(&seen);
    for (int i = 0; i < Vec_PtrSize(names); ++i)
    {
        const char* name = (const char*)Vec_PtrEntry(names, i);
        // Before the first repetition, interned IDs equal name positions.
        int first = (int)sn_name_intern(&seen, name);
        if (first == i) continue;
        pair[0] = first;
        pair[1] = i;
        unique = false;
        break;
    }
    sn_name_mgr_destroy(&seen);
    return unique;
}

// With module cuts every boundary object belongs to the selected module.
// One slot then replaces a table over all definitions.
static inline size_t sn_clock_slot(const sn_module_t* module, bool single)
{
    return single ? 0 : module->id;
}

static inline void sn_clock_port_ref(Vec_Int_t* refs, int index, sn_obj_id_t inst,
                                     const sn_blast_boundary_bit_t* bit)
{
    if (!refs) return;
    Vec_IntPushTwo(refs, index, inst == SN_INVALID_ID ? -1 : (int)inst);
    Vec_IntPushTwo(refs, (int)bit->port, (int)bit->signal.bit);
}

// Local conversion avoids modifying either ABC workspace during preflight.
static inline Gia_Man_t* sn_clock_from_mini(Mini_Aig_t* mini)
{
    int* copy = ABC_ALLOC(int, Mini_AigNodeNum(mini));
    if (!copy) return NULL;
    Gia_Man_t* gia = Gia_ManStart(Mini_AigNodeNum(mini));
    Gia_ManHashAlloc(gia);
    copy[0] = 0;
    for (int i = 1; i < Mini_AigNodeNum(mini); ++i)
    {
        if (Mini_AigNodeIsPi(mini, i))
            copy[i] = Gia_ManAppendCi(gia);
        else
        {
            int left = Mini_AigNodeFanin0(mini, i);
            left = Abc_LitNotCond(copy[Abc_Lit2Var(left)], Abc_LitIsCompl(left));
            if (Mini_AigNodeIsPo(mini, i))
                copy[i] = Gia_ManAppendCo(gia, left);
            else
            {
                int right = Mini_AigNodeFanin1(mini, i);
                copy[i] = Gia_ManHashAnd(gia, left,
                    Abc_LitNotCond(copy[Abc_Lit2Var(right)], Abc_LitIsCompl(right)));
            }
        }
    }
    ABC_FREE(copy);
    return gia; // hash table remains active while next-state graphs are added
}

/**Function*************************************************************

  Synopsis    [Identifies shared-output boundaries in a proof signature.]

***********************************************************************/
static inline bool sn_clock_box(const sn_blast_boundary_t* boundary, uint32_t owner)
{
    const sn_blast_primitive_t* p = &sn_vec_at(sn_blast_primitive_t, &boundary->primitives, owner);
    return p->module != SN_INVALID_ID || p->explicit_cut;
}

/**Function*************************************************************

  Synopsis    [Recovers a conflicting CEC name's physical owner on failure.]

  Description [Walk the same port order as the signature writer. This avoids
               allocating per-terminal provenance on successful checks.]

***********************************************************************/
static inline void sn_clock_conflict(FILE* out, const sn_design_t* d, const sn_blast_boundary_t* b,
    const sn_vec_t* states, Vec_Int_t* aliases, int direction, int first_state, int index)
{
    uint32_t occurrence = 0, object = SN_INVALID_ID, bit = 0, port = SN_INVALID_ID;
    const char* kind = NULL;
    if (index >= first_state && states->size)
    {
        const sn_clock_state_t* s = &sn_vec_at(sn_clock_state_t, states, (index - first_state) % states->size);
        occurrence = s->occurrence;
        object = s->object;
        bit = s->bit;
        kind = s->cell ? "cell" : s->latch ? "latch" : "register";
    }
    else
    {
        const sn_vec_t* bits = direction ? &b->cos : &b->cis;
        int next = 0;
        for (int boxes = 0; boxes < 2 && !kind; ++boxes)
            for (size_t i = 0; i < bits->size; ++i)
            {
                const sn_blast_boundary_bit_t* terminal = &sn_vec_at(sn_blast_boundary_bit_t, bits, i);
                if (boxes)
                {
                    if (terminal->kind != (direction ? SN_BLAST_BOUNDARY_PRIMITIVE_INPUT : SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT) ||
                        !sn_clock_box(b, terminal->owner) || next++ != index) continue;
                    const sn_blast_primitive_t* prim = &sn_vec_at(sn_blast_primitive_t, &b->primitives, terminal->owner);
                    kind = prim->module == SN_INVALID_ID ? "cell pin" : "instance pin";
                    occurrence = prim->occurrence;
                    object = prim->inst;
                }
                else
                {
                    if (terminal->kind != (direction ? SN_BLAST_BOUNDARY_TOP_PO : SN_BLAST_BOUNDARY_TOP_PI) ||
                        (!direction && Vec_IntEntry(aliases, (int)i) >= 0) || next++ != index) continue;
                    kind = direction ? "output port" : "input port";
                    occurrence = terminal->signal.occurrence;
                    object = terminal->signal.object;
                }
                bit = terminal->signal.bit;
                port = terminal->port;
                break;
            }
    }
    if (!kind) return;
    const sn_blast_occurrence_t* occ = &sn_vec_at(sn_blast_occurrence_t, &b->occurrences, occurrence);
    const sn_module_t* m = sn_design_get_module_const(d, occ->module);
    sn_blast_name_t path = {NULL, 0, 0};
    bool canonical = true;
    sn_blast_occurrence_path(d, b, occurrence, &path, &canonical);
    sn_blast_name_object(m, object, "obj", &path, &canonical);
    fprintf(out, "@cec:   [%d] %s %s (module %s m%u, occurrence %u, object %u, bit %u",
        index, kind, path.text, sn_name_get(&d->names, m->name), m->id, occurrence, object, bit);
    if (port != SN_INVALID_ID) fprintf(out, ", port %u", port);
    fprintf(out, ").\n");
    free(path.text);
}

/**Function*************************************************************

  Synopsis    [Builds a clock projection or a state-action signature.]

  Description [The edge-sampled projection rejects latches and unsupported
               clocks. The combinational signature retains clock inputs and
               appends FF and latch triggers for proof only. Neither mode
               assumes reset or modifies SN. State inputs follow primary and
               opaque inputs. Updates follow primary and opaque outputs.]

***********************************************************************/
static inline Gia_Man_t* sn_design_clock_abstract(const sn_design_t* design, sn_module_id_t top,
                                                 sn_clock_options_t options, FILE* report,
                                                 const char** reason)
{
    sn_blast_boundary_t boundary;
    sn_blast_options_t blast = sn_blast_default_options();
    sn_blast_hier_stats_t stats;
    Mini_Aig_t* mini = NULL;
    Gia_Man_t *source = NULL, *joined = NULL, *result = NULL;
    Vec_Int_t *aliases = Vec_IntAlloc(100), *roots = Vec_IntAlloc(100), *asyncs = Vec_IntAlloc(20);
    Vec_Int_t *unused_cis = Vec_IntAlloc(20);
    sn_vec_t states;
    int cycle_ci = -1, outputs = 0, primary_inputs = 0, retained_inputs = 0, common_clock = -1;
    int macro_inputs = 0, macro_outputs = 0, final_outputs = 0, named_outputs = 0;
    size_t async_bits = 0;
    int* final_aliases = NULL;
    int* final_roots = NULL;
    signed char** phase_maps = NULL;
    sn_name_id_t** state_name_maps = NULL;
    size_t map_slots = 0;
    *reason = NULL;
    if (options.clock_input) *options.clock_input = -1;
    if (options.clock_edge) *options.clock_edge = -1;
    sn_vec_init(&states);
    sn_blast_boundary_init(&boundary);
    if (options.sec_state_keys && options.named_states)
    { *reason = "SEC source keys and action-signature names require separate extractions"; goto cleanup; }
    if (options.sec_raw && (options.transition || options.state_actions))
    { *reason = "raw SEC extraction cannot use transition or state-action mode"; goto cleanup; }
    if (options.sec_free_init && !options.sec_raw)
    { *reason = "free SEC initial state requires raw SEC extraction"; goto cleanup; }
    if (options.state_actions && (!options.transition || !options.named_states || options.assume_zero))
    { *reason = "state-action proof requires named free state, not a sequential or zero-start model"; goto cleanup; }
    if (options.reset_mode > 2 || (options.reset_mode &&
        (!options.state_actions || options.allow_macros || options.sec_raw || options.sec_free_init)))
    { *reason = "reset proof views require closed named state actions without SEC or macro cuts"; goto cleanup; }
    if (options.reset_mode == 2)
    {
        sn_clock_options_t check = options;
        Gia_Man_t* reset;
        size_t constrained = 0;
        for (size_t i = 0; options.pi_values && i < options.pi_count; ++i)
            constrained += options.pi_values[i] >= 0;
        if (constrained != 1)
        { *reason = "asserted reset proof requires exactly one scalar input constraint"; goto cleanup; }
        // Two cofactors cover one reset input, not mixed independent resets.
        // Check the unconstrained control cones before applying the cofactor.
        check.reset_mode = 1; check.pi_values = NULL; check.pi_count = 0;
        check.init_bits = NULL; check.sec_state_keys = check.sec_display_names = NULL;
        check.port_refs[0] = check.port_refs[1] = NULL;
        check.clock_input = check.clock_edge = NULL;
        reset = sn_design_clock_abstract(design, top, check, NULL, reason);
        if (!reset) goto cleanup;
        Gia_ManStop(reset);
    }
    blast.mode = SN_BLAST_COMB;
    blast.opaque_sequential_gates = true;
    blast.opaque_multistate_gates = options.cell_cuts != NULL;
    blast.probe_all_register_controls = true;
    blast.flatten_latch_modules = options.state_actions;
    blast.abstract_instances = options.module_cuts;
    mini = sn_design_blast_hier_boundary_options(design, top, blast, &stats, &boundary);
    if (!mini) { *reason = "combinational preflight extraction failed"; goto cleanup; }
    // Only cells approved by the two-sided inventory may bypass state
    // extraction. Keep all their outputs free and observe every input.
    if (options.cell_cuts)
        for (size_t i = 0; i < boundary.primitives.size; ++i)
        {
            sn_blast_primitive_t* prim = &sn_vec_at(sn_blast_primitive_t, &boundary.primitives, i);
            if (prim->module != SN_INVALID_ID) continue;
            const sn_blast_occurrence_t* occ = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, prim->occurrence);
            const sn_module_t* m = sn_design_get_module_const(design, occ->module);
            if (sn_obj_type(m, prim->inst) != SN_GATE) continue;
            uint32_t cell = sn_obj_gate_id(m, prim->inst);
            if (!options.cell_cuts[cell]) continue;
            if (prim->ci_count != design->library->cells[cell].output_count ||
                prim->co_count != design->library->cells[cell].input_count || !prim->ci_count)
            { *reason = "incomplete Liberty cut interface"; goto cleanup; }
            prim->explicit_cut = true;
            if (options.opaque_used) *options.opaque_used = true;
        }
    source = sn_clock_from_mini(mini);
    if (!source) { *reason = "allocation failure converting extraction"; goto cleanup; }
    if (report && (!options.cec || options.verbose))
    {
        size_t native_bits = 0, native_latch_bits = 0, ff_cells = 0, latch_cells = 0, macros = 0, loop_bits = 0;
        for (size_t i = 0; i < boundary.registers.size; ++i)
        {
            const sn_blast_register_t* reg = &sn_vec_at(sn_blast_register_t, &boundary.registers, i);
            const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, reg->occurrence);
            const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
            if (sn_obj_reg_flags(module, reg->reg_out) & SN_REG_LATCH) native_latch_bits += reg->width;
            else native_bits += reg->width;
        }
        for (size_t i = 0; i < boundary.primitives.size; ++i)
        {
            const sn_blast_primitive_t* primitive = &sn_vec_at(sn_blast_primitive_t, &boundary.primitives, i);
            const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, primitive->occurrence);
            const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
            if (sn_clock_box(&boundary, (uint32_t)i)) ++macros;
            else if (sn_library_latch_boundary(design->library, sn_obj_gate_id(module, primitive->inst))) ++latch_cells;
            else ++ff_cells;
        }
        for (size_t i = 0; i < boundary.loops.size; ++i) loop_bits += sn_vec_at(sn_blast_loop_t, &boundary.loops, i).width;
        fprintf(report, "Clock preflight: native FF bits=%zu; FF cells=%zu; native latch bits=%zu; latch cells=%zu; macros=%zu; memories=%llu; LOOP bits=%zu.\n",
                native_bits, ff_cells, native_latch_bits, latch_cells, macros,
                (unsigned long long)stats.memory_count, loop_bits);
    }
    if (options.module_cuts && boundary.occurrences.size != 1)
    { *reason = "module cuts must leave a single occurrence"; goto cleanup; }
    map_slots = options.module_cuts ? 1 : design->modules.size;
    phase_maps = (signed char**)calloc(map_slots, sizeof(*phase_maps));
    state_name_maps = (sn_name_id_t**)calloc(map_slots, sizeof(*state_name_maps));
    if (!phase_maps || !state_name_maps) { *reason = "allocation failure indexing state correspondence"; goto cleanup; }
    if (stats.memory_count || (stats.multiplier_count && !options.allow_macros && !options.module_cuts))
    { *reason = "memory or arithmetic macro cuts prevent a closed clock model"; goto cleanup; }
    Vec_IntFill(aliases, Gia_ManCiNum(source), -1);
    for (size_t i = 0; i < boundary.cis.size; ++i)
    {
        const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, i);
        if (bit->kind == SN_BLAST_BOUNDARY_TOP_PI)
        {
            int value = options.pi_values && (size_t)primary_inputs < options.pi_count ?
                options.pi_values[primary_inputs] : -1;
            if (value < -1 || value > 1) { *reason = "invalid input constraint"; goto cleanup; }
            if (options.reset_mode == 1 && value >= 0)
            { *reason = "reset-action correspondence must retain every primary input unconstrained"; goto cleanup; }
            Vec_IntWriteEntry(aliases, (int)i, value);
            retained_inputs += value < 0;
            ++primary_inputs;
        }
        else if (bit->kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT)
        {
            const sn_blast_loop_t* loop = &sn_vec_at(sn_blast_loop_t, &boundary.loops, bit->owner);
            Vec_IntWriteEntry(aliases, (int)i, sn_clock_co(source, loop->co_begin + bit->port));
        }
        else if (bit->kind != SN_BLAST_BOUNDARY_REG_OUTPUT && bit->kind != SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT)
        { *reason = "unsupported non-state input cut"; goto cleanup; }
        if (bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT &&
            sn_clock_box(&boundary, bit->owner))
            ++macro_inputs;
    }
    if (options.pi_values && options.pi_count != (size_t)primary_inputs)
    { *reason = "input constraint count does not match top interface"; goto cleanup; }
    for (size_t i = 0; i < boundary.cos.size; ++i)
        if (sn_vec_at(sn_blast_boundary_bit_t, &boundary.cos, i).kind == SN_BLAST_BOUNDARY_TOP_PO)
            Vec_IntPush(roots, sn_clock_co(source, (uint32_t)i));
    for (size_t i = 0; i < boundary.cos.size; ++i)
    {
        const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cos, i);
        if (bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_INPUT &&
            sn_clock_box(&boundary, bit->owner))
        {
            Vec_IntPush(roots, sn_clock_co(source, (uint32_t)i));
            ++macro_outputs;
        }
    }
    outputs = Vec_IntSize(roots);
    for (size_t i = 0; i < boundary.registers.size; ++i)
    {
        const sn_blast_register_t* reg = &sn_vec_at(sn_blast_register_t, &boundary.registers, i);
        const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, reg->occurrence);
        const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
        uint32_t flags = sn_obj_reg_flags(module, reg->reg_out);
        // SEC may ignore asynchronous controls only when the check below
        // proves every such control inactive after hierarchy substitution.
        // A live asynchronous event is never silently sampled as a clocked one.
        int clock = sn_clock_control(source, reg, SN_REG_CLOCK, -1);
        int enable = sn_clock_control(source, reg, SN_REG_ENABLE, 1);
        int set = sn_clock_control(source, reg, SN_REG_SET, (flags & SN_REG_SET_NEGEDGE) != 0) ^
            ((flags & SN_REG_SET_NEGEDGE) != 0);
        int reset = sn_clock_control(source, reg, SN_REG_RESET, (flags & SN_REG_RESET_NEGEDGE) != 0) ^
            ((flags & SN_REG_RESET_NEGEDGE) != 0);
        bool latch = (flags & SN_REG_LATCH) != 0;
        if (options.reset_mode && (latch ||
            ((flags & SN_REG_SET_ASYNC) && (flags & SN_REG_RESET_ASYNC))))
        { *reason = "reset proof views support flip-flops with at most one asynchronous control"; goto cleanup; }
        if (latch && !options.state_actions)
        { *reason = "transparent latch prevents a closed edge-triggered model"; goto cleanup; }
        if (latch)
        {
            if (flags & ~SN_REG_LATCH)
            { *reason = "state-action proof supports only plain native latches"; goto cleanup; }
            clock = enable; // level-sensitive trigger, not an edge clock
        }
        if (clock < 0) { *reason = "register has no clock probe"; goto cleanup; }
        clock ^= (flags & SN_REG_CLOCK_NEGEDGE) != 0;
        if (flags & SN_REG_SET_ASYNC) Vec_IntPush(asyncs, set);
        if (flags & SN_REG_RESET_ASYNC) Vec_IntPush(asyncs, reset);
        for (uint32_t bit = 0; bit < reg->width; ++bit)
        {
            sn_obj_id_t init = sn_obj_reg_init_data(module, reg->reg_out);
            sn_obj_id_t mask = sn_obj_reg_init_mask(module, reg->reg_out);
            bool explicit_init = init != SN_INVALID_ID && (mask == SN_INVALID_ID || sn_const_bit(module, mask, bit));
            int phase = !options.cec && explicit_init && sn_const_bit(module, init, bit);
            int state = Gia_ManAppendCi(source) ^ (options.sec_raw ? 0 : phase);
            int next = sn_clock_co(source, reg->co_begin + bit);
            sn_clock_state_t* record;
            if (!explicit_init && !options.transition && !options.assume_zero && !(options.sec_raw && options.sec_free_init))
            { *reason = "unspecified initial state: use a free-state transition relation or explicitly assume zero"; goto cleanup; }
            Vec_IntPush(aliases, -1);
            Vec_IntWriteEntry(aliases, (int)(reg->ci_begin + bit), state);
            next = Gia_ManHashMux(source, enable, next, state);
            if (!(flags & SN_REG_SET_ASYNC)) next = Gia_ManHashMux(source, set, 1, next);
            if (!(flags & SN_REG_RESET_ASYNC))
            {
                int value = reg->control_co_begin[SN_REG_RESET_VALUE] == SN_INVALID_ID ? 0 :
                    sn_clock_co(source, reg->control_co_begin[SN_REG_RESET_VALUE] + bit);
                next = Gia_ManHashMux(source, reset, value, next);
            }
            record = sn_vec_push(sn_clock_state_t, &states);
            record->occurrence = reg->occurrence; record->object = reg->reg_out; record->bit = bit;
            record->next = next ^ (options.sec_raw ? 0 : phase);
            record->clock = clock; record->phase = phase;
            record->cell = false; record->explicit_init = explicit_init;
            record->latch = latch;
            if (options.cec)
            {
                // A logical async load has a value only while asserted. Do
                // not constrain D during that interval or lose reset polarity.
                int a = flags & SN_REG_SET_ASYNC ? set : 0;
                int b = flags & SN_REG_RESET_ASYNC ? reset : 0;
                int value = reg->control_co_begin[SN_REG_RESET_VALUE] == SN_INVALID_ID ? 0 :
                    sn_clock_co(source, reg->control_co_begin[SN_REG_RESET_VALUE] + bit);
                record->collision = Gia_ManHashAnd(source, a, b);
                record->async_control = Gia_ManHashOr(source, a, b);
                record->async_value = Gia_ManHashOr(source, a, Gia_ManHashAnd(source, b, value));
                record->next = Gia_ManHashMux(source, record->async_control, record->async_value, record->next);
            }
            if (options.reset_mode && (flags & (SN_REG_SET_ASYNC | SN_REG_RESET_ASYNC)))
            {
                record->async_state = true;
                record->async_control = flags & SN_REG_SET_ASYNC ? set : reset;
                record->async_value = (flags & SN_REG_SET_ASYNC ? 1 :
                    reg->control_co_begin[SN_REG_RESET_VALUE] == SN_INVALID_ID ? 0 :
                    sn_clock_co(source, reg->control_co_begin[SN_REG_RESET_VALUE] + bit)) ^ phase;
                ++async_bits;
            }
        }
    }
    for (size_t i = 0; i < boundary.primitives.size; ++i)
    {
        const sn_blast_primitive_t* primitive = &sn_vec_at(sn_blast_primitive_t, &boundary.primitives, i);
        const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, primitive->occurrence);
        const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
        sn_seq_info_t info;
        int* values;
        uint32_t cell, inputs;
        bool oom = false;
        if (primitive->module != SN_INVALID_ID)
        {
            // Ordinary combinational extraction also boxes latch-bearing RTL
            // modules. -u authorizes declared opaque macros, not implicitly
            // dropping known behavioral state just because it sits in a child.
            const sn_module_t* child = sn_design_get_module_const(design, primitive->module);
            if (options.module_cuts && !sn_module_is_blackbox(child)) continue;
            if (!sn_module_is_blackbox(child))
            { *reason = "behavioral module cut (including native latches) is not a declared opaque macro"; goto cleanup; }
            if (options.allow_macros)
            {
                if (options.opaque_used) *options.opaque_used = true;
                continue;
            }
        }
        if (primitive->module == SN_INVALID_ID && primitive->explicit_cut) continue;
        if (primitive->module != SN_INVALID_ID || sn_obj_type(module, primitive->inst) != SN_GATE)
        { *reason = "opaque macro prevents a closed clock model"; goto cleanup; }
        cell = sn_obj_gate_id(module, primitive->inst);
        if (!sn_library_seq_info(design->library, cell, &info))
        { sn_seq_info_destroy(&info); *reason = "allocation failure deriving cell descriptor"; goto cleanup; }
        // Ordinary clock views require both controls inactive. CEC instead
        // checks the two control functions and rejects potential collisions.
        if (!sn_seq_proof_eligible(&info, options.state_actions))
        { *reason = info.abstract_reason; sn_seq_info_destroy(&info); goto cleanup; }
        if (options.reset_mode && (info.latch ||
            (info.state->clear != SN_LIB_NONE && info.state->preset != SN_LIB_NONE)))
        { *reason = "reset proof views support cells with at most one asynchronous control and no latch";
          sn_seq_info_destroy(&info); goto cleanup; }
        // As with native registers, the composed clear/preset roots are
        // retained and must be proved inactive before a SEC model is returned.
        if (info.latch && !options.state_actions)
        { *reason = "transparent cell latch prevents a closed edge-triggered model"; sn_seq_info_destroy(&info); goto cleanup; }
        if (info.latch && (info.state->clear != SN_LIB_NONE || info.state->preset != SN_LIB_NONE))
        { *reason = "state-action proof supports only plain cell latches"; sn_seq_info_destroy(&info); goto cleanup; }
        if (!options.transition && !options.assume_zero && !(options.sec_raw && options.sec_free_init))
        { *reason = "Liberty state has no power-up value: explicitly assume zero or request free-state transition";
          sn_seq_info_destroy(&info); goto cleanup; }
        inputs = design->library->cells[cell].input_count;
        values = ABC_ALLOC(int, info.graph.inputs + info.graph.count + 1);
        if (!values) { *reason = "allocation failure lowering cell graph"; sn_seq_info_destroy(&info); goto cleanup; }
        values[0] = 0;
        for (uint32_t input = 0; input < inputs; ++input)
            values[input + 1] = sn_clock_co(source, primitive->co_begin + input);
        // Default canonical state is the first physical output. Legalization
        // can instead record its logical-source-Q phase. This selects an
        // encoding, not a behavioral assumption; transition CEC checks the
        // resulting correspondence. Index sparse attributes once per module.
        int phase = sn_seq_projection(&info.graph, info.graph.roots[SN_SEQ_OUTPUT], &oom) & 1;
        size_t slot = sn_clock_slot(module, options.module_cuts);
        if (!phase_maps[slot])
        {
            phase_maps[slot] = sn_module_state_phase_map(module);
            if (!phase_maps[slot])
            { ABC_FREE(values); sn_seq_info_destroy(&info); *reason = "allocation failure indexing state phases"; goto cleanup; }
        }
        if (phase_maps[slot][primitive->inst] == -2)
        { ABC_FREE(values); sn_seq_info_destroy(&info); *reason = "ambiguous or malformed sn_state_phase correspondence"; goto cleanup; }
        if (phase_maps[slot][primitive->inst] >= 0)
            phase = phase_maps[slot][primitive->inst];
        int state = Gia_ManAppendCi(source);
        Vec_IntPush(aliases, -1);
        values[inputs + 1] = state ^ (options.sec_raw ? 0 : phase);
        for (uint32_t node = 0; node < info.graph.count; ++node)
        {
            sn_expr_node_t pair = info.graph.nodes[node];
            values[info.graph.inputs + node + 1] = Gia_ManHashAnd(source,
                values[pair.left >> 1] ^ (pair.left & 1), values[pair.right >> 1] ^ (pair.right & 1));
        }
        for (uint32_t output = 0; output < primitive->output_count; ++output)
        {
            sn_expr_lit_t root = info.graph.roots[SN_SEQ_OUTPUT + output];
            Vec_IntWriteEntry(aliases, (int)(primitive->ci_begin + output), values[root >> 1] ^ (root & 1));
        }
        for (int control = SN_SEQ_CLEAR; control <= SN_SEQ_PRESET; ++control)
        {
            sn_expr_lit_t root = info.graph.roots[control];
            Vec_IntPush(asyncs, values[root >> 1] ^ (root & 1));
        }
        sn_expr_lit_t data = info.graph.roots[SN_SEQ_DATA], clk = info.graph.roots[SN_SEQ_CLOCK];
        sn_clock_state_t* record = sn_vec_push(sn_clock_state_t, &states);
        record->occurrence = primitive->occurrence; record->object = primitive->inst; record->bit = 0;
        record->next = values[data >> 1] ^ (data & 1) ^ (options.sec_raw ? 0 : phase);
        record->clock = values[clk >> 1] ^ (clk & 1); record->phase = phase;
        record->cell = true; record->explicit_init = false;
        record->latch = info.latch;
        if (options.cec)
        {
            // Both Liberty controls were translated in clear, preset order.
            // A logical one is a physical zero for a complemented encoding.
            int clear = Vec_IntEntry(asyncs, Vec_IntSize(asyncs)-2);
            int preset = Vec_IntEntry(asyncs, Vec_IntSize(asyncs)-1);
            record->collision = Gia_ManHashAnd(source, clear, preset);
            record->async_control = Gia_ManHashOr(source, clear, preset);
            record->async_value = phase ? clear : preset;
            record->next = Gia_ManHashMux(source, record->async_control, record->async_value, record->next);
        }
        if (options.reset_mode && (info.state->clear != SN_LIB_NONE || info.state->preset != SN_LIB_NONE))
        {
            sn_expr_lit_t control = info.graph.roots[info.state->clear != SN_LIB_NONE ? SN_SEQ_CLEAR : SN_SEQ_PRESET];
            record->async_state = true;
            record->async_control = values[control >> 1] ^ (control & 1);
            record->async_value = (info.state->preset != SN_LIB_NONE) ^ phase;
            ++async_bits;
        }
        if (info.latch)
            record->next = Gia_ManHashMux(source, record->clock, record->next, state);
        ABC_FREE(values);
        sn_seq_info_destroy(&info);
        if (oom) { *reason = "allocation failure recognizing state phase"; goto cleanup; }
    }
    if (options.cec && !outputs && !states.size)
    { *reason = "no observable outputs or state actions"; goto cleanup; }
    if (options.cec && states.size > (size_t)(INT_MAX - outputs) / 5)
    { *reason = "too many CEC state actions"; goto cleanup; }
    if (!states.size && !options.sec_raw && !options.cec) { *reason = "no state to abstract"; goto cleanup; }
    for (size_t i = 0; i < states.size; ++i)
        Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).next);
    for (size_t i = 0; i < states.size; ++i)
        Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).clock);
    if (options.cec)
    {
        for (size_t i = 0; i < states.size; ++i)
            Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).async_control);
        for (size_t i = 0; i < states.size; ++i)
            Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).async_value);
        for (size_t i = 0; i < states.size; ++i)
            Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).collision);
    }
    else Vec_IntAppend(roots, asyncs);
    if (options.reset_mode)
    {
        if (states.size > (size_t)(INT_MAX - Vec_IntSize(roots)) / 2)
        { *reason = "reset proof output count exceeds the AIG limit"; goto cleanup; }
        for (size_t i = 0; i < states.size; ++i)
            Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).async_control);
        for (size_t i = 0; i < states.size; ++i)
            Vec_IntPush(roots, sn_vec_at(sn_clock_state_t, &states, i).async_value);
    }
    Gia_ManHashStop(source);
    joined = sn_gia_substitute_cis_tracked(source, Vec_IntArray(aliases), Vec_IntArray(roots), Vec_IntSize(roots), reason, &cycle_ci, unused_cis);
    while (!joined && options.cec && options.resolve_loop && cycle_ci >= 0 && (size_t)cycle_ci < boundary.cis.size &&
           sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, cycle_ci).kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT)
    {
        int cut = cycle_ci, width = 1;
        if (!options.resolve_loop(options.exclusion_context, source, Vec_IntArray(aliases), &boundary, &cut, &width)) break;
        // A zero width reports a cut made without a proof, for matching only.
        if (report && width)
        {
            bool canonical = true;
            char* name = sn_blast_boundary_bit_name(design, &boundary,
                &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, cut), &canonical);
            fprintf(report, "@cec: proved feedback independence for %d bit%s starting at %s.\n",
                    width, width == 1 ? "" : "s", name ? name : "unnamed LOOP bit");
            free(name);
        }
        joined = sn_gia_substitute_cis_tracked(source, Vec_IntArray(aliases), Vec_IntArray(roots), Vec_IntSize(roots), reason, &cycle_ci, unused_cis);
    }
    if (joined && report)
    {
        int unused_loops = 0, ci, index;
        Vec_IntForEachEntry(unused_cis, ci, index)
            if ((size_t)ci < boundary.cis.size &&
                sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, ci).kind == SN_BLAST_BOUNDARY_LOOP_OUTPUT)
                ++unused_loops;
        if (options.cec)
        {
            size_t latches = 0;
            for (size_t i = 0; i < states.size; ++i)
                latches += sn_vec_at(sn_clock_state_t, &states, i).latch;
            fprintf(report, "@cec: %d PI, %d PO, %zu FF, %zu latch, %d cut inputs checked, %d shared cut outputs, %d unobserved LOOP bits omitted.\n",
                    primary_inputs, outputs - macro_outputs, states.size - latches, latches, macro_outputs, macro_inputs, unused_loops);
        }
        else
            fprintf(report, "Cone-of-influence reduction: %d unobserved LOOP bits omitted; their cycles are not checked. CLOSED refers only to the retained behavior.\n", unused_loops);
    }
    if (!joined)
    {
        // cycle_ci belongs to the original extraction here. Later substitution
        // uses a reduced interface, so its indices must not index this boundary.
        if (report && cycle_ci >= 0 && (size_t)cycle_ci < boundary.cis.size)
        {
            bool canonical = true;
            char* name = sn_blast_boundary_bit_name(design, &boundary,
                &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, cycle_ci), &canonical);
            if (name) fprintf(report, "Clock cycle boundary: %s%s\n", name,
                              canonical ? "" : " (generated identity)");
            free(name);
        }
        goto cleanup;
    }
    for (size_t i = 0; !options.state_actions && i < states.size; ++i)
    {
        int clock = sn_clock_co(joined, (uint32_t)(outputs + states.size + i));
        Gia_Obj_t* node = Gia_ManObj(joined, Abc_Lit2Var(clock));
        if (!Gia_ObjIsCi(node) || Gia_ObjCioId(node) >= retained_inputs)
        { *reason = "generated, gated or constrained clock is not a free top-level input projection"; goto cleanup; }
        if (common_clock >= 0 && common_clock != clock)
        { *reason = "multiple clock roots or mixed effective edges"; goto cleanup; }
        common_clock = clock;
    }
    if (options.sec_raw && common_clock >= 0)
    {
        // Check data/output support BEFORE fixing the clock level. Reject any
        // retained dependence, even if a particular input assignment masks it.
        Gia_Obj_t* obj;
        int i, clock_id = Abc_Lit2Var(common_clock), clock_ci = Gia_ObjCioId(Gia_ManObj(joined, clock_id));
        unsigned char* depends = ABC_CALLOC(unsigned char, Gia_ManObjNum(joined));
        depends[clock_id] = 1;
        Gia_ManForEachAnd(joined, obj, i)
            depends[i] = depends[Gia_ObjFaninId0p(joined, obj)] || depends[Gia_ObjFaninId1p(joined, obj)];
        for (i = 0; i < outputs + (int)states.size; i++)
            if (depends[Abc_Lit2Var(sn_clock_co(joined, (uint32_t)i))]) break;
        ABC_FREE(depends);
        if (i < outputs + (int)states.size)
        { *reason = "SEC clock is used as data or in an output"; goto cleanup; }
        if (options.clock_input) *options.clock_input = clock_ci;
        if (options.clock_edge) *options.clock_edge = common_clock & 1;
    }
    // A tied inactive pin may only become constant after LOOPs are joined.
    // Check residual collisions separately on each design, without -R.
    if (options.cec)
        for (size_t i = 0; i < states.size; ++i)
            if (sn_clock_co(joined, (uint32_t)(outputs + 4 * states.size + i)) != 0)
            {
                int proved = options.prove_exclusion ? options.prove_exclusion(options.exclusion_context,
                             joined, outputs + 4 * (int)states.size, (int)states.size) : -1;
                if (proved != 1)
                {
                    *reason = proved ? "cannot exclude simultaneous asynchronous clear and preset" :
                                       "simultaneous asynchronous clear and preset are possible";
                    goto cleanup;
                }
                break;
            }
    for (int i = 0; !options.cec && !options.reset_mode && i < Vec_IntSize(asyncs); ++i)
        if (sn_clock_co(joined, (uint32_t)(outputs + 2 * states.size + i)) != 0)
        { *reason = "asynchronous controls are not proved inactive under the supplied input constraints"; goto cleanup; }
    final_aliases = ABC_ALLOC(int, Gia_ManCiNum(joined));
    if (states.size > (size_t)(INT_MAX - outputs) / (options.state_actions ? 2 : 1))
    { *reason = "state proof output count exceeds the AIG limit"; goto cleanup; }
    named_outputs = options.reset_mode == 1 ? 0 : outputs;
    final_outputs = named_outputs + (int)states.size * (options.cec ? 4 : options.state_actions ? 2 : 1);
    final_roots = ABC_ALLOC(int, final_outputs);
    if (!final_aliases || !final_roots) { *reason = "allocation failure finalizing clock model"; goto cleanup; }
    for (int i = 0; i < Gia_ManCiNum(joined); ++i) final_aliases[i] = -1;
    if (!options.state_actions && common_clock >= 0)
        final_aliases[Gia_ObjCioId(Gia_ManObj(joined, Abc_Lit2Var(common_clock)))] = 1 ^ (common_clock & 1);
    for (int i = 0; i < final_outputs; ++i) final_roots[i] = sn_clock_co(joined, (uint32_t)i);
    if (options.reset_mode)
    {
        size_t offset = outputs + 2 * states.size + Vec_IntSize(asyncs);
        int common_reset = -1;
        if (Gia_ManCiNum(joined) != retained_inputs + (int)states.size)
        { *reason = "reset proof state correspondence disagrees with the joined interface"; goto cleanup; }
        if (options.reset_mode == 2 && !async_bits)
        { *reason = "asserted reset proof requires asynchronous state"; goto cleanup; }
        for (size_t i = 0; i < states.size; ++i)
        {
            const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
            int control = sn_clock_co(joined, (uint32_t)(offset + i));
            int value = sn_clock_co(joined, (uint32_t)(offset + states.size + i));
            if (value > 1)
            { *reason = "reset proof requires a constant forced value for each state bit"; goto cleanup; }
            if (options.reset_mode == 1)
            {
                if (state->async_state)
                {
                    Gia_Obj_t* node = Gia_ManObj(joined, Abc_Lit2Var(control));
                    if (!Gia_ObjIsCi(node) || Gia_ObjCioId(node) >= retained_inputs ||
                        (common_reset >= 0 && common_reset != control))
                    { *reason = "reset proof requires one shared primary-input reset projection"; goto cleanup; }
                    common_reset = control;
                }
                final_roots[i] = control;
                final_roots[states.size + i] = value;
            }
            else if (state->async_state)
            {
                if (control != 1)
                { *reason = "asserted reset proof requires every asynchronous control proved active"; goto cleanup; }
                final_aliases[retained_inputs + i] = value;
                final_roots[outputs + i] = value;
            }
        }
    }
    result = sn_gia_substitute_cis(joined, final_aliases, final_roots, final_outputs, reason, &cycle_ci);
    if (!result) goto cleanup;
    Gia_ManSetRegNum(result, options.transition ? 0 : (int)states.size);
    result->vNamesIn = Vec_PtrAlloc(Gia_ManCiNum(result));
    result->vNamesOut = Vec_PtrAlloc(Gia_ManCoNum(result));
    {
        int retained = 0, input_index = 0;
        int clock_index = options.state_actions || common_clock < 0 ? -1 :
            Gia_ObjCioId(Gia_ManObj(joined, Abc_Lit2Var(common_clock)));
        for (size_t i = 0; i < boundary.cis.size; ++i)
        {
            const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cis, i);
            if (bit->kind != SN_BLAST_BOUNDARY_TOP_PI) continue;
            bool canonical = true;
            char* name = sn_blast_boundary_bit_name(design, &boundary, bit, &canonical);
            if (options.cec && !canonical)
            { free(name); *reason = "missing primary input identity"; goto cleanup; }
            int value = Vec_IntEntry(aliases, (int)i);
            bool clock = value < 0 && retained == clock_index;
            if (report && (options.verbose || value >= 0))
                fprintf(report, "input[%d]: %s role=%s value=%d\n", input_index, name,
                        value >= 0 ? "constant-contract" : clock ? "clock" : "data",
                        value >= 0 ? value : clock ? 1 ^ (common_clock & 1) : -1);
            if (value < 0 && !clock)
            {
                char* label = ABC_ALLOC(char, strlen(name) + 4);
                sprintf(label, "pi:%s", name);
                sn_clock_port_ref(options.port_refs[0], Vec_PtrSize(result->vNamesIn), SN_INVALID_ID, bit);
                Vec_PtrPush(result->vNamesIn, label);
            }
            retained += value < 0;
            ++input_index;
            free(name);
        }
        for (size_t i = 0; options.reset_mode != 1 && i < boundary.cos.size; ++i)
        {
            const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, &boundary.cos, i);
            if (bit->kind != SN_BLAST_BOUNDARY_TOP_PO) continue;
            bool canonical = true;
            char* name = sn_blast_boundary_bit_name(design, &boundary, bit, &canonical);
            if (options.cec && !canonical)
            { free(name); *reason = "missing primary output identity"; goto cleanup; }
            char* label = ABC_ALLOC(char, strlen(name) + 4);
            sprintf(label, "po:%s", name);
            sn_clock_port_ref(options.port_refs[1], Vec_PtrSize(result->vNamesOut), SN_INVALID_ID, bit);
            Vec_PtrPush(result->vNamesOut, label);
            free(name);
        }
        for (int direction = 0; direction < 2; ++direction)
        {
            const sn_vec_t* bits = direction ? &boundary.cos : &boundary.cis;
            for (size_t i = 0; i < bits->size; ++i)
            {
                const sn_blast_boundary_bit_t* bit = &sn_vec_at(sn_blast_boundary_bit_t, bits, i);
                if (bit->kind != (direction ? SN_BLAST_BOUNDARY_PRIMITIVE_INPUT : SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT) ||
                    !sn_clock_box(&boundary, bit->owner)) continue;
                bool canonical = true;
                char* name = sn_blast_boundary_bit_name(design, &boundary, bit, &canonical);
                const sn_blast_primitive_t* prim = &sn_vec_at(sn_blast_primitive_t, &boundary.primitives, bit->owner);
                if (prim->module == SN_INVALID_ID)
                {
                    const sn_blast_occurrence_t* occ = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, prim->occurrence);
                    const sn_module_t* m = sn_design_get_module_const(design, occ->module);
                    uint32_t cell = sn_obj_gate_id(m, prim->inst);
                    const char* type = sn_library_cell_name(design->library, cell);
                    const char* pin = sn_library_pin_name(design->library, cell, direction ? SN_LIB_INPUT : SN_LIB_OUTPUT, bit->port);
                    if (!canonical || !type || !*type || !pin || !*pin)
                    { free(name); *reason = "missing Liberty cut identity"; goto cleanup; }
                    char* label = ABC_ALLOC(char, strlen(type) + strlen(name) + 64);
                    if (!label) { free(name); *reason = "allocation failure naming Liberty cuts"; goto cleanup; }
                    sprintf(label, "cell-%s:%zu:%s:%u:%s", direction ? "input" : "output", strlen(type), type, bit->port, name);
                    Vec_PtrPush(direction ? result->vNamesOut : result->vNamesIn, label);
                    if (report && options.verbose) fprintf(report, "cell-cut: %s\n", label);
                    free(name);
                    continue;
                }
                const sn_module_t* child = sn_design_get_module_const(design, prim->module);
                const char* type = options.cec && sn_module_is_blackbox(child) ?
                    sn_name_get(&design->names, child->name) : NULL;
                if (options.cec && !canonical)
                { free(name); *reason = "missing instance or pin identity"; goto cleanup; }
                char* label = ABC_ALLOC(char, strlen(name) + 16 + (type ? strlen(type) + 24 : 0));
                if ( !label ) abort();
                if (type) sprintf(label, "%s:%zu:%s:%s", direction ? "cut-out" : "cut-in", strlen(type), type, name);
                else if (options.module_cuts) sprintf(label, "%s:%s", direction ? "child-input" : "child-output", name);
                else sprintf(label, "%s:%s", direction ? "cut-out" : "cut-in", name);
                sn_clock_port_ref(options.port_refs[direction],
                    Vec_PtrSize(direction ? result->vNamesOut : result->vNamesIn), prim->inst, bit);
                Vec_PtrPush(direction ? result->vNamesOut : result->vNamesIn, label);
                if (report && (!options.cec || options.verbose)) fprintf(report, "macro-cut: %s\n", label);
                free(name);
            }
        }
        for (size_t i = 0; i < states.size; ++i)
        {
            if (options.sec_display_names)
            {
                const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
                const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, state->occurrence);
                const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
                sn_blast_name_t name = {NULL, 0, 0};
                bool canonical = true;
                sn_blast_occurrence_path(design, &boundary, state->occurrence, &name, &canonical);
                sn_blast_name_object(module, state->object, state->cell ? "cell" : "reg", &name, &canonical);
                sn_blast_name_append_bit(&name, state->bit);
                Vec_PtrPush(options.sec_display_names, name.text);
            }
            if (options.sec_state_keys)
            {
                const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
                const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, state->occurrence);
                const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
                size_t slot = sn_clock_slot(module, options.module_cuts);
                if (!state_name_maps[slot])
                    state_name_maps[slot] = sn_module_attribute_name_map(module, SN_ATTRIBUTE_MAP_SEC_IDENTITY, true);
                if (!state_name_maps[slot])
                { *reason = "allocation failure indexing SEC identities"; goto cleanup; }
                sn_name_id_t id = state_name_maps[slot][state->object];
                sn_blast_name_t name = {NULL, 0, 0};
                bool canonical = true;
                sn_vec_t chain;
                sn_vec_init(&chain);
                for (uint32_t pos = state->occurrence; pos;)
                {
                    *sn_vec_push(uint32_t, &chain) = pos;
                    pos = sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, pos).parent_occurrence;
                }
                for (size_t j = chain.size; j-- > 0;)
                {
                    const sn_blast_occurrence_t* child = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, sn_vec_at(uint32_t, &chain, j));
                    const sn_module_t* parent = sn_design_get_module_const(design,
                        sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, child->parent_occurrence).module);
                    size_t above = sn_clock_slot(parent, options.module_cuts);
                    if (!state_name_maps[above])
                        state_name_maps[above] = sn_module_attribute_name_map(parent, SN_ATTRIBUTE_MAP_SEC_IDENTITY, true);
                    if (!state_name_maps[above])
                    { canonical = false; *reason = "allocation failure indexing SEC instance identities"; break; }
                    sn_name_id_t path = state_name_maps[above][child->parent_inst];
                    if (path >= SN_INVALID_ID - 1) { canonical = false; break; }
                    sn_blast_name_append(&name, sn_name_get(&design->names, path));
                    sn_blast_name_append(&name, ".");
                }
                sn_vec_destroy(&chain);
                if (*reason) { free(name.text); goto cleanup; }
                if (!state->cell && canonical && id < SN_INVALID_ID - 1)
                {
                    sn_blast_name_append(&name, sn_name_get(&design->names, id));
                    sn_blast_name_append_bit(&name, state->bit);
                    Vec_PtrPush(options.sec_state_keys, name.text);
                }
                else { free(name.text); Vec_PtrPush(options.sec_state_keys, NULL); }
            }
            if (options.named_states)
            {
                const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
                const sn_blast_occurrence_t* occurrence = &sn_vec_at(sn_blast_occurrence_t, &boundary.occurrences, state->occurrence);
                const sn_module_t* module = sn_design_get_module_const(design, occurrence->module);
                sn_blast_name_t name = {NULL, 0, 0};
                bool canonical = true;
                sn_blast_occurrence_path(design, &boundary, state->occurrence, &name, &canonical);
                sn_name_id_t logical_name = SN_INVALID_ID;
                size_t slot = sn_clock_slot(module, options.module_cuts);
                if (!state_name_maps[slot])
                    state_name_maps[slot] = sn_module_state_name_map(module);
                if (!state_name_maps[slot])
                {
                    free(name.text);
                    *reason = "allocation failure indexing logical state names";
                    goto cleanup;
                }
                if (state->cell)
                {
                    if (!options.physical_names)
                        logical_name = state_name_maps[slot][state->object];
                    if (logical_name == SN_INVALID_ID - 1)
                    { free(name.text); *reason = "ambiguous or malformed sn_state_name correspondence"; goto cleanup; }
                }
                if (logical_name != SN_INVALID_ID)
                    sn_blast_name_append(&name, sn_name_get(&design->names, logical_name));
                else if (!state->cell && sn_obj_name_id(module, state->object) != SN_INVALID_ID)
                {
                    char* bit_name = sn_register_bit_name(module, state->object, state_name_maps[slot], state->bit);
                    if (!bit_name)
                    {
                        free(name.text);
                        *reason = "cannot construct the source bit name (check sn_register_range)";
                        goto cleanup;
                    }
                    sn_blast_name_append(&name, bit_name);
                    free(bit_name);
                }
                else
                {
                    sn_blast_name_object(module, state->object, state->cell ? "cell" : "reg", &name, &canonical);
                    if (!options.cec || !state->cell) sn_blast_name_append_bit(&name, state->bit);
                }
                if (!canonical)
                { free(name.text); *reason = "named state correspondence requires unique source identities"; goto cleanup; }
                for (int direction = 0; direction < 2; ++direction)
                {
                    if (!direction && options.reset_mode == 2 && state->async_state) continue;
                    char* label = ABC_ALLOC(char, strlen(name.text) + 20);
                    if (options.state_actions)
                        sprintf(label, "%s-%s:%s", state->latch ? "latch" : "ff",
                                direction ? (options.reset_mode == 1 ? "reset-active" : "action") : "state", name.text);
                    else
                        sprintf(label, "%s:%s", direction ? "next" : "state", name.text);
                    Vec_PtrPush(direction ? result->vNamesOut : result->vNamesIn, label);
                }
                free(name.text);
                continue;
            }
            char label[64];
            snprintf(label, sizeof(label), "state:%zu", i);
            Vec_PtrPush(result->vNamesIn, Abc_UtilStrsav(label));
            snprintf(label, sizeof(label), "next:%zu", i);
            Vec_PtrPush(result->vNamesOut, Abc_UtilStrsav(label));
        }
        // Trigger outputs follow all action outputs, matching final_roots.
        if (options.state_actions)
            for (size_t i = 0; i < states.size; ++i)
            {
                const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
                const char* action = (const char*)Vec_PtrEntry(result->vNamesOut, named_outputs + (int)i);
                const char* identity = strchr(action, ':') + 1;
                char* label = ABC_ALLOC(char, strlen(identity) + 20);
                sprintf(label, "%s:%s", options.reset_mode == 1 ? "ff-reset-value" : state->latch ? "latch-gate" : "ff-clock", identity);
                Vec_PtrPush(result->vNamesOut, label);
            }
        if (options.cec)
            for (int value = 0; value < 2; ++value)
                for (size_t i = 0; i < states.size; ++i)
                {
                    const char* action = (const char*)Vec_PtrEntry(result->vNamesOut, named_outputs + (int)i);
                    const char* identity = strchr(action, ':') + 1;
                    char* label = ABC_ALLOC(char, strlen(identity) + 16);
                    sprintf(label, "async-%s:%s", value ? "value" : "active", identity);
                    Vec_PtrPush(result->vNamesOut, label);
                }
    }
    for (int direction = 0; direction < 2; ++direction)
    {
        int pair[2];
        Vec_Ptr_t* names = direction ? result->vNamesOut : result->vNamesIn;
        if (sn_clock_names_unique(names, pair)) continue;
        if (options.cec && report)
        {
            const sn_module_t* m = sn_design_get_module_const(design, top);
            int first = direction ? named_outputs : Vec_PtrSize(names) - (int)states.size;
            fprintf(report, "@cec: duplicate %s boundary on %s in %s (m%u): %s\n",
                direction ? "output" : "input", options.cec_side ? options.cec_side : "design",
                sn_name_get(&design->names, m->name), top, (const char*)Vec_PtrEntry(names, pair[0]));
            for (int k = 0; k < 2; ++k)
                sn_clock_conflict(report, design, &boundary, &states, aliases, direction, first, pair[k]);
        }
        *reason = "duplicate boundary names; preserve generated-scope identities before clock abstraction";
        goto cleanup;
    }
    if (options.init_bits)
        for (size_t i = 0; i < states.size; ++i)
        {
            const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
            Vec_StrPush(options.init_bits, state->explicit_init ? (char)('0' + state->phase) : 'x');
        }
    if (report && (!options.cec || options.verbose))
    {
        fprintf(report, "%s: %s %s; %zu state bits, %d data inputs, %d outputs; LOOPs joined.\n",
                options.state_actions ? "State action relation" : "Clock abstraction",
                macro_inputs || macro_outputs ? "CONDITIONAL" : "CLOSED",
                options.state_actions ? "combinational proof signature" :
                options.transition ? "free-state transition relation" : "sequential AIG", states.size,
                retained_inputs - (!options.state_actions && common_clock >= 0), outputs);
        if (macro_inputs || macro_outputs)
            fprintf(report, "Macro contract: %d free output bits / %d observed input bits; no macro transition semantics. NOT a closed sequential model.\n",
                    macro_inputs, macro_outputs);
        if (options.reset_mode)
        {
            fprintf(report, "Reset proof view: %s; %zu asynchronous bits. Requires complementary inactive/reset/asserted CECs with matching identities; not a timing, glitch or metastability proof.\n",
                    options.reset_mode == 1 ? "unconstrained reset-action correspondence" : "asserted state, outputs and guarded updates", async_bits);
            for (size_t i = 0; i < states.size; ++i)
            {
                const sn_clock_state_t* state = &sn_vec_at(sn_clock_state_t, &states, i);
                size_t offset = outputs + 2 * states.size + Vec_IntSize(asyncs);
                const char* identity = strchr((const char*)Vec_PtrEntry(result->vNamesOut, named_outputs + (int)i), ':') + 1;
                fprintf(report, "reset-state[%zu]: %s async=%d active-literal=%d forced-encoded=%d phase=%d\n",
                        i, identity, state->async_state, sn_clock_co(joined, (uint32_t)(offset + i)),
                        sn_clock_co(joined, (uint32_t)(offset + states.size + i)), state->phase);
            }
        }
        else if (options.cec)
            fprintf(report, "CEC checks free corresponding state, updates, triggers, asynchronous activity and forced values.\n");
        else if (options.state_actions)
            fprintf(report, "Contract: corresponding state, outputs, guarded updates and typed clock/gate functions; arbitrary clocks; constant input constraints; async controls inactive. NOT a time-step/settling model or glitch/timing proof.\n");
        else
            fprintf(report, "Contract: sample each %s edge; outputs use current state, D updates next state; clock at active level; constrained inputs constant; async controls inactive.\n",
                    (common_clock & 1) ? "falling" : "rising");
        fprintf(report, "Initial state: %s. This is an analysis contract, not a cell power-up guarantee.\n",
                options.transition ? "arbitrary corresponding state" : "explicit native initial bits; otherwise assumed encoded state zero (see phase manifest)");
        for (size_t i = 0; options.verbose && i < states.size; ++i)
        {
            sn_clock_state_t state = sn_vec_at(sn_clock_state_t, &states, i);
            fprintf(report, "state[%zu]: occurrence=%u object=%u bit=%u kind=%s phase=%d init=%s\n",
                    i, state.occurrence, state.object, state.bit,
                    state.latch ? (state.cell ? "cell-latch-IQ" : "native-latch-Q") : state.cell ? "cell-IQ" : "native-Q",
                    state.phase, state.explicit_init ? "explicit" : options.transition ? "free" : "assumed");
        }
    }
cleanup:
    if (*reason && report)
        fprintf(report, "%s refused: %s (native words=%zu, cell/macro cuts=%zu, LOOP words=%zu).\n",
                options.state_actions ? "State-action signature" : "Clock abstraction",
                *reason, boundary.registers.size, boundary.primitives.size, boundary.loops.size);
    ABC_FREE(final_aliases);
    ABC_FREE(final_roots);
    if (phase_maps)
    {
        for (size_t i = 0; i < map_slots; ++i) free(phase_maps[i]);
        free(phase_maps);
    }
    if (state_name_maps)
    {
        for (size_t i = 0; i < map_slots; ++i) free(state_name_maps[i]);
        free(state_name_maps);
    }
    if (source) Gia_ManStop(source);
    if (joined) Gia_ManStop(joined);
    if (mini) Mini_AigStop(mini);
    Vec_IntFree(aliases); Vec_IntFree(roots); Vec_IntFree(asyncs);
    Vec_IntFree(unused_cis);
    sn_vec_destroy(&states);
    sn_blast_boundary_destroy(&boundary);
    if (*reason && result) { Gia_ManStop(result); result = NULL; }
    return result;
}

ABC_NAMESPACE_HEADER_END
#endif
