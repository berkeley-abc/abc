/**CFile****************************************************************

  FileName    [snMapFf.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Conservative native-register legalization into Liberty cells.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snMapFf.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snMapFf_h
#define ABC__base__sn__snMapFf_h

#include "snBoundary.h"
#include "snSeq.h"
#include "snProfile.h"

ABC_NAMESPACE_HEADER_START

typedef struct sn_ff_map_stats_t
{
    size_t modules, registers, bits, latches, clock_inversions, inactive_ties;
    size_t discarded_init_bits, exclusive_bits, async_load_bits, inverted_state_bits;
} sn_ff_map_stats_t;

typedef struct sn_ff_map_profile_t
{
    // The caller supplies a nanosecond timer. Standalone SN needs no ABC clock.
    int64_t (*now)(void);
    int64_t stamp, library, candidates, traversal, construct, reconnect, compact, replace, slowest;
    sn_module_id_t slowest_module;
    sn_profile_t* monitor;
} sn_ff_map_profile_t;

static inline int64_t sn_ff_map_elapsed(sn_ff_map_profile_t* profile)
{
    int64_t before = profile->stamp;
    profile->stamp = profile->now();
    return profile->stamp - before;
}

static inline sn_obj_id_t sn_ff_invert(sn_module_t* module, sn_obj_id_t input,
                                      sn_obj_id_t* cache, size_t cache_size)
{
    if (input < cache_size && cache[input] != SN_INVALID_ID)
        return cache[input];
    sn_obj_id_t result = sn_module_add_operator(module, SN_BIT_NOT, sn_obj_width(module, input),
                                               sn_obj_is_signed(module, input), 1, &input, NULL);
    if (input < cache_size)
        cache[input] = result;
    return result;
}
static inline sn_obj_id_t sn_ff_bit(sn_module_t* module, sn_obj_id_t word, uint32_t bit)
{
    return sn_obj_width(module, word) == 1 ? word : sn_module_add_slice(module, word, (int32_t)bit, (int32_t)bit, NULL);
}

// Native latch data is observable only while its active-high gate is open.
// Cofactor its RTL-operator cone by gate=1 before physical-cell emission. In
// particular, do not carry the frontend's masked default-zero data into a cell:
// it needlessly makes D switch on the closing gate edge. State/instance/gate
// objects are boundaries, never expanded or duplicated as elementary logic.
static inline sn_obj_id_t sn_ff_latch_data(sn_module_t* module, sn_obj_id_t data, sn_obj_id_t gate)
{
    size_t count = module->obj_types.size;
    sn_obj_id_t* copies = (sn_obj_id_t*)malloc(count * sizeof(*copies));
    sn_obj_id_t* stack = (sn_obj_id_t*)malloc(count * sizeof(*stack));
    uint32_t* resume = (uint32_t*)calloc(count, sizeof(*resume));
    if (!copies || !stack || !resume)
    {
        free(copies); free(stack); free(resume);
        return SN_INVALID_ID;
    }
    for (size_t object = 0; object < count; ++object)
        copies[object] = SN_INVALID_ID;
    uint32_t one = 1;
    copies[gate] = sn_module_add_const(module, 1, false, &one, NULL);
    // The frontend may express a Boolean enable as sel ? 1 : 0, while
    // the data mux uses sel directly. Follow this exact identity (and its
    // complement) so the cofactor reaches the actual shared predicate.
    uint32_t active_value = 1;
    sn_obj_id_t predicate = gate;
    while (sn_obj_width(module, predicate) == 1)
    {
        sn_obj_type_t type = sn_obj_type(module, predicate);
        sn_obj_id_t next = SN_INVALID_ID;
        if (type == SN_MUX)
        {
            sn_obj_id_t yes = sn_obj_fanin(module, predicate, SN_MUX_SELECTED);
            sn_obj_id_t no = sn_obj_fanin(module, predicate, SN_MUX_DEFAULT);
            bool positive = sn_obj_is_const_one_bit(module, yes) && sn_obj_is_const_zero(module, no);
            bool negative = sn_obj_is_const_zero(module, yes) && sn_obj_is_const_one_bit(module, no);
            if (positive || negative)
            {
                next = sn_obj_fanin(module, predicate, SN_MUX_SELECT);
                active_value ^= negative;
            }
        }
        else if (type == SN_CAST || type == SN_POS || type == SN_BIT_NOT || type == SN_LOG_NOT)
        {
            sn_obj_id_t input = sn_obj_fanin(module, predicate, 0);
            if (sn_obj_width(module, input) == 1)
            {
                next = input;
                active_value ^= type == SN_BIT_NOT || type == SN_LOG_NOT;
            }
        }
        if (next == SN_INVALID_ID)
            break;
        predicate = next;
        copies[predicate] = sn_module_add_const(module, 1, false, &active_value, NULL);
    }
    size_t depth = 0;
    stack[depth++] = data;
    while (depth)
    {
        sn_obj_id_t object = stack[depth - 1];
        if (copies[object] != SN_INVALID_ID)
        {
            --depth;
            continue;
        }
        if (!sn_obj_type_is_operator(sn_obj_type(module, object)))
        {
            copies[object] = object;
            --depth;
            continue;
        }
        bool changed = false, pending = false;
        uint32_t fanins = sn_obj_fanin_count(module, object);
        // resume where the previous visit stopped, so wide operators are scanned once, not once per pending input
        for (uint32_t pin = resume[object]; pin < fanins; ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(module, object, pin);
            if (copies[input] == SN_INVALID_ID)
            {
                resume[object] = pin;
                stack[depth++] = input;
                pending = true;
                break;
            }
        }
        if (pending)
            continue;
        for (uint32_t pin = 0; pin < fanins; ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(module, object, pin);
            changed |= copies[input] != input;
        }
        copies[object] = object;
        if (changed)
        {
            copies[object] = sn_module_dup_obj_skeleton(module, module, object);
            sn_module_dup_obj_metadata(module, copies[object], module, object);
            for (uint32_t pin = 0; pin < fanins; ++pin)
                sn_obj_connect(module, copies[object], pin, copies[sn_obj_fanin(module, object, pin)]);
        }
        --depth;
    }
    sn_obj_id_t result = copies[data];
    free(copies); free(stack); free(resume);
    return result;
}

/**Function*************************************************************

  Synopsis    [Maps registers and latches with configurable state polarity.]

  Description [Visit each shared definition once and keep its module ID.
               The caller owns the working copy and discards it on failure.
               Discarding initialization can change behavior. Inverted state
               requires explicit permission and a missing clear or preset.]

***********************************************************************/
static inline bool sn_design_map_ff_configured(sn_design_t* design, sn_module_id_t root, const uint8_t* target_cells,
                                               bool discard_init, bool assume_exclusive, bool allow_async_load,
                                               bool allow_inverted_state, sn_ff_map_stats_t* stats, FILE* diagnostics,
                                               sn_ff_map_profile_t* profile)
{
    sn_library_t* library = design->library;
    sn_seq_info_t* candidates = NULL;
    // Clear and preset force different values of the Liberty state variable.
    // Use the verified functions, independent of pin spelling and active level.
    enum { FF_CLEAR = 1, FF_PRESET = 2, FF_BOTH = FF_CLEAR | FF_PRESET };
    // Strict area comparisons retain the first candidate on a library-order tie.
    uint32_t best[2][4];
    double areas[2][4];
    int output_phases[2][4];
    uint8_t* reachable = NULL;
    sn_obj_id_t *replacement = NULL, *inverted = NULL, *bit_outputs = NULL;
    sn_name_id_t* state_names = NULL;
    uint8_t* remove = NULL;
    sn_vec_t pending, used_names;
    const char* reason = NULL;
    sn_module_id_t module_id = root;
    sn_obj_id_t reg = SN_INVALID_ID;
    uint32_t bit = 0;
    size_t module_count = design->modules.size;
    int64_t start = 0;
    if (profile) profile->stamp = profile->now();
    memset(stats, 0, sizeof(*stats));
    sn_vec_init(&pending);
    sn_vec_init(&used_names);
    if (!library || !target_cells || !sn_library_compile(library))
    {
        reason = "no checked mapping-target library";
        goto cleanup;
    }
    if (profile) profile->library = sn_ff_map_elapsed(profile);
    candidates = (sn_seq_info_t*)calloc(library->cell_count, sizeof(*candidates));
    reachable = (uint8_t*)calloc(module_count, 1);
    if (!candidates || !reachable)
    {
        reason = "allocation failure";
        goto cleanup;
    }
    for (uint32_t cell = 0; cell < library->cell_count; ++cell)
        if (target_cells[cell] && !sn_library_seq_info(library, cell, &candidates[cell]))
        {
            reason = "allocation failure in sequential descriptor";
            goto cleanup;
        }
    for (unsigned kind = 0; kind < 2; ++kind)
        for (unsigned need = 0; need <= FF_BOTH; ++need)
        {
            best[kind][need] = SN_LIB_NONE;
            areas[kind][need] = HUGE_VAL;
            output_phases[kind][need] = -1;
        }
    for (uint32_t cell = 0; cell < library->cell_count; ++cell)
    {
        const sn_seq_info_t* info = &candidates[cell];
        if (!target_cells[cell] || !info->state || info->map_reason) continue;
        unsigned controls = (info->clear ? FF_CLEAR : 0) | (info->preset ? FF_PRESET : 0);
        const sn_library_cell_t* entry = &library->cells[cell];
        double area = entry->model->cells[entry->local_id].area;
        for (unsigned need = 0; need <= FF_BOTH; ++need)
        {
            if ((controls & need) != need || area >= areas[info->latch][need]) continue;
            areas[info->latch][need] = area;
            best[info->latch][need] = cell;
        }
    }
    if (profile) profile->candidates = sn_ff_map_elapsed(profile);
    *sn_vec_push(sn_module_id_t, &pending) = root;
    while (pending.size)
    {
        sn_module_id_t id = sn_vec_at(sn_module_id_t, &pending, --pending.size);
        if (reachable[id])
            continue;
        reachable[id] = 1;
        const sn_module_t* module = sn_design_get_module_const(design, id);
        if (module->flags & SN_MODULE_PRIMITIVE)
            continue;
        for (size_t instance = 0; instance < module->type_objects[SN_INST].size; ++instance)
            *sn_vec_push(sn_module_id_t, &pending) = sn_inst_module_id(module,
                sn_vec_at(sn_obj_id_t, &module->type_objects[SN_INST], instance));
    }
    sn_design_begin_rebuild(design);
    if (profile) profile->traversal = sn_ff_map_elapsed(profile);
    for (module_id = 0; module_id < module_count; ++module_id)
    {
        if (profile) sn_profile_progress(profile->monitor, "map", "definitions", module_id, module_count);
        sn_module_t* module = sn_design_get_module(design, module_id);
        size_t object_count = module->obj_types.size;
        size_t register_count = module->type_objects[SN_REG_OUT].size;
        if (!reachable[module_id] || !register_count || (module->flags & SN_MODULE_PRIMITIVE))
            continue;
        if (profile) start = profile->stamp = profile->now();
        replacement = (sn_obj_id_t*)malloc(object_count * sizeof(*replacement));
        inverted = (sn_obj_id_t*)malloc(object_count * sizeof(*inverted));
        state_names = sn_module_state_name_map(module);
        if (!replacement || !inverted || !state_names)
        {
            reason = "allocation failure in register replacement";
            goto cleanup;
        }
        // Reserve surviving names, including escaped identifiers that
        // already look like register bits. A module stamp avoids clearing
        // a design-wide table for every definition.
        sn_vec_resize(sn_module_id_t, &used_names, design->names.names.size);
        for (sn_obj_id_t object = 0; object < object_count; ++object)
        {
            replacement[object] = inverted[object] = SN_INVALID_ID;
            sn_name_id_t id = sn_obj_name_id(module, object);
            if (id != SN_INVALID_ID && sn_obj_type(module, object) != SN_REG_OUT &&
                sn_obj_type(module, object) != SN_REG_IN)
                sn_vec_at(sn_module_id_t, &used_names, id) = module_id + 1;
        }
        // The REG vector never grows or shrinks in this loop. Removal is one
        // filtered topological copy after every consumer has been redirected.
        for (size_t index = 0; index < register_count; ++index)
        {
            reg = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_REG_OUT], index);
            uint32_t width = sn_obj_width(module, reg), flags = sn_obj_reg_flags(module, reg);
            bool latch = (flags & SN_REG_LATCH) != 0;
            sn_obj_id_t data = sn_reg_fanin(module, reg, SN_REG_DATA);
            sn_obj_id_t clock = sn_reg_fanin(module, reg, latch ? SN_REG_ENABLE : SN_REG_CLOCK);
            sn_obj_id_t enable = latch ? SN_INVALID_ID : sn_reg_fanin(module, reg, SN_REG_ENABLE);
            sn_obj_id_t set = sn_reg_fanin(module, reg, SN_REG_SET);
            sn_obj_id_t reset = sn_reg_fanin(module, reg, SN_REG_RESET);
            sn_obj_id_t reset_value = sn_reg_fanin(module, reg, SN_REG_RESET_VALUE);
            sn_obj_id_t initial = sn_obj_reg_init_data(module, reg), mask = sn_obj_reg_init_mask(module, reg);
            bool async_reset = reset != SN_INVALID_ID && (flags & SN_REG_RESET_ASYNC);
            bool async_set = set != SN_INVALID_ID && (flags & SN_REG_SET_ASYNC);
            if (clock == SN_INVALID_ID || data == SN_INVALID_ID ||
                (latch && (set != SN_INVALID_ID || reset != SN_INVALID_ID || flags != SN_REG_LATCH)))
            {
                reason = "register/latch has an unsupported control interface";
                goto cleanup;
            }
            if (reset_value != SN_INVALID_ID && sn_obj_width(module, reset_value) < width)
            {
                reason = "reset value is narrower than the register";
                goto cleanup;
            }
            bool joint = async_set && async_reset;
            sn_obj_id_t force_one = SN_INVALID_ID;
            if (async_set && reset != SN_INVALID_ID && !async_reset)
            {
                reason = "async set with higher-priority synchronous reset is not supported";
                goto cleanup;
            }
            // Gating preset with !reset creates an edge on reset release
            // that is absent from the RTL. Require explicit opt-in for the whole register.
            if (joint && !assume_exclusive)
            {
                reason = "async set with higher-priority reset requires mutually exclusive controls "
                         "(use -m only if non-overlap is guaranteed)";
                goto cleanup;
            }
            if (joint)
                stats->exclusive_bits += width;
            // With -l, clear and preset track the data throughout reset. The caller must
            // guarantee that the data is stable before and during the assertion.
            bool async_load = async_reset && reset_value != SN_INVALID_ID &&
                sn_obj_type(module, reset_value) != SN_CONST && sn_obj_type(module, reset_value) != SN_CONST0 &&
                sn_obj_type(module, reset_value) != SN_CONST1;
            if (async_load && !allow_async_load)
            {
                reason = "asynchronous reset value is not constant (use -l only for stable reset data)";
                goto cleanup;
            }
            if (async_load && async_set)
            {
                reason = "asynchronous load together with an asynchronous set is not supported";
                goto cleanup;
            }
            if (async_load)
                stats->async_load_bits += width;
            if (latch)
            {
                data = sn_ff_latch_data(module, data, clock);
                if (data == SN_INVALID_ID)
                {
                    reason = "allocation failure while cofactoring latch data";
                    goto cleanup;
                }
            }
            sn_obj_pair_t feedback = sn_module_add_loop_pair(module, width, sn_obj_is_signed(module, reg), NULL, NULL);
            sn_vec_at(sn_name_id_t, &module->name_ids, feedback.out) = sn_obj_name_id(module, reg);
            sn_module_dup_obj_annotations(module, feedback.out, module, reg);
            sn_module_dup_obj_annotations(module, feedback.in, module, sn_obj_pair_in(module, reg));
            replacement[reg] = feedback.out;
            bit_outputs = (sn_obj_id_t*)malloc(width * sizeof(*bit_outputs));
            if (!bit_outputs)
            {
                reason = "allocation failure in register bits";
                goto cleanup;
            }
            for (bit = 0; bit < width; ++bit)
            {
                bool reset_bit = (async_set && !joint) ||
                    (async_reset && !async_load && reset_value != SN_INVALID_ID && sn_const_bit(module, reset_value, bit));
                bool dual = (joint && !reset_bit) || async_load;
                if (initial != SN_INVALID_ID && (mask == SN_INVALID_ID || sn_const_bit(module, mask, bit)))
                {
                    if (!discard_init)
                    {
                        reason = "explicit initialization cannot be guaranteed by an ordinary Liberty cell";
                        goto cleanup;
                    }
                    ++stats->discarded_init_bits;
                }
                // Keep IQ equal to the RTL bit. Inverters can correct either
                // data or output polarity, but cannot change the value forced
                // asynchronously inside the cell.
                unsigned need = dual ? FF_BOTH : (async_reset || async_set) ?
                    (reset_bit ? FF_PRESET : FF_CLEAR) : 0;
                bool phase = false;
                if (best[latch][need] == SN_LIB_NONE && (need == FF_CLEAR || need == FF_PRESET))
                {
                    unsigned opposite = need == FF_CLEAR ? FF_PRESET : FF_CLEAR;
                    if (!allow_inverted_state || best[latch][opposite] == SN_LIB_NONE)
                    {
                        reason = need == FF_CLEAR ? "no legal asynchronous clear to preserve state polarity" :
                                                   "no legal asynchronous preset to preserve state polarity";
                        goto cleanup;
                    }
                    need = opposite;
                    phase = true;
                    ++stats->inverted_state_bits;
                }
                uint32_t chosen = best[latch][need];
                if (chosen == SN_LIB_NONE)
                {
                    reason = "no legal sequential cell in the selected target models";
                    goto cleanup;
                }
                const sn_seq_info_t* candidate = &candidates[chosen];
                if (output_phases[latch][need] < 0)
                {
                    bool oom = false;
                    sn_expr_lit_t output = sn_seq_projection(&candidate->graph,
                        candidate->graph.roots[SN_SEQ_OUTPUT], &oom);
                    if (oom) { reason = "allocation failure in output projection"; goto cleanup; }
                    output_phases[latch][need] = (int)(output & 1);
                }
                bool output_phase = output_phases[latch][need] != 0;
                uint32_t pin_count = library->cells[chosen].input_count;
                sn_obj_id_t pins[4]; // clock, data, clear, preset; every role is distinct
                if (pin_count > 4)
                { reason = "candidate exceeds the four distinct sequential pin roles"; goto cleanup; }
                sn_obj_id_t next = sn_ff_bit(module, data, bit);
                if (enable != SN_INVALID_ID)
                    next = sn_module_add_mux(module, enable, next, sn_ff_bit(module, feedback.out, bit), NULL);
                if (set != SN_INVALID_ID && !async_set)
                {
                    sn_obj_id_t active = flags & SN_REG_SET_NEGEDGE ? sn_ff_invert(module, set, inverted, object_count) : set;
                    uint32_t one = 1;
                    next = sn_module_add_mux(module, active, sn_module_add_const(module, 1, false, &one, NULL), next, NULL);
                }
                if (reset != SN_INVALID_ID && !async_reset)
                {
                    sn_obj_id_t active = flags & SN_REG_RESET_NEGEDGE ? sn_ff_invert(module, reset, inverted, object_count) : reset;
                    uint32_t zero = 0;
                    sn_obj_id_t value = reset_value == SN_INVALID_ID ?
                        sn_module_add_const(module, 1, false, &zero, NULL) : sn_ff_bit(module, reset_value, bit);
                    next = sn_module_add_mux(module, active, value, next, NULL);
                }
                // Correct a complemented Liberty next_state at D, and a
                // complemented output at the fanout, independently.
                if (phase != ((candidate->data & 1) != 0))
                    next = sn_ff_invert(module, next, inverted, object_count);
                pins[(candidate->data >> 1) - 1] = next;
                bool invert_clock = ((candidate->clock & 1) != 0) != (!latch && (flags & SN_REG_CLOCK_NEGEDGE));
                pins[(candidate->clock >> 1) - 1] = invert_clock ? sn_ff_invert(module, clock, inverted, object_count) : clock;
                stats->clock_inversions += invert_clock;
                sn_expr_lit_t active_port = 0;
                if (async_load)
                {
                    sn_obj_id_t active = flags & SN_REG_RESET_NEGEDGE ? sn_ff_invert(module, reset, inverted, object_count) : reset;
                    sn_obj_id_t value = sn_ff_bit(module, reset_value, bit);
                    sn_obj_id_t to_one_inputs[2] = {active, value};
                    sn_obj_id_t to_zero_inputs[2] = {active, sn_ff_invert(module, value, inverted, object_count)};
                    sn_obj_id_t to_one = sn_module_add_operator(module, SN_BIT_AND, 1, false, 2, to_one_inputs, NULL);
                    sn_obj_id_t to_zero = sn_module_add_operator(module, SN_BIT_AND, 1, false, 2, to_zero_inputs, NULL);
                    pins[(candidate->clear >> 1) - 1] = (candidate->clear & 1) ?
                        sn_ff_invert(module, to_zero, inverted, object_count) : to_zero;
                    pins[(candidate->preset >> 1) - 1] = (candidate->preset & 1) ?
                        sn_ff_invert(module, to_one, inverted, object_count) : to_one;
                }
                else if (dual)
                {
                    sn_expr_lit_t reset_pin = candidate->clear;
                    sn_expr_lit_t set_pin = candidate->preset;
                    pins[(reset_pin >> 1) - 1] = !!(flags & SN_REG_RESET_NEGEDGE) != (reset_pin & 1) ?
                        sn_ff_invert(module, reset, inverted, object_count) : reset;
                    pins[(set_pin >> 1) - 1] = !!(flags & SN_REG_SET_NEGEDGE) != (set_pin & 1) ?
                        sn_ff_invert(module, set, inverted, object_count) : set;
                }
                else if (async_reset || async_set)
                {
                    sn_obj_id_t control = async_reset ? reset : set;
                    bool active_low = (flags & (async_reset ? SN_REG_RESET_NEGEDGE : SN_REG_SET_NEGEDGE)) != 0;
                    if (joint)
                    {
                        // Both events force this bit high, even when they overlap.
                        if (force_one == SN_INVALID_ID)
                        {
                            sn_obj_id_t controls[2] = {
                                active_low ? sn_ff_invert(module, reset, inverted, object_count) : reset,
                                flags & SN_REG_SET_NEGEDGE ? sn_ff_invert(module, set, inverted, object_count) : set};
                            force_one = sn_module_add_operator(module, SN_LOG_OR, 1, false, 2, controls, NULL);
                        }
                        control = force_one;
                        active_low = false;
                    }
                    active_port = need == FF_PRESET ? candidate->preset : candidate->clear;
                    pins[(active_port >> 1) - 1] = active_low != ((active_port & 1) != 0) ?
                        sn_ff_invert(module, control, inverted, object_count) : control;
                }
                sn_expr_lit_t async_ports[] = {candidate->clear, candidate->preset};
                for (unsigned port = 0; port < 2 && !dual; ++port)
                    if (async_ports[port] && async_ports[port] != active_port)
                    {
                        uint32_t inactive = async_ports[port] & 1;
                        pins[(async_ports[port] >> 1) - 1] = sn_module_add_const(module, 1, false, &inactive, NULL);
                        ++stats->inactive_ties;
                    }
                // Give the physical cell the logical bit's name as well.
                // External readers need not understand SN proof attributes.
                char fallback[80];
                char* state_name = NULL;
                if (sn_obj_name_id(module, reg) != SN_INVALID_ID && sn_obj_name(module, reg)[0])
                {
                    state_name = sn_register_bit_name(module, reg, state_names, bit);
                    if (!state_name)
                    {
                        reason = "cannot construct the source bit name (check sn_register_range)";
                        goto cleanup;
                    }
                }
                else
                    snprintf(fallback, sizeof(fallback), "sn_ff_%u_%u", reg, bit);
                char* physical = state_name ? state_name : fallback;
                size_t length = strlen(physical);
                // Scalar output registers share a name with a port. Verilog
                // requires a distinct instance identifier in that scope.
                sn_name_id_t reg_name = sn_obj_name_id(module, reg);
                bool port_alias = state_name && width == 1 &&
                    sn_vec_at(sn_module_id_t, &used_names, reg_name) == module_id + 1 &&
                    !strcmp(state_name, sn_obj_name(module, reg)) &&
                    sn_module_find_named_type_object(module, SN_PO, reg_name) != SN_INVALID_ID;
                if (port_alias) strcpy(physical + length, "_reg");
                unsigned suffix = 0;
                sn_name_id_t id;
                // Even if a later scalar has not been mapped yet, it owns
                // its exact RTL name ahead of any synthesized alias.
                while ((id = sn_name_find(&design->names, physical)) < used_names.size &&
                       (sn_vec_at(sn_module_id_t, &used_names, id) == module_id + 1 ||
                        ((port_alias || suffix) &&
                         sn_module_find_named_type_object(module, SN_REG_OUT, id) != SN_INVALID_ID)))
                    snprintf(physical + length, 32, "__sn%u", ++suffix);
                sn_obj_id_t gate = sn_module_add_library_gate(module, chosen, pins, physical, NULL);
                id = sn_obj_name_id(module, gate);
                // A scalar cell now has the register name. Its feedback
                // wire must not compete for the same Verilog identifier.
                if (port_alias || id == sn_obj_name_id(module, feedback.out))
                    sn_vec_at(sn_name_id_t, &module->name_ids, feedback.out) = SN_INVALID_ID;
                if (id >= used_names.size)
                    sn_vec_resize(sn_module_id_t, &used_names, (size_t)id + 1);
                sn_vec_at(sn_module_id_t, &used_names, id) = module_id + 1;
                physical[length] = 0;
                // Proof correspondence only: logical source Q = cell IQ XOR
                // phase. This survives SN round trips and combinational @put;
                // it does not claim any physical initialization requirement.
                sn_module_add_attribute_record(module, gate, "sn_state_phase", phase ? "1" : "0");
                if (state_name)
                {
                    sn_module_add_attribute_record(module, gate, "sn_state_name", state_name);
                    free(state_name);
                }
                sn_obj_id_t output = sn_owner_output(module, gate, 0);
                if (phase != output_phase)
                    output = sn_ff_invert(module, output, inverted, object_count);
                bit_outputs[bit] = output;
                ++stats->bits;
                stats->latches += latch;
            }
            sn_obj_id_t packed = width == 1 ? bit_outputs[0] : sn_module_add_concat(module, width, bit_outputs, NULL);
            sn_obj_connect(module, feedback.in, 0, packed);
            free(bit_outputs);
            bit_outputs = NULL;
            ++stats->registers;
        }
        if (profile) profile->construct += sn_ff_map_elapsed(profile);
        remove = (uint8_t*)calloc(module->obj_types.size, 1);
        if (!remove)
        {
            reason = "allocation failure in register removal";
            goto cleanup;
        }
        for (size_t index = 0; index < register_count; ++index)
        {
            reg = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_REG_OUT], index);
            remove[reg] = remove[sn_obj_pair_in(module, reg)] = 1;
        }
        for (sn_obj_id_t object = 0; object < module->obj_types.size; ++object)
            if (!remove[object])
                for (uint32_t pin = 0; pin < sn_obj_fanin_count(module, object); ++pin)
                {
                    sn_obj_id_t fanin = sn_obj_fanin(module, object, pin);
                    if (fanin < object_count && replacement[fanin] != SN_INVALID_ID)
                        sn_obj_connect(module, object, pin, replacement[fanin]);
                }
        if (profile) profile->reconnect += sn_ff_map_elapsed(profile);
        sn_name_id_t name = module->name;
        char temporary[80];
        uint32_t suffix = (uint32_t)design->modules.size;
        do { snprintf(temporary, sizeof(temporary), "sn_ff_module_%u", suffix++); }
        while (sn_design_find_module(design, temporary) != SN_INVALID_ID);
        sn_module_id_t rebuilt = sn_boundary_dup_filtered_topo(design, module_id, remove, temporary);
        if (profile) profile->compact += sn_ff_map_elapsed(profile);
        sn_design_replace_appended_module(design, module_id, name, rebuilt);
        free(remove); remove = NULL;
        free(state_names); state_names = NULL;
        free(replacement); replacement = NULL;
        free(inverted); inverted = NULL;
        if (profile)
        {
            profile->replace += sn_ff_map_elapsed(profile);
            if (!stats->modules || profile->stamp - start > profile->slowest)
            {
                profile->slowest = profile->stamp - start;
                profile->slowest_module = module_id;
            }
        }
        ++stats->modules;
    }
cleanup:
    sn_design_end_rebuild(design);
    if (reason && diagnostics)
        fprintf(diagnostics, "Cannot map FF: module %u, register %u, bit %u: %s.\n", module_id, reg, bit, reason);
    if (candidates)
        for (uint32_t cell = 0; cell < library->cell_count; ++cell)
            sn_seq_info_destroy(&candidates[cell]);
    free(candidates);
    free(reachable);
    free(replacement);
    free(state_names);
    free(inverted);
    free(bit_outputs);
    free(remove);
    sn_vec_destroy(&pending);
    sn_vec_destroy(&used_names);
    return !reason;
}

/**Function*************************************************************

  Synopsis    [Maps with RTL state polarity and optional phase timing.]

***********************************************************************/
static inline bool sn_design_map_ff_profile(sn_design_t* design, sn_module_id_t root, const uint8_t* target_cells,
                                            bool discard_init, bool assume_exclusive, bool allow_async_load,
                                            sn_ff_map_stats_t* stats, FILE* diagnostics,
                                            sn_ff_map_profile_t* profile)
{
    return sn_design_map_ff_configured(design, root, target_cells, discard_init, assume_exclusive,
                                       allow_async_load, false, stats, diagnostics, profile);
}

static inline bool sn_design_map_ff_internal(sn_design_t* design, sn_module_id_t root, const uint8_t* target_cells,
                                             bool discard_init, bool assume_exclusive, bool allow_async_load,
                                             sn_ff_map_stats_t* stats, FILE* diagnostics)
{
    return sn_design_map_ff_profile(design, root, target_cells, discard_init, assume_exclusive,
                                    allow_async_load, stats, diagnostics, NULL);
}

/**Function*************************************************************

  Synopsis    [Maps registers without assuming exclusive asynchronous controls.]

***********************************************************************/
static inline bool sn_design_map_ff_options(sn_design_t* design, sn_module_id_t root, const uint8_t* target_cells,
                                            bool discard_init, sn_ff_map_stats_t* stats, FILE* diagnostics)
{
    return sn_design_map_ff_internal(design, root, target_cells, discard_init, false, false, stats, diagnostics);
}

/**Function*************************************************************

  Synopsis    [Maps registers while retaining strict initialization semantics.]

***********************************************************************/
static inline bool sn_design_map_ff(sn_design_t* design, sn_module_id_t root, const uint8_t* target_cells,
                                    sn_ff_map_stats_t* stats, FILE* diagnostics)
{
    return sn_design_map_ff_options(design, root, target_cells, false, stats, diagnostics);
}

ABC_NAMESPACE_HEADER_END
#endif
