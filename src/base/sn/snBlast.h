/**CFile****************************************************************

  FileName    [snBlast.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Bit-blasting flat or hierarchical SN designs into AIGs.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snBlast.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef SN_BLAST_H
#define SN_BLAST_H

// Ordinary SN extraction shares one structural hash across instance frames.
// Custom operator lowering can provide its own hash and trial storage.

#include "sn.h"
#include "snShift.h"
#include "aig/miniaig/miniaig.h"

#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

ABC_NAMESPACE_HEADER_START

typedef enum sn_blast_mul_mode_t
{
    SN_BLAST_MUL_BAUGH_WOOLEY = 0,
    SN_BLAST_MUL_BOOTH = 1
} sn_blast_mul_mode_t;

typedef enum sn_blast_mode_t
{
    // State elements are exposed as extra PI/PO pairs and are not marked as latches.
    SN_BLAST_COMB = 0,
    // State outputs are extra CIs, state inputs are the final COs, and nRegs is set.
    SN_BLAST_SEQ = 1,
    // Emit the sequential transition relation as a combinational AIG. Synchronous controls are folded into each
    // next-state function exactly as in sequential mode, but nRegs remains zero. This is intended for combinational
    // equivalence checking of state logic before and after word-level transformations.
    SN_BLAST_TRANSITION = 2
} sn_blast_mode_t;

static inline bool sn_blast_mode_has_transition(sn_blast_mode_t mode)
{
    return mode == SN_BLAST_SEQ || mode == SN_BLAST_TRANSITION;
}

typedef struct sn_blast_ctx_t sn_blast_ctx_t;
typedef int* (*sn_blast_special_eval_fn)(sn_blast_ctx_t* ctx, sn_obj_id_t object);

// Diagnostic for a single evaluated shift. 1..3 encode the number of
// controlling literals in the selected table, not the amount word width.
enum
{
    SN_SHIFT_NONE, SN_SHIFT_ONE, SN_SHIFT_TWO, SN_SHIFT_THREE,
    SN_SHIFT_NO_CUT, SN_SHIFT_LIMIT, SN_SHIFT_FEW, SN_SHIFT_FIXED,
    SN_SHIFT_SMALL, SN_SHIFT_WIDE, SN_SHIFT_VARIABLE, SN_SHIFT_COUNT
};

typedef struct sn_blast_options_t
{
    sn_blast_mul_mode_t mul_mode;
    bool ripple_adders;
    bool delay_comparators;
    bool abstract_memories;
    // Mapped __sn_ memory primitive instances stay opaque by default;
    // clearing this expands them for verification while plain SN memories
    // remain ordinary memory boundaries.
    bool abstract_memory_primitives;
    bool abstract_multipliers;
    bool abstract_carries;
    // Treat every child instance as a combinational boundary. This derives one natural module partition while
    // preserving the hierarchy and is used by module-by-module logic mapping.
    bool abstract_instances;
    bool expose_register_controls;
    sn_blast_mode_t mode;
    // Cut scalar Liberty FFs, state tables and cells with missing output functions.
    // Their pins become ordinary CIs/COs, so @put can re-instantiate them unchanged.
    bool opaque_sequential_gates;
    // Analysis-only comb extraction: expose clocks and async controls as
    // probes too. They are not part of the ordinary @put boundary contract.
    bool probe_all_register_controls;
    // Analysis-only: expose individual native latch boundaries through
    // hierarchy instead of boxing their containing modules. Never a sampled
    // sequential AIG or an ordinary @put extraction contract.
    bool flatten_latch_modules;
    // Positional verification keeps the RTL state polarity, irrespective of initialization values.
    bool raw_state;
    bool abstract_mul_operators;
    // Optional occurrence selector. The frame argument identifies the enclosing hierarchy occurrence.
    bool (*cut_instance)(void* context, const void* frame, sn_obj_id_t inst);
    void* cut_context;
    const uint8_t* verification_modules; // Optional preflight mask of modules present outside explicit cuts.
    // Optional analysis observer. Borrowed literals describe this object's
    // outputs after evaluation or boundary seeding. Evaluated multi-output
    // gates supply every output; seeded boundaries report each output object.
    void (*observe_object)(void*, const sn_module_t*, sn_obj_id_t, Mini_Aig_t*, const int*, uint32_t);
    void* observe_context;
    // Optional operator implementation. NULL results use the original lowering.
    // The common driver owns ordering, caching, occurrence frames and boundaries.
    sn_blast_special_eval_fn lower_operator;
    void* lower_context;
    // @blast2 only. Permit a compact but potentially deeper GF(256) ROM implementation.
    bool field_rom;
    bool opaque_multistate_gates; // Explicit @blast -f, @blast2 -f, @map_cell -f or conditional @cec -b.
    bool simple_aig; // @blast -n preserves individual ANDs, including constant fanins.
    // Optional enter/leave hook for uncached evaluations. Returns the caller's type.
    sn_obj_type_t (*profile)(sn_blast_ctx_t*, sn_obj_type_t, bool);
    void* profile_context;
    int (*port_constant)(void*, const sn_module_t*, sn_obj_id_t, uint32_t);
    void* port_context;
    bool narrow_shifts; // An observer of complete words needs every bit in both @blast2 passes.
    bool structural_reuse; // @blast -g -s, also group identical single-use leaves
    uint8_t* shift_results; // Optional per-object array for single-master characterization.
} sn_blast_options_t;

static inline sn_blast_options_t sn_blast_default_options(void)
{
    sn_blast_options_t options = {SN_BLAST_MUL_BAUGH_WOOLEY, false, true, true, true, true, true, false, true,
                                  SN_BLAST_COMB, false, false, false, false, false, NULL, NULL, NULL, NULL, NULL,
                                  NULL, NULL, false, false, false, NULL, NULL, NULL, NULL, true, false, NULL};
    return options;
}

// AIG registers represent edge-triggered state. Hierarchical blasting exposes
// latches as combinational boundaries. Use this query to reject a reachable
// latch before constructing an AIG.
static inline sn_module_id_t sn_design_find_reachable_latch(const sn_design_t* design, sn_module_id_t root,
                                                             sn_obj_id_t* returned_latch)
{
    assert(design && root < design->modules.size);
    uint8_t* seen = (uint8_t*)calloc(design->modules.size, 1);
    sn_module_id_t* pending = (sn_module_id_t*)malloc(sizeof(sn_module_id_t) * design->modules.size);
    size_t pending_count = 0;
    assert(seen && pending);
    seen[root] = 1;
    pending[pending_count++] = root;
    while (pending_count)
    {
        sn_module_id_t module_id = pending[--pending_count];
        const sn_module_t* module = sn_design_get_module_const(design, module_id);
        if (!sn_module_is_technology_primitive(module))
            for (size_t i = 0; i < module->type_objects[SN_REG_OUT].size; i++)
                if (sn_obj_reg_flags(module, sn_vec_at(sn_obj_id_t, &module->type_objects[SN_REG_OUT], i)) &
                    SN_REG_LATCH)
                {
                    if (returned_latch)
                        *returned_latch = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_REG_OUT], i);
                    free(pending);
                    free(seen);
                    return module_id;
                }
        for (size_t i = 0; i < module->type_objects[SN_INST].size; i++)
        {
            sn_module_id_t child = sn_inst_module_id(module, sn_vec_at(sn_obj_id_t, &module->type_objects[SN_INST], i));
            assert(child < design->modules.size);
            if (!seen[child])
            {
                seen[child] = 1;
                pending[pending_count++] = child;
            }
        }
    }
    free(pending);
    free(seen);
    if (returned_latch)
        *returned_latch = SN_INVALID_ID;
    return SN_INVALID_ID;
}

// An external builder owns its structural hash. Keep the standalone MiniAIG
// API independent of GIA. A negative return signals a construction failure.
struct sn_blast_cache_t;
typedef struct sn_blast_target_t
{
    void* data;
    void* (*start)(uint64_t terminals);
    int (*append_ci)(void*);
    int (*hash_and)(sn_blast_ctx_t*, int, int);
    int (*append_co)(void*, int);
    struct sn_blast_cache_t* cache;
    bool (*and_inputs)(void*, int, int*); // Optional inspection of committed ANDs.
} sn_blast_target_t;

typedef struct sn_blast_hash_t
{
    const sn_blast_target_t* target;
    int* slots;
    size_t capacity, used;
    bool failed;
} sn_blast_hash_t;

struct sn_blast_ctx_t
{
    const sn_module_t* module;
    Mini_Aig_t* aig;
    sn_blast_options_t options;
    int** bits;
    uint8_t* state;
    sn_shift_use_t** shift_slot; // Shared across occurrences of this definition.
    int** gate_state; // sampled Liberty FF state, separate from output literals
    int* cycle_bits;
    sn_expr_lit_t* gate_scratch;
    bool* failed;
    sn_blast_special_eval_fn special_eval;
    void* special_data;
    sn_blast_hash_t* hash; // Shared by all occurrence frames of one extraction.
};

static inline int* sn_blast_eval(sn_blast_ctx_t* ctx, sn_obj_id_t object);

static inline bool sn_blast_reg_init_bit(const sn_module_t* module, sn_obj_id_t reg_out, uint32_t bit)
{
    sn_obj_id_t data = sn_obj_reg_init_data(module, reg_out);
    sn_obj_id_t mask = sn_obj_reg_init_mask(module, reg_out);
    assert(bit < sn_obj_width(module, reg_out));
    if (data == SN_INVALID_ID)
        return false;
    return (mask == SN_INVALID_ID || sn_const_bit(module, mask, bit)) && sn_const_bit(module, data, bit);
}

static inline int* sn_blast_alloc_bits(uint32_t width)
{
    assert(width);
    size_t bytes = sizeof(int) * (size_t)width;
    if (!width || bytes / sizeof(int) != width)
        abort();
    int* bits = (int*)malloc(bytes);
    assert(bits);
    if (!bits)
        abort();
    return bits;
}

static inline void sn_blast_copy(int* dst, const int* src, uint32_t width)
{
    for (uint32_t i = 0; i < width; i++)
        dst[i] = src[i];
}

static inline int sn_blast_bit(const sn_blast_ctx_t* ctx, sn_obj_id_t object, uint32_t bit)
{
    const sn_module_t* module = ctx->module;
    (void)module;
    assert(object < module->obj_types.size);
    assert(bit < sn_obj_width(module, object));
    return ctx->bits[object][bit];
}

static inline int sn_blast_fill_bit(const sn_blast_ctx_t* ctx, sn_obj_id_t object, uint32_t bit, bool sign)
{
    uint32_t width = sn_obj_width(ctx->module, object);
    if (bit < width)
        return sn_blast_bit(ctx, object, bit);
    return sign ? sn_blast_bit(ctx, object, width - 1) : Mini_AigLitConst0();
}

static inline int* sn_blast_extend(sn_blast_ctx_t* ctx, sn_obj_id_t object, uint32_t width, bool sign)
{
    sn_blast_eval(ctx, object);
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; i++)
        result[i] = sn_blast_fill_bit(ctx, object, i, sign);
    return result;
}

/**Function*************************************************************

  Synopsis    [Finds an AND or a free slot for its sorted input literals.]

  Description [Slots hold positive AND literals. Their fanins in the MiniAIG
               supply the keys even when Mini_AigPush moves the backing array.]

***********************************************************************/
static inline size_t sn_blast_hash_slot(const sn_blast_hash_t* hash, Mini_Aig_t* aig, int lo, int hi)
{
    uint64_t key = ((uint64_t)(uint32_t)lo << 32) | (uint32_t)hi;
    size_t mask = hash->capacity - 1;
    size_t i = (size_t)((key * UINT64_C(0x9e3779b97f4a7c15)) >> 32) & mask;
    while (hash->slots[i])
    {
        int lit = hash->slots[i];
        if (aig->pArray[lit] == lo && aig->pArray[lit + 1] == hi) break;
        i = (i + 1) & mask;
    }
    return i;
}

/**Function*************************************************************

  Synopsis    [Rehashes the ANDs, keeping the old table if allocation fails.]

***********************************************************************/
static inline bool sn_blast_hash_grow(sn_blast_hash_t* hash, Mini_Aig_t* aig)
{
    size_t old_size = hash->capacity;
    int* old = hash->slots;
    if (old_size > SIZE_MAX / (2 * sizeof(int))) return false;
    size_t size = old_size ? 2 * old_size : 256;
    int* slots = (int*)calloc(size, sizeof(int));
    if (!slots) return false;
    hash->slots = slots;
    hash->capacity = size;
    for (size_t i = 0; i < old_size; i++)
    {
        int lit = old[i];
        if (lit)
            slots[sn_blast_hash_slot(hash, aig, aig->pArray[lit], aig->pArray[lit + 1])] = lit;
    }
    free(old);
    return true;
}

/**Function*************************************************************

  Synopsis    [Checks space before constructing raw nodes for @blast -n.]

  Description [All frames share the failure flag. On failure the current
               operator unwinds with valid literals and the entire temporary
               extraction is discarded before publishing any outputs.]

***********************************************************************/
static inline bool sn_blast_reserve(sn_blast_ctx_t* ctx, uint64_t nodes)
{
    if (*ctx->failed) return false;
    if (Mini_AigTryReserve(ctx->aig, nodes)) return true;
    fprintf(stderr, "@blast -n: cannot grow MiniAIG beyond %d objects (limit %d). "
                    "Try @blast without -n or select a smaller module with -M.\n",
            Mini_AigNodeNum(ctx->aig), Mini_AigMaxCap() / 2);
    *ctx->failed = true;
    return false;
}

// Return a simplified literal, or -1 if a real AND is needed.
static inline int sn_blast_and_trivial(int a, int b)
{
    if (a < 2) return a ? b : 0;
    if (b < 2) return b ? a : 0;
    if (a == b) return a;
    return a == (b ^ 1) ? 0 : -1;
}

// Keep all literals valid while unwinding a failed construction.
static inline int sn_blast_checked_lit(sn_blast_hash_t* hash, int lit)
{
    if (lit >= 0) return lit;
    hash->failed = true;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Simplifies and shares ANDs when the context has a hash table.]

***********************************************************************/
static inline int sn_blast_and_lit(sn_blast_ctx_t* ctx, int a, int b)
{
    sn_blast_hash_t* hash = ctx->hash;
    // @blast -n and custom MiniAIG lowering append raw ANDs.
    if (!hash)
    {
        if (ctx->options.simple_aig && !sn_blast_reserve(ctx, 1)) return 0;
        return Mini_AigAnd(ctx->aig, a, b);
    }
    // Custom lowering can require distinct local identities even for trivial ANDs.
    if (!ctx->options.lower_operator)
    {
        int trivial = sn_blast_and_trivial(a, b);
        if (trivial >= 0) return trivial;
    }
    if (hash->failed) return 0;
    if (hash->target)
        return sn_blast_checked_lit(hash, hash->target->hash_and(ctx, a, b));
    if (a > b) { int tmp = a; a = b; b = tmp; }
    if (hash->used >= hash->capacity * 2 / 3 && !sn_blast_hash_grow(hash, ctx->aig))
    {
        fprintf(stderr, "SN blast: cannot allocate the structural hash table.\n");
        hash->failed = true;
        return 0;
    }
    size_t i = sn_blast_hash_slot(hash, ctx->aig, a, b);
    if (!hash->slots[i])
    {
        hash->slots[i] = Mini_AigAnd(ctx->aig, a, b);
        hash->used++;
    }
    return hash->slots[i];
}

/**Function*************************************************************

  Synopsis    [Builds an OR using complemented AND inputs and output.]

***********************************************************************/
static inline int sn_blast_or_lit(sn_blast_ctx_t* ctx, int a, int b)
{
    return sn_blast_and_lit(ctx, a ^ 1, b ^ 1) ^ 1;
}

/**Function*************************************************************

  Synopsis    [Folds constants and equal mux branches before building ANDs.]

***********************************************************************/
static inline int sn_blast_mux_simplified(sn_blast_ctx_t* ctx, int select, int one, int zero)
{
    if (one == zero) return one;
    if (select < 2) return select ? one : zero;
    if (one < 2 && zero < 2) return select ^ zero;
    if (!zero) return sn_blast_and_lit(ctx, select, one);
    if (!one) return sn_blast_and_lit(ctx, select ^ 1, zero);
    if (one == 1) return sn_blast_or_lit(ctx, select, zero);
    if (zero == 1) return sn_blast_or_lit(ctx, select ^ 1, one);
    int a = sn_blast_and_lit(ctx, select, one);
    int b = sn_blast_and_lit(ctx, select ^ 1, zero);
    return sn_blast_or_lit(ctx, a, b);
}

/**Function*************************************************************

  Synopsis    [Selects simplified or raw mux construction for this context.]

***********************************************************************/
static inline int sn_blast_mux_lit(sn_blast_ctx_t* ctx, int select, int one, int zero)
{
    if (ctx->options.simple_aig && !sn_blast_reserve(ctx, 3)) return 0;
    if (!ctx->hash) return Mini_AigMux(ctx->aig, select, one, zero);
    if (!ctx->options.lower_operator) return sn_blast_mux_simplified(ctx, select, one, zero);
    // Preserve the three-AND reference topology when timing alternative muxes.
    int a = sn_blast_and_lit(ctx, select, one);
    int b = sn_blast_and_lit(ctx, select ^ 1, zero);
    return sn_blast_or_lit(ctx, a, b);
}

/**Function*************************************************************

  Synopsis    [Builds an XOR as a mux with complementary data inputs.]

***********************************************************************/
static inline int sn_blast_xor_lit(sn_blast_ctx_t* ctx, int a, int b)
{
    return sn_blast_mux_lit(ctx, a, b ^ 1, b);
}

/**Function*************************************************************

  Synopsis    [Reduces a nonempty literal array in place by AND or XOR.]

***********************************************************************/
static inline int sn_blast_reduce(sn_blast_ctx_t* ctx, int* bits, uint32_t count, bool parity)
{
    assert(count);
    while (count > 1)
    {
        uint32_t i;
        for (i = 0; i < count / 2; i++)
            bits[i] = parity ? sn_blast_xor_lit(ctx, bits[2 * i], bits[2 * i + 1])
                             : sn_blast_and_lit(ctx, bits[2 * i], bits[2 * i + 1]);
        if (count & 1) bits[i++] = bits[count - 1];
        count = i;
    }
    return bits[0];
}

static inline int sn_blast_or(sn_blast_ctx_t* ctx, const int* bits, uint32_t width)
{
    assert(width);
    assert(width <= INT_MAX);
    int* temp = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; i++)
        temp[i] = Mini_AigLitNot(bits[i]);
    int result = Mini_AigLitNot(sn_blast_reduce(ctx, temp, width, false));
    free(temp);
    return result;
}

static inline int sn_blast_and(sn_blast_ctx_t* ctx, const int* bits, uint32_t width)
{
    assert(width);
    assert(width <= INT_MAX);
    int* temp = sn_blast_alloc_bits(width);
    sn_blast_copy(temp, bits, width);
    int result = sn_blast_reduce(ctx, temp, width, false);
    free(temp);
    return result;
}

static inline int sn_blast_xor(sn_blast_ctx_t* ctx, const int* bits, uint32_t width)
{
    assert(width);
    assert(width <= INT_MAX);
    int* temp = sn_blast_alloc_bits(width);
    sn_blast_copy(temp, bits, width);
    int result = sn_blast_reduce(ctx, temp, width, true);
    free(temp);
    return result;
}

static inline int sn_blast_lut_rec(sn_blast_ctx_t* ctx, const int* inputs, uint32_t count, uint64_t truth)
{
    if (count == 0)
        return (truth & 1) ? Mini_AigLitConst1() : Mini_AigLitConst0();
    uint32_t half = UINT32_C(1) << (count - 1);
    uint64_t mask = half == 32 ? UINT32_MAX : (UINT64_C(1) << half) - 1;
    int zero = sn_blast_lut_rec(ctx, inputs, count - 1, truth & mask);
    int one = sn_blast_lut_rec(ctx, inputs, count - 1, truth >> half);
    return sn_blast_mux_lit(ctx, inputs[count - 1], one, zero);
}

/**Function*************************************************************

  Synopsis    [Builds the seven-AND adder from Wlc_BlastFullAdder().]

  Description [Propagating complements simplifies the case of a constant-one
               input. Three independent inputs use seven AND nodes.]

***********************************************************************/
static inline void sn_blast_build_full_adder(sn_blast_ctx_t* ctx, int a, int b, int c, int* carry, int* sum)
{
    bool complement = a == Mini_AigLitConst1() || b == Mini_AigLitConst1() || c == Mini_AigLitConst1();
    if (complement)
    {
        a = Mini_AigLitNot(a);
        b = Mini_AigLitNot(b);
        c = Mini_AigLitNot(c);
    }
    int and1 = sn_blast_and_lit(ctx, a, b);
    int and1n = sn_blast_and_lit(ctx, Mini_AigLitNot(a), Mini_AigLitNot(b));
    int x_ab = sn_blast_and_lit(ctx, Mini_AigLitNot(and1), Mini_AigLitNot(and1n));
    int and2 = sn_blast_and_lit(ctx, c, x_ab);
    int and2n = sn_blast_and_lit(ctx, Mini_AigLitNot(c), Mini_AigLitNot(x_ab));
    *sum = sn_blast_and_lit(ctx, Mini_AigLitNot(and2), Mini_AigLitNot(and2n));
    *carry = sn_blast_or_lit(ctx, and1, and2);
    if (complement)
    {
        *sum = Mini_AigLitNot(*sum);
        *carry = Mini_AigLitNot(*carry);
    }
}

static inline void sn_blast_add_inplace_ripple(sn_blast_ctx_t* ctx, int* dst, const int* add, uint32_t width,
                                               bool subtract)
{
    int carry = subtract ? Mini_AigLitConst1() : Mini_AigLitConst0();
    for (uint32_t i = 0; i < width; i++)
    {
        int value = subtract ? Mini_AigLitNot(add[i]) : add[i];
        sn_blast_build_full_adder(ctx, dst[i], value, carry, &carry, &dst[i]);
    }
}

// XOR using an existing a & b node. This is the polarity used by Wlc_BlastFullAdder() and saves one AIG node
// whenever an adder generate or propagate-carry term is already available.
static inline int sn_blast_xor_with_and(sn_blast_ctx_t* ctx, int a, int b, int and_ab)
{
    int and_neither = sn_blast_and_lit(ctx, Mini_AigLitNot(a), Mini_AigLitNot(b));
    return sn_blast_and_lit(ctx, Mini_AigLitNot(and_ab), Mini_AigLitNot(and_neither));
}

// Brent-Kung parallel-prefix addition. The prefix pairs are (propagate, generate), and the two sweeps follow the
// topology used by ABC's &genadder -b. Inputs and results remain in SN's LSB-first significance order.
static inline void sn_blast_add_inplace_brent_kung(sn_blast_ctx_t* ctx, int* dst, const int* add, uint32_t width,
                                                   bool subtract)
{
    // The prefix schedule needs up to two entries per bit. Check both the
    // 32-bit operation count and the allocation size before forming it.
    if (!width || width - 1 > UINT32_MAX / 2 || (uint64_t)(width - 1) * 2 * sizeof(uint32_t) > PTRDIFF_MAX)
        abort();
    // A - B is A + ~B + 1: complement the second operand and use a constant-one carry-in. Folding this carry
    // into the bit-0 generate before the prefix sweeps avoids adding it separately to every group carry.
    bool carry_in = subtract;
    uint32_t prefix_width = width - 1;
    int* props = sn_blast_alloc_bits(width);
    int* group_props = prefix_width ? sn_blast_alloc_bits(prefix_width) : NULL;
    int* group_gens = prefix_width ? sn_blast_alloc_bits(prefix_width) : NULL;
    int* local_terms = prefix_width ? sn_blast_alloc_bits(prefix_width) : NULL;
    for (uint32_t i = 0; i < width; i++)
    {
        int value = carry_in ? Mini_AigLitNot(add[i]) : add[i];
        if (i < prefix_width)
        {
            int generate = sn_blast_and_lit(ctx, dst[i], value);
            props[i] = sn_blast_xor_with_and(ctx, dst[i], value, generate);
            group_props[i] = props[i];
            group_gens[i] = i == 0 && carry_in ? sn_blast_or_lit(ctx, dst[i], value) : generate;
            local_terms[i] = -1;
        }
        else
            props[i] = sn_blast_xor_lit(ctx, dst[i], value);
    }

    // The carry leaving the most-significant result bit is discarded, so construct prefixes only through bit
    // width - 2. Record the complete Brent-Kung schedule first. A group-propagate output is useful only when a
    // later operation updates the same target; omitting all other propagate outputs removes dead prefix logic.
    uint32_t* targets = prefix_width ? (uint32_t*)malloc(sizeof(uint32_t) * 2 * prefix_width) : NULL;
    uint32_t* lowers = prefix_width ? (uint32_t*)malloc(sizeof(uint32_t) * 2 * prefix_width) : NULL;
    uint32_t* last_target = prefix_width ? (uint32_t*)malloc(sizeof(uint32_t) * prefix_width) : NULL;
    assert(!prefix_width || (targets && lowers && last_target));
    for (uint32_t i = 0; i < prefix_width; i++)
        last_target[i] = UINT32_MAX;

    uint32_t operation_count = 0;
    uint64_t step;
    for (step = 2; step / 2 < prefix_width; step <<= 1)
        for (uint64_t i = step - 1; i < prefix_width; i += step)
        {
            assert(operation_count < 2 * prefix_width);
            targets[operation_count] = (uint32_t)i;
            lowers[operation_count++] = (uint32_t)(i - step / 2);
        }
    for (step >>= 1; step >= 2; step >>= 1)
        for (uint64_t i = 3 * step / 2 - 1; i < prefix_width; i += step)
        {
            assert(operation_count < 2 * prefix_width);
            targets[operation_count] = (uint32_t)i;
            lowers[operation_count++] = (uint32_t)(i - step / 2);
        }
    for (uint32_t i = 0; i < operation_count; i++)
        last_target[targets[i]] = i;
    for (uint32_t i = 0; i < operation_count; i++)
    {
        uint32_t target = targets[i], lower = lowers[i];
        int term = sn_blast_and_lit(ctx, group_props[target], group_gens[lower]);
        if (target == lower + 1 && (last_target[lower] == UINT32_MAX || last_target[lower] < i))
            local_terms[target] = term;
        group_gens[target] = sn_blast_or_lit(ctx, group_gens[target], term);
        if (last_target[target] != i)
            group_props[target] = sn_blast_and_lit(ctx, group_props[target], group_props[lower]);
    }

    for (uint32_t i = 0; i < width; i++)
        if (i == 0)
            dst[i] = carry_in ? Mini_AigLitNot(props[i]) : props[i];
        else if (i < prefix_width && local_terms[i] >= 0)
            dst[i] = sn_blast_xor_with_and(ctx, props[i], group_gens[i - 1], local_terms[i]);
        else
            dst[i] = sn_blast_xor_lit(ctx, props[i], group_gens[i - 1]);
    free(last_target);
    free(lowers);
    free(targets);
    free(local_terms);
    free(group_gens);
    free(group_props);
    free(props);
}

static inline void sn_blast_add_inplace(sn_blast_ctx_t* ctx, int* dst, const int* add, uint32_t width, bool subtract,
                                        bool ripple)
{
    if (ripple)
        sn_blast_add_inplace_ripple(ctx, dst, add, width, subtract);
    else
        sn_blast_add_inplace_brent_kung(ctx, dst, add, width, subtract);
}

// Minimum-node comparator topology used by ABC's &gencomp. The construction computes a > b and consumes vectors in
// SN's LSB-first significance order. Signed comparison removes the sign bits, then selects b's sign when they differ.
static inline int sn_blast_gt(sn_blast_ctx_t* ctx, const int* a, const int* b, uint32_t width, bool signed_compare)
{
    assert(width > 0);
    uint32_t compare_width = width;
    int signs_differ = Mini_AigLitConst0();
    int b_sign = Mini_AigLitConst0();
    if (signed_compare)
    {
        compare_width--;
        signs_differ = sn_blast_xor_lit(ctx, a[compare_width], b[compare_width]);
        b_sign = b[compare_width];
    }

    int result = compare_width ? Mini_AigLitConst1() : Mini_AigLitConst0();
    for (uint32_t i = 0; i < compare_width; i++)
    {
        int bit_a0 = a[i], bit_b0 = b[i];
        int bit_a1 = i + 1 < compare_width ? a[i + 1] : Mini_AigLitConst0();
        int bit_b1 = i + 1 < compare_width ? b[i + 1] : Mini_AigLitConst0();
        bool odd = (i & 1) != 0;
        int term0 = i == 0
                        ? sn_blast_or_lit(ctx, odd ? bit_a0 : Mini_AigLitNot(bit_a0),
                                        odd ? Mini_AigLitNot(bit_b0) : bit_b0)
                        : sn_blast_and_lit(ctx, odd ? bit_a0 : Mini_AigLitNot(bit_a0),
                                         odd ? Mini_AigLitNot(bit_b0) : bit_b0);
        int term1 = sn_blast_and_lit(ctx, odd ? bit_a1 : Mini_AigLitNot(bit_a1),
                                     odd ? Mini_AigLitNot(bit_b1) : bit_b1);
        result = sn_blast_or_lit(ctx, Mini_AigLitNot(result), sn_blast_or_lit(ctx, term0, term1));
    }
    result = (compare_width & 1) ? Mini_AigLitNot(result) : result;
    return signed_compare ? sn_blast_mux_lit(ctx, signs_differ, b_sign, result) : result;
}

// Delay-oriented comparator. Each bit produces a greater-than generate and an equality propagate. Adjacent ranges
// are combined from least to most significant in a balanced tree: G = G_high | (E_high & G_low),
// E = E_high & E_low. Complementing both sign bits converts signed ordering into unsigned ordering.
static inline int sn_blast_gt_delay(sn_blast_ctx_t* ctx, const int* a, const int* b, uint32_t width, bool signed_compare)
{
    assert(width > 0);
    int* generates = sn_blast_alloc_bits(width);
    int* equals = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; i++)
    {
        int bit_a = signed_compare && i + 1 == width ? Mini_AigLitNot(a[i]) : a[i];
        int bit_b = signed_compare && i + 1 == width ? Mini_AigLitNot(b[i]) : b[i];
        generates[i] = sn_blast_and_lit(ctx, bit_a, Mini_AigLitNot(bit_b));
        equals[i] = Mini_AigLitNot(sn_blast_xor_lit(ctx, bit_a, bit_b));
    }
    for (uint32_t count = width; count > 1; count = (count + 1) / 2)
    {
        uint32_t output = 0;
        for (uint32_t i = 0; i < count; i += 2, output++)
        {
            if (i + 1 == count)
            {
                generates[output] = generates[i];
                equals[output] = equals[i];
                continue;
            }
            int low_generate = generates[i];
            int high_generate = generates[i + 1];
            int high_equal = equals[i + 1];
            generates[output] = sn_blast_or_lit(ctx, high_generate, sn_blast_and_lit(ctx, high_equal, low_generate));
            equals[output] = sn_blast_and_lit(ctx, high_equal, equals[i]);
        }
    }
    int result = generates[0];
    free(generates);
    free(equals);
    return result;
}

static inline int sn_blast_eq_bits(sn_blast_ctx_t* ctx, const int* a, const int* b, uint32_t width)
{
    assert(width && width <= INT_MAX);
    int* temp = sn_blast_alloc_bits(width);
    uint32_t count = 0;
    for (uint32_t i = 0; i < width; i++)
    {
        int equal;
        if (ctx->options.simple_aig)
            equal = Mini_AigLitNot(sn_blast_xor_lit(ctx, a[i], b[i]));
        else if (a[i] == Mini_AigLitConst0())
            equal = Mini_AigLitNot(b[i]);
        else if (a[i] == Mini_AigLitConst1())
            equal = b[i];
        else if (b[i] == Mini_AigLitConst0())
            equal = Mini_AigLitNot(a[i]);
        else if (b[i] == Mini_AigLitConst1())
            equal = a[i];
        else if (a[i] == b[i])
            equal = Mini_AigLitConst1();
        else if (a[i] == Mini_AigLitNot(b[i]))
            equal = Mini_AigLitConst0();
        else
            equal = Mini_AigLitNot(sn_blast_xor_lit(ctx, a[i], b[i]));
        if (equal == Mini_AigLitConst0())
        {
            free(temp);
            return Mini_AigLitConst0();
        }
        if (equal != Mini_AigLitConst1())
            temp[count++] = equal;
    }
    int result = count ? sn_blast_reduce(ctx, temp, count, false) : Mini_AigLitConst1();
    free(temp);
    return result;
}

static inline int* sn_blast_add_vectors(sn_blast_ctx_t* ctx, const int* a, const int* b, uint32_t width, bool subtract,
                                        bool ripple)
{
    int* result = sn_blast_alloc_bits(width);
    sn_blast_copy(result, a, width);
    sn_blast_add_inplace(ctx, result, b, width, subtract, ripple);
    return result;
}

static inline int* sn_blast_negate_vector(sn_blast_ctx_t* ctx, const int* value, uint32_t width, bool ripple)
{
    if (!ripple)
    {
        int* result = sn_blast_alloc_bits(width);
        for (uint32_t i = 0; i < width; i++)
            result[i] = Mini_AigLitConst0();
        sn_blast_add_inplace_brent_kung(ctx, result, value, width, true);
        return result;
    }
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; i++)
        result[i] = Mini_AigLitNot(value[i]);
    int carry = Mini_AigLitConst1();
    for (uint32_t i = 0; i < width; i++)
    {
        int old = result[i];
        result[i] = sn_blast_xor_lit(ctx, old, carry);
        carry = sn_blast_and_lit(ctx, old, carry);
    }
    return result;
}

/**Function*************************************************************

  Synopsis    [Selects a vector or packed table entry one bit at a time.]

***********************************************************************/
static inline int* sn_blast_mux_tree(sn_blast_ctx_t* ctx, const int* select, uint32_t select_width,
                                     const int* alternatives, uint32_t output_width,
                                     const sn_module_t* module, sn_obj_id_t table)
{
    assert(select_width < 31);
    uint32_t count = 1u << select_width;
    int* values = sn_blast_alloc_bits(count);
    int* result = sn_blast_alloc_bits(output_width);
    for (uint32_t bit = 0; bit < output_width; bit++)
    {
        for (uint32_t i = 0; i < count; i++)
        {
            uint32_t index = i * output_width + bit;
            values[i] = alternatives ? alternatives[index] : sn_const_bit(module, table, index);
        }
        for (uint32_t stage = 0; stage < select_width; stage++)
            for (uint32_t i = 0; i < (count >> (stage + 1)); i++)
                values[i] = alternatives || ctx->options.simple_aig
                    ? sn_blast_mux_lit(ctx, select[stage], values[2 * i + 1], values[2 * i])
                    : sn_blast_mux_simplified(ctx, select[stage], values[2 * i + 1], values[2 * i]);
        result[bit] = values[0];
    }
    free(values);
    return result;
}

typedef struct sn_blast_column_t
{
    int* values;
    uint32_t* levels;
    uint32_t size;
    uint32_t cap;
} sn_blast_column_t;

static inline void sn_blast_column_push(sn_blast_column_t* column, int literal, uint32_t level)
{
    if (column->size == column->cap)
    {
        column->cap = column->cap ? 2 * column->cap : 8;
        column->values = (int*)realloc(column->values, sizeof(int) * column->cap);
        column->levels = (uint32_t*)realloc(column->levels, sizeof(uint32_t) * column->cap);
        assert(column->values);
        assert(column->levels);
    }
    uint32_t i = column->size++;
    while (i && column->levels[i - 1] < level)
    {
        column->values[i] = column->values[i - 1];
        column->levels[i] = column->levels[i - 1];
        i--;
    }
    column->values[i] = literal;
    column->levels[i] = level;
}

static inline sn_blast_column_t* sn_blast_columns_alloc(uint32_t count, uint32_t cap)
{
    sn_blast_column_t* columns = (sn_blast_column_t*)calloc(count, sizeof(*columns));
    assert(columns);
    for (uint32_t i = 0; i < count; i++)
    {
        columns[i].cap = cap;
        columns[i].values = (int*)malloc(sizeof(int) * cap);
        columns[i].levels = (uint32_t*)malloc(sizeof(uint32_t) * cap);
        assert(columns[i].values);
        assert(columns[i].levels);
    }
    return columns;
}

static inline void sn_blast_columns_free(sn_blast_column_t* columns, uint32_t count)
{
    for (uint32_t i = 0; i < count; i++)
    {
        free(columns[i].values);
        free(columns[i].levels);
    }
    free(columns);
}

// Arrival-driven multiplier recipes ported from WLC commit 2168bb1a0959.
// Booth recoding and folded correction follow Yeh and Jen (IEEE TC, July 2000).
// The profile adder adapts their MLCSMA to AIG delays; it is not a cell-level transcription.
// The scheduler needs a local arrival for each AND even if the global hash
// reuses an older node. Give it local literals above all operand IDs and
// record the actual AIG literal and delay together. No product is replayed.
typedef struct sn_blast_mul_node_t
{
    int lit, level;
} sn_blast_mul_node_t;

typedef struct sn_blast_mul_timing_t
{
    sn_blast_ctx_t* ctx;
    int base;
    sn_vec_t nodes;
} sn_blast_mul_timing_t;

/**Function*************************************************************

  Synopsis    [Returns the later of two local arrivals.]

***********************************************************************/
static inline int sn_blast_mul_max(int a, int b)
{
    return a > b ? a : b;
}

static inline void sn_blast_mul_start(sn_blast_mul_timing_t* timing, sn_blast_ctx_t* ctx,
                                      const int* a, uint32_t wa, const int* b, uint32_t wb)
{
    timing->ctx = ctx;
    timing->base = 1;
    for (uint32_t i = 0; i < wa; i++)
        timing->base = sn_blast_mul_max(timing->base, (a[i] >> 1) + 1);
    for (uint32_t i = 0; i < wb; i++)
        timing->base = sn_blast_mul_max(timing->base, (b[i] >> 1) + 1);
    sn_vec_init(&timing->nodes);
}

static inline int sn_blast_mul_level(const sn_blast_mul_timing_t* timing, int lit)
{
    int index = (lit >> 1) - timing->base;
    return index < 0 ? 0 : sn_vec_at(sn_blast_mul_node_t, &timing->nodes, index).level;
}

static inline int sn_blast_mul_lit(const sn_blast_mul_timing_t* timing, int lit)
{
    int index = (lit >> 1) - timing->base;
    return index < 0 ? lit : sn_vec_at(sn_blast_mul_node_t, &timing->nodes, index).lit ^ (lit & 1);
}

static inline int sn_blast_mul_and(sn_blast_mul_timing_t* timing, int a, int b)
{
    sn_blast_ctx_t* ctx = timing->ctx;
    // Only simplifications visible to the local scheduler can remove a level.
    if (!ctx->options.simple_aig)
    {
        int trivial = sn_blast_and_trivial(a, b);
        if (trivial >= 0) return trivial;
    }
    int lit = sn_blast_and_lit(ctx, sn_blast_mul_lit(timing, a), sn_blast_mul_lit(timing, b));
    if (ctx->failed && *ctx->failed) return 0;
    int level = 1 + sn_blast_mul_max(sn_blast_mul_level(timing, a), sn_blast_mul_level(timing, b));
    // Sharing can leave more local timing entries than global AIG nodes.
    if (ctx->hash && timing->nodes.size > (size_t)(INT_MAX / 2 - timing->base))
    {
        fprintf(stderr, "SN blast: multiplier exceeds the local literal limit.\n");
        ctx->hash->failed = true;
        return 0;
    }
    int id = timing->base + (int)timing->nodes.size;
    sn_blast_mul_node_t* node = sn_vec_push(sn_blast_mul_node_t, &timing->nodes);
    node->lit = lit;
    node->level = level;
    return 2 * id;
}

/**Function*************************************************************

  Synopsis    [Builds a multiplier OR.]

***********************************************************************/
static inline int sn_blast_mul_or(sn_blast_mul_timing_t * timing, int a, int b)
{
    return sn_blast_mul_and(timing, a ^ 1, b ^ 1) ^ 1;
}

static inline int sn_blast_mul_mux(sn_blast_mul_timing_t* timing, int c, int a, int b)
{
    int one, zero;
    if (timing->ctx->options.simple_aig)
    {
        one = sn_blast_mul_and(timing, c, a);
        zero = sn_blast_mul_and(timing, c ^ 1, b);
    }
    else
    {
        if (a == b) return a;
        zero = sn_blast_mul_and(timing, c ^ 1, b);
        one = sn_blast_mul_and(timing, c, a);
    }
    return sn_blast_mul_or(timing, zero, one);
}

static inline int sn_blast_mul_xor(sn_blast_mul_timing_t* timing, int a, int b)
{
    return sn_blast_mul_mux(timing, a, b ^ 1, b);
}

/**Function*************************************************************

  Synopsis    [Returns the arrival of a generate/propagate pair.]

***********************************************************************/
static inline int sn_blast_mul_time(sn_blast_mul_timing_t * timing, int g, int p)
{
    int lg = sn_blast_mul_level(timing, g);
    int lp = sn_blast_mul_level(timing, p);
    return sn_blast_mul_max(lg, lp);
}

/**Function*************************************************************

  Synopsis    [Merges adjacent generate/propagate prefixes.]

***********************************************************************/
static inline void sn_blast_mul_merge(sn_blast_mul_timing_t * timing, int gh, int ph, int gl, int pl, int * g, int * p)
{
    *g = sn_blast_mul_or(timing, gh, sn_blast_mul_and(timing, ph, gl));
    *p = sn_blast_mul_and(timing, ph, pl);
}

/**Function*************************************************************

  Synopsis    [Builds WLC's seven-node full adder with optional constant propagation.]

***********************************************************************/
static inline void sn_blast_mul_full_adder(sn_blast_mul_timing_t * timing, int a, int b, int c, int * carry, int * sum)
{
    int complement = a == 1 || b == 1 || c == 1;
    int ab, neither, x, cx, ncx;
    if (complement) { a ^= 1; b ^= 1; c ^= 1; }
    ab = sn_blast_mul_and(timing, a, b);
    neither = sn_blast_mul_and(timing, a ^ 1, b ^ 1);
    x = sn_blast_mul_and(timing, ab ^ 1, neither ^ 1);
    cx = sn_blast_mul_and(timing, c, x);
    ncx = sn_blast_mul_and(timing, c ^ 1, x ^ 1);
    *sum = sn_blast_mul_and(timing, cx ^ 1, ncx ^ 1) ^ complement;
    *carry = sn_blast_mul_or(timing, ab, cx) ^ complement;
}

/**Function*************************************************************

  Synopsis    [Final adder driven by the arrival profile of its inputs.]

  Description [Processes the bits from LSB to MSB. A stack of prefix levels
  is maintained. Level 0 holds the real carries. When the running prefix of
  the top level arrives later than the next input bit by more than Slack
  levels, a new level is opened for that bit and grows on its own (serially
  while its inputs keep up, recursively otherwise). A level is closed into
  the level below when it has caught up with it, or when closing it cannot
  delay anything because the level below is itself waiting for an even
  later level. Closing merges every prefix of the level with the prefix
  of the level below (conditional carries). When a level closes into
  level 0 and the incoming carry is the critical signal, the sums are
  produced by selecting between precomputed conditional sums (conditional
  sum), which costs one mux instead of a carry merge and an XOR.
  The result is returned in pAdd0. Levels are measured by sn_blast_mul_level.
  This is an adaptation of the MLCSMA of Yeh and Jen to the AIG cost model,
  not the algorithm itself. The differences are: (a) blocks are represented
  by generate/propagate prefixes merged with the usual rules G | P & G' and
  P & P' instead of the paper's conditional-carry cells; (b) a new level
  starts with a single bit instead of a two-bit conditional-carry adder;
  (c) the decisions to open and close levels use the AIG arrival times and
  the Slack rule above instead of the paper's cell-delay rules; (d) the
  conditional sums may be used wherever a level closes into the real
  carries, not only in the most significant block.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline void sn_blast_mul_add_profile( sn_blast_mul_timing_t * pTim, int * pAdd0, int * pAdd1, int nBits, int Slack, int fCondSum )
{
    sn_vec_t * vGs = (sn_vec_t *)calloc(nBits, sizeof(sn_vec_t));
    sn_vec_t * vPs = (sn_vec_t *)calloc(nBits, sizeof(sn_vec_t));
    sn_vec_t Start, * vStart = &Start, * vG, * vP;
    int * pG = sn_blast_alloc_bits(nBits);
    int * pP = sn_blast_alloc_bits(nBits);
    int * pC = sn_blast_alloc_bits(nBits + 1);
    int * pS = sn_blast_alloc_bits(nBits);
    int b, k, n, Tb, Tacc, iTop;
    assert(vGs && vPs);
    sn_vec_init(vStart);
    for ( b = 0; b < nBits; b++ )
    {
        pG[b] = sn_blast_mul_and( pTim, pAdd0[b], pAdd1[b] );
        pP[b] = sn_blast_mul_xor( pTim, pAdd0[b], pAdd1[b] );
        pC[b] = pS[b] = -1;
    }
    pC[0] = 0; pC[nBits] = -1;
    // level 0: the entries are the carries into bits 1, 2, ...
    *sn_vec_push(int, vStart) = 0;
    vG = (vGs + vStart->size - 1); vG->size = 0;
    vP = (vPs + vStart->size - 1); vP->size = 0;
    for ( b = 0; b < nBits; b++ )
    {
        iTop = (int)vStart->size - 1;
        vG   = vGs + (iTop);
        vP   = vPs + (iTop);
        Tb   = sn_blast_mul_level( pTim, pP[b] );
        Tacc = (int)vG->size ? sn_blast_mul_time( pTim, sn_vec_at(int, vG, vG->size - 1), sn_vec_at(int, vP, vP->size - 1) ) : 0;
        if ( Tacc > Tb + Slack )
        {
            // the running prefix is late: open a new level starting with this bit
            *sn_vec_push(int, vStart) = b;
            vG = (vGs + vStart->size - 1); vG->size = 0; *sn_vec_push(int, vG) = pG[b];
            vP = (vPs + vStart->size - 1); vP->size = 0; *sn_vec_push(int, vP) = pP[b];
        }
        else if ( iTop == 0 )
        {
            // ripple into the real carry
            int c = (int)vG->size ? sn_vec_at(int, vG, vG->size - 1) : 0;
            pC[b+1] = sn_blast_mul_or( pTim, pG[b], sn_blast_mul_and(pTim, pP[b], c) );
            *sn_vec_push(int, vG) = pC[b+1];
            *sn_vec_push(int, vP) = 0;
        }
        else
        {
            // ripple into the relative prefix of the top level
            int G, P;
            sn_blast_mul_merge( pTim, pG[b], pP[b], sn_vec_at(int, vG, vG->size - 1), sn_vec_at(int, vP, vP->size - 1), &G, &P );
            *sn_vec_push(int, vG) = G;
            *sn_vec_push(int, vP) = P;
        }
        // close the levels that are ready
        while ( (n = (int)vStart->size) > 1 )
        {
            sn_vec_t * vGh = vGs + n-1, * vPh = vPs + n-1;
            sn_vec_t * vGl = vGs + n-2, * vPl = vPs + n-2;
            int Start  = sn_vec_at(int, vStart, n-1);
            int Thi    = sn_blast_mul_time( pTim, sn_vec_at(int, vGh, vGh->size - 1), sn_vec_at(int, vPh, vPh->size - 1) );
            int Tlo    = (int)vGl->size ? sn_blast_mul_time( pTim, sn_vec_at(int, vGl, vGl->size - 1), sn_vec_at(int, vPl, vPl->size - 1) ) : 0;
            int fClose = (b == nBits - 1) || (Thi >= Tlo);
            if ( !fClose && n > 2 )
            {
                sn_vec_t * vGll = vGs + n-3, * vPll = vPs + n-3;
                int Tll = (int)vGll->size ? sn_blast_mul_time( pTim, sn_vec_at(int, vGll, vGll->size - 1), sn_vec_at(int, vPll, vPll->size - 1) ) : 0;
                fClose  = sn_blast_mul_max(Thi, Tlo) + 2 <= Tll;
            }
            if ( !fClose )
                break;
            if ( n == 2 )
            {
                // closing into level 0: the entries become real carries
                int c  = (int)vGl->size ? sn_vec_at(int, vGl, vGl->size - 1) : 0;
                int Tc = sn_blast_mul_level( pTim, c );
                for ( k = 0; k < (int)vGh->size; k++ )
                {
                    int Gk = sn_vec_at(int, vGh, k), Pk = sn_vec_at(int, vPh, k), j = Start + k + 1; // j is the bit receiving the carry
                    int TG = sn_blast_mul_level( pTim, Gk ), TP = sn_blast_mul_level( pTim, Pk );
                    int Carry = -1, fMux = 0;
                    if ( j < nBits )
                    {
                        int Tp     = sn_blast_mul_level( pTim, pP[j] );
                        int TCarry = sn_blast_mul_max( sn_blast_mul_max(TP, Tc) + 1, TG ) + 1;
                        int TSum   = sn_blast_mul_max( TCarry, Tp ) + 2;
                        int TSum0  = sn_blast_mul_max( Tp, TG ) + 2;
                        int TSum1  = sn_blast_mul_max( Tp, sn_blast_mul_max(TG, TP) + 1 ) + 2;
                        int TMux   = sn_blast_mul_max( Tc, sn_blast_mul_max(TSum0, TSum1) ) + 2;
                        fMux = fCondSum && TMux < TSum;
                        if ( fMux )
                        {
                            int Sum0 = sn_blast_mul_xor( pTim, pP[j], Gk );
                            int Sum1 = sn_blast_mul_xor( pTim, pP[j], sn_blast_mul_or(pTim, Gk, Pk) );
                            pS[j] = sn_blast_mul_mux( pTim, c, Sum1, Sum0 );
                        }
                    }
                    if ( !fMux || k == (int)vGh->size - 1 )
                        Carry = sn_blast_mul_or( pTim, Gk, sn_blast_mul_and(pTim, Pk, c) );
                    pC[j] = Carry;
                    *sn_vec_push(int, vGl) = Carry == -1 ? 0 : Carry;
                    *sn_vec_push(int, vPl) = 0;
                }
            }
            else
            {
                int Glo = sn_vec_at(int, vGl, vGl->size - 1), Plo = sn_vec_at(int, vPl, vPl->size - 1);
                for ( k = 0; k < (int)vGh->size; k++ )
                {
                    int G, P;
                    sn_blast_mul_merge( pTim, sn_vec_at(int, vGh, k), sn_vec_at(int, vPh, k), Glo, Plo, &G, &P );
                    *sn_vec_push(int, vGl) = G;
                    *sn_vec_push(int, vPl) = P;
                }
            }
            vStart->size = (n-1);
        }
    }
    assert( (int)vStart->size == 1 );
    for ( b = 0; b < nBits; b++ )
    {
        if ( pS[b] == -1 )
        {
            assert( pC[b] != -1 );
            pS[b] = sn_blast_mul_xor( pTim, pP[b], pC[b] );
        }
        pAdd0[b] = pS[b];
    }
    for ( b = 0; b < nBits; ++b )
    {
        sn_vec_destroy(vGs + b);
        sn_vec_destroy(vPs + b);
    }
    free(vGs); free(vPs);
    sn_vec_destroy(vStart);
    free(pG);
    free(pP);
    free(pC);
    free(pS);
}

/**Function*************************************************************

  Synopsis    [Inserts a useful partial product with its actual local AIG arrival.]

***********************************************************************/
static inline void sn_blast_mul_push(sn_blast_mul_timing_t * timing,
                                    sn_blast_column_t * columns, uint32_t width, uint32_t col, int literal)
{
    if (literal && col < width)
        sn_blast_column_push(columns + col, literal, (uint32_t)sn_blast_mul_level(timing, literal));
}

/**Function*************************************************************

  Synopsis    [Compresses earliest arrivals, leaving a late third bit for the profile adder.]

***********************************************************************/
static inline int * sn_blast_reduce_columns(sn_blast_mul_timing_t * timing,
                                             sn_blast_column_t * columns, uint32_t width, bool ripple)
{
    int * row0 = sn_blast_alloc_bits(width), * row1 = sn_blast_alloc_bits(width);
    uint32_t i;
    for (i = 0; i < width; ++i)
    {
        sn_blast_column_t * column = columns + i;
        while (column->size >= 3)
        {
            int a = column->values[--column->size];
            int b = column->values[--column->size];
            int sum, carry;
            // Same six-level threshold as WLC: prevent a late bit from rippling diagonally.
            if (!ripple && column->size == 1 &&
                column->levels[0] >= (uint32_t)sn_blast_mul_level(timing, b) + 6)
            {
                sum = sn_blast_mul_xor(timing, a, b);
                carry = sn_blast_mul_and(timing, a, b);
            }
            else
            {
                int c = column->values[--column->size];
                sn_blast_mul_full_adder(timing, a, b, c, &carry, &sum);
            }
            sn_blast_mul_push(timing, columns, width, i, sum);
            sn_blast_mul_push(timing, columns, width, i + 1, carry);
        }
        row0[i] = column->size ? column->values[0] : 0;
        row1[i] = column->size > 1 ? column->values[1] : 0;
    }
    if (ripple)
    {
        int carry = 0;
        for (i = 0; i < width; ++i)
            sn_blast_mul_full_adder(timing, row0[i], row1[i], carry, &carry, row0 + i);
    }
    else
        sn_blast_mul_add_profile(timing, row0, row1, (int)width, 1, 1);
    free(row1);
    return row0;
}

/**Function*************************************************************

  Synopsis    [Builds arrival-driven unsigned or signed Baugh-Wooley partial products.]

***********************************************************************/
static inline int * sn_blast_mul_baugh_wooley(sn_blast_ctx_t * ctx, const int * a, bool a_signed, uint32_t a_width,
                                              const int * b, bool b_signed, uint32_t b_width, uint32_t result_width,
                                              bool ripple)
{
    bool signed_matrix = a_signed && b_signed;
    uint32_t product_width = a_width + b_width;
    uint32_t width = result_width < product_width ? result_width : product_width;
    sn_blast_mul_timing_t timing;
    sn_blast_column_t * columns = sn_blast_columns_alloc(width, 8);
    int * product, * result = sn_blast_alloc_bits(result_width);
    uint32_t i, j;
    sn_blast_mul_start(&timing, ctx, a, a_width, b, b_width);
    for (i = 0; i < a_width && i < width; ++i)
        for (j = 0; j < b_width && j < width - i; ++j)
        {
            int complement = signed_matrix && ((i + 1 == a_width) != (j + 1 == b_width));
            int bit = sn_blast_mul_and(&timing, a[i], b[j]) ^ complement;
            sn_blast_mul_push(&timing, columns, width, i + j, bit);
        }
    if (signed_matrix)
    {
        sn_blast_mul_push(&timing, columns, width, a_width - 1, 1);
        sn_blast_mul_push(&timing, columns, width, b_width - 1, 1);
        sn_blast_mul_push(&timing, columns, width, product_width - 1, 1);
    }
    product = sn_blast_reduce_columns(&timing, columns, width, ripple);
    for (i = 0; i < result_width; ++i)
        result[i] = sn_blast_mul_lit(&timing, i < width ? product[i] : (signed_matrix ? product[width - 1] : 0));
    free(product); sn_vec_destroy(&timing.nodes); sn_blast_columns_free(columns, width);
    return result;
}

/**Function*************************************************************

  Synopsis    [Builds Yeh-Jen Booth rows with folded LSB correction and arrival-driven addition.]

***********************************************************************/
static inline int * sn_blast_mul_booth(sn_blast_ctx_t * ctx, const int * a, bool a_signed, uint32_t a_width,
                                       const int * b, bool b_signed, uint32_t b_width, uint32_t result_width,
                                       bool ripple)
{
    bool signed_matrix = a_signed && b_signed;
    uint32_t product_width = a_width + b_width;
    uint32_t width = result_width < product_width ? result_width : product_width;
    sn_blast_mul_timing_t timing;
    sn_blast_column_t * columns = sn_blast_columns_alloc(width, 8);
    int * extended = sn_blast_alloc_bits(b_width + 4), * negated = sn_blast_alloc_bits(a_width + 2);
    int * product, * result = sn_blast_alloc_bits(result_width);
    int fill_a = signed_matrix ? a[a_width - 1] : 0, fill_b = signed_matrix ? b[b_width - 1] : 0;
    uint32_t size = 0, i, k;
    sn_blast_mul_start(&timing, ctx, a, a_width, b, b_width);
    extended[size++] = 0;
    for (i = 0; i < b_width; ++i) extended[size++] = b[i];
    if (!signed_matrix) { extended[size++] = fill_b; extended[size++] = fill_b; }
    if (!(size & 1)) extended[size++] = fill_b;
    for (k = 0; k + 2 < size && k < width; k += 2)
    {
        int qm = extended[k], q = extended[k + 1], neg = extended[k + 2];
        int one = sn_blast_mul_xor(&timing, q, qm);
        int two = sn_blast_mul_and(&timing, sn_blast_mul_xor(&timing, neg, q), one ^ 1);
        int negc = sn_blast_mul_and(&timing, neg, sn_blast_mul_and(&timing, q, qm) ^ 1);
        int lsb = sn_blast_mul_and(&timing, one, a[0]);
        int cin = sn_blast_mul_or(&timing, sn_blast_mul_and(&timing, neg, sn_blast_mul_and(&timing, q ^ 1, qm ^ 1)),
                                      sn_blast_mul_and(&timing, one, sn_blast_mul_and(&timing, neg, a[0] ^ 1)));
        int pp = 0, sign;
        negated[0] = neg;
        for (i = 0; i <= a_width; ++i)
            negated[i + 1] = sn_blast_mul_xor(&timing, i == a_width ? fill_a : a[i], neg);
        for (i = 0; i <= a_width; ++i)
        {
            pp = sn_blast_mul_or(&timing, sn_blast_mul_and(&timing, one, negated[i + 1]),
                                      sn_blast_mul_and(&timing, two, negated[i]));
            if (i && !(signed_matrix && i == a_width))
                sn_blast_mul_push(&timing, columns, width, k + i, pp);
        }
        sn_blast_mul_push(&timing, columns, width, k, lsb);
        sn_blast_mul_push(&timing, columns, width, k + 1, cin);
        if (signed_matrix) --i;
        sign = signed_matrix ? pp : negc;
        if (k == 0)
        {
            sn_blast_mul_push(&timing, columns, width, k + i, sign);
            sn_blast_mul_push(&timing, columns, width, k + i + 1, sign);
            sn_blast_mul_push(&timing, columns, width, k + i + 2, sign ^ 1);
        }
        else
        {
            sn_blast_mul_push(&timing, columns, width, k + i, sign ^ 1);
            sn_blast_mul_push(&timing, columns, width, k + i + 1, 1);
        }
    }
    product = sn_blast_reduce_columns(&timing, columns, width, ripple);
    for (i = 0; i < result_width; ++i)
        result[i] = sn_blast_mul_lit(&timing, i < width ? product[i] : (signed_matrix ? product[width - 1] : 0));
    free(extended); free(negated); free(product);
    sn_vec_destroy(&timing.nodes); sn_blast_columns_free(columns, width);
    return result;
}

/**Function*************************************************************

  Synopsis    [Translates an appended literal while preserving its phase.]

***********************************************************************/
static inline int sn_blast_remap(const int* map, int first, int lit)
{
    return (lit >> 1) < first ? lit : map[(lit >> 1) - first] ^ (lit & 1);
}

/**Function*************************************************************

  Synopsis    [Hashes a reference implementation in place and remaps its outputs.]

  Description [Each appended node emits at most one AND, so the write cursor
               never passes the next unread node. Remap every output before
               returning to the caller.]

***********************************************************************/
static inline void sn_blast_import(Mini_Aig_t* aig, int first, int* out, uint32_t width, sn_vec_t* scratch,
                                    int (*make_and)(void*, int, int), void* context)
{
    int end = Mini_AigNodeNum(aig);
    if (first == end) return;
    sn_vec_resize(int, scratch, end - first);
    int* map = sn_vec_data(int, scratch);
    aig->nSize = 2 * first;
    for (int i = first; i < end; ++i)
    {
        int a = sn_blast_remap(map, first, aig->pArray[2 * i]);
        int b = sn_blast_remap(map, first, aig->pArray[2 * i + 1]);
        map[i - first] = make_and(context, a, b);
    }
    for (uint32_t i = 0; i < width; ++i)
        out[i] = sn_blast_remap(map, first, out[i]);
}

static inline int* sn_blast_product(sn_blast_ctx_t* ctx, const int* a, bool a_signed, uint32_t wa,
                                    const int* b, bool b_signed, uint32_t wb, uint32_t width,
                                    sn_blast_mul_mode_t mode, bool ripple)
{
    return mode == SN_BLAST_MUL_BOOTH
               ? sn_blast_mul_booth(ctx, a, a_signed, wa, b, b_signed, wb, width, ripple)
               : sn_blast_mul_baugh_wooley(ctx, a, a_signed, wa, b, b_signed, wb, width, ripple);
}

// Return width for zero, a nonconstant, or a constant with more than one set bit.
// Inspect the extended literals so constants propagated through instances count too.
static inline uint32_t sn_blast_power_of_two(const int* bits, uint32_t width)
{
    uint32_t shift = width;
    for (uint32_t i = 0; i < width; i++)
        if (bits[i])
        {
            if (bits[i] != 1 || shift != width) return width;
            shift = i;
        }
    return shift;
}

#include "snBlastConst.h"

static inline int* sn_blast_div_vectors(sn_blast_ctx_t* ctx, const int* dividend, const int* divisor, uint32_t width,
                                        bool signed_operands, bool remainder_result, bool ripple,
                                        bool delay_comparators)
{
    // Preserve the full divider when requesting the raw -n circuit.
    if (!ctx->options.simple_aig)
    {
        uint32_t shift = sn_blast_div_shift(divisor, width, signed_operands);
        if (shift < width)
        {
            if (signed_operands)
                return sn_blast_signed_shift_div(ctx, dividend, width, shift, divisor[width-1] != 0, remainder_result);
            int* result = sn_blast_alloc_bits(width);
            uint32_t count = remainder_result ? shift : width - shift;
            sn_blast_copy(result, dividend + (remainder_result ? 0 : shift), count);
            memset(result + count, 0, sizeof(int) * (width - count));
            return result;
        }
    }
    int* a = sn_blast_alloc_bits(width);
    int* b = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; i++)
    {
        a[i] = dividend[i];
        b[i] = divisor[i];
    }
    int sign_a = signed_operands ? a[width - 1] : 0;
    int sign_b = signed_operands ? b[width - 1] : 0;
    if (signed_operands)
    {
        int* neg_a = sn_blast_negate_vector(ctx, a, width, ripple);
        int* neg_b = sn_blast_negate_vector(ctx, b, width, ripple);
        for (uint32_t i = 0; i < width; i++)
        {
            a[i] = sn_blast_mux_lit(ctx, sign_a, neg_a[i], a[i]);
            b[i] = sn_blast_mux_lit(ctx, sign_b, neg_b[i], b[i]);
        }
        free(neg_a);
        free(neg_b);
    }
    int* rem = sn_blast_alloc_bits(width + 1);
    int* div = sn_blast_alloc_bits(width + 1);
    int* quotient = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i <= width; i++)
    {
        rem[i] = 0;
        div[i] = i < width ? b[i] : 0;
    }
    for (uint32_t i = 0; i < width; i++)
        quotient[i] = 0;
    int divisor_zero = Mini_AigLitNot(sn_blast_or(ctx, b, width));
    for (uint32_t i = width; i-- > 0;)
    {
        int* shifted = sn_blast_alloc_bits(width + 1);
        shifted[0] = a[i];
        for (uint32_t k = 1; k <= width; k++)
            shifted[k] = rem[k - 1];
        int less = delay_comparators ? sn_blast_gt_delay(ctx, div, shifted, width + 1, false)
                                     : sn_blast_gt(ctx, div, shifted, width + 1, false);
        int ge = Mini_AigLitNot(less);
        int* difference = sn_blast_alloc_bits(width + 1);
        sn_blast_copy(difference, shifted, width + 1);
        sn_blast_add_inplace(ctx, difference, div, width + 1, true, ripple);
        for (uint32_t k = 0; k <= width; k++)
            rem[k] = sn_blast_mux_lit(ctx, ge, difference[k], shifted[k]);
        quotient[i] = sn_blast_mux_lit(ctx, divisor_zero, Mini_AigLitConst1(), ge);
        free(shifted);
        free(difference);
    }
    int* result = sn_blast_alloc_bits(width);
    if (remainder_result)
        for (uint32_t i = 0; i < width; i++)
            result[i] = sn_blast_mux_lit(ctx, divisor_zero, dividend[i], rem[i]);
    else
        for (uint32_t i = 0; i < width; i++)
            result[i] = quotient[i];
    if (signed_operands)
    {
        int result_sign = remainder_result ? sign_a : sn_blast_xor_lit(ctx, sign_a, sign_b);
        result_sign = sn_blast_mux_lit(ctx, divisor_zero, Mini_AigLitConst0(), result_sign);
        int* neg_result = sn_blast_negate_vector(ctx, result, width, ripple);
        for (uint32_t i = 0; i < width; i++)
            result[i] = sn_blast_mux_lit(ctx, result_sign, neg_result[i], result[i]);
        free(neg_result);
    }
    free(a);
    free(b);
    free(rem);
    free(div);
    free(quotient);
    return result;
}

static inline int* sn_blast_power(sn_blast_ctx_t* ctx, const int* base, uint32_t base_width, bool base_signed,
                                  const int* exponent, uint32_t exponent_width, bool exponent_signed,
                                  uint32_t result_width, sn_blast_mul_mode_t mode, bool ripple)
{
    int* result = sn_blast_alloc_bits(result_width);
    int* power = sn_blast_alloc_bits(result_width);
    for (uint32_t i = 0; i < result_width; i++)
    {
        result[i] = i == 0 ? Mini_AigLitConst1() : Mini_AigLitConst0();
        power[i] = i < base_width ? base[i]
                                  : (base_signed ? base[base_width - 1] : Mini_AigLitConst0());
    }
    for (uint32_t i = 0; i < exponent_width; i++)
    {
        int* selected = sn_blast_product(ctx, result, base_signed, result_width, power, base_signed,
                                         result_width, result_width, mode, ripple);
        for (uint32_t bit = 0; bit < result_width; bit++)
            result[bit] = sn_blast_mux_lit(ctx, exponent[i], selected[bit], result[bit]);
        free(selected);
        if (i + 1 < exponent_width)
        {
            int* squared = sn_blast_product(ctx, power, base_signed, result_width, power, base_signed,
                                            result_width, result_width, mode, ripple);
            free(power);
            power = squared;
        }
    }
    if (exponent_signed)
    {
        int is_zero = Mini_AigLitConst1();
        int is_one = Mini_AigLitConst1();
        int is_minus_one = Mini_AigLitConst1();
        for (uint32_t i = 0; i < base_width; i++)
        {
            is_zero = sn_blast_and_lit(ctx, is_zero, Mini_AigLitNot(base[i]));
            is_one = sn_blast_and_lit(ctx, is_one, i == 0 ? base[i] : Mini_AigLitNot(base[i]));
            if (base_signed)
                is_minus_one = sn_blast_and_lit(ctx, is_minus_one, base[i]);
        }
        int unit = sn_blast_or_lit(ctx, is_zero, is_one);
        if (base_signed)
            unit = sn_blast_or_lit(ctx, unit, is_minus_one);
        int force_zero = sn_blast_and_lit(ctx, exponent[exponent_width - 1], Mini_AigLitNot(unit));
        for (uint32_t i = 0; i < result_width; i++)
            result[i] = sn_blast_and_lit(ctx, result[i], Mini_AigLitNot(force_zero));
    }
    free(power);
    return result;
}

static inline const sn_shift_use_t* sn_blast_shift_use(sn_blast_ctx_t* ctx, sn_obj_id_t object)
{
    if (!ctx->shift_slot) return NULL;
    if (!*ctx->shift_slot)
    {
        *ctx->shift_slot = sn_shift_uses(ctx->module);
        if (!*ctx->shift_slot) { *ctx->failed = true; return NULL; }
    }
    const sn_shift_use_t* use = &(*ctx->shift_slot)[object];
    return use->tracked ? use : NULL;
}

/**Function*************************************************************

  Synopsis    [Builds just the mux cones of the selected shift result bits.]

  Description [Trace demand backwards through the barrel stages, pruning
               impossible branches when an amount bit is constant. Evaluate
               forwards in place in the direction that preserves both sources.
               Large amounts select the original sign or zero fill.]

***********************************************************************/
static inline int* sn_blast_shift_selected(sn_blast_ctx_t* ctx, const sn_shift_use_t* use,
    uint32_t width, uint32_t work, int* current, const int* amount, uint32_t stages,
    bool left, int fill, int overshift)
{
    size_t words = sn_const_word_count(work);
    if (words > SIZE_MAX / sizeof(uint32_t) / (stages + 1)) return NULL;
    uint32_t* masks = (uint32_t*)calloc(words * (stages + 1), sizeof(*masks));
    if (!masks) return NULL;
    for (uint32_t bit = 0; bit < width; ++bit)
        if (sn_shift_bit_used(use,width,bit))
            masks[words * stages + bit / 32] |= UINT32_C(1) << (bit % 32);
    for (uint32_t stage = stages; stage-- > 0;)
    {
        uint32_t* mask = masks + words * stage;
        uint32_t distance = UINT32_C(1) << stage;
        for (uint32_t bit = 0; bit < work; ++bit)
        {
            if (!((mask[words + bit / 32] >> (bit % 32)) & 1)) continue;
            if (amount[stage] != 1) mask[bit / 32] |= UINT32_C(1) << (bit % 32);
            uint32_t source = left ? bit - distance : bit + distance;
            if (amount[stage] && source < work) mask[source / 32] |= UINT32_C(1) << (source % 32);
        }
    }
    for (uint32_t stage = 0; stage < stages && overshift != 1; ++stage)
    {
        const uint32_t* mask = masks + words * (stage + 1);
        uint32_t distance = UINT32_C(1) << stage;
        if (!amount[stage]) continue;
        for (uint32_t i = 0; i < work; ++i)
        {
            uint32_t bit = left ? work - 1 - i : i;
            if (!((mask[bit / 32] >> (bit % 32)) & 1)) continue;
            uint32_t source = left ? bit - distance : bit + distance;
            int value = source < work ? current[source] : fill;
            current[bit] = sn_blast_mux_lit(ctx, amount[stage], value, current[bit]);
        }
    }
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t bit = 0; bit < width; ++bit)
        result[bit] = sn_shift_bit_used(use,width,bit) ? sn_blast_mux_lit(ctx,overshift,fill,current[bit]) : 0;
    free(masks);
    return result;
}

static inline int* sn_blast_shift(sn_blast_ctx_t* ctx, sn_obj_id_t object, bool left, bool arithmetic,
                                  bool specialize)
{
    const sn_module_t* m = ctx->module;
    sn_obj_id_t value_id = sn_obj_fanin(m, object, 0);
    sn_obj_id_t amount_id = sn_obj_fanin(m, object, 1);
    uint32_t width = sn_obj_width(m, object);
    uint32_t value_width = sn_obj_width(m, value_id);
    uint32_t amount_width = sn_obj_width(m, amount_id);
    uint32_t work_width = width > value_width ? width : value_width;
    const int* data = sn_blast_eval(ctx, value_id);
    const int* amount = sn_blast_eval(ctx, amount_id);
    int extension = sn_obj_is_signed(m, value_id) ? data[value_width - 1] : 0;
    int fill = arithmetic && !left ? extension : 0;
    uint8_t* result_code = ctx->options.shift_results ? ctx->options.shift_results + object : NULL;
    if (!ctx->options.simple_aig)
    {
        uint32_t distance = sn_blast_shift_distance(amount, amount_width, work_width);
        if (distance != UINT32_MAX)
        {
            if (result_code) *result_code = SN_SHIFT_FIXED;
            int* result = sn_blast_alloc_bits(width);
            for (uint32_t i = 0; i < width; ++i)
            {
                uint32_t src = left ? i - distance : i + distance;
                result[i] = src < value_width ? data[src] : src < work_width ? extension : fill;
            }
            return result;
        }
    }
    int* current = sn_blast_alloc_bits(work_width);
    sn_blast_copy(current, data, value_width);
    for (uint32_t i = value_width; i < work_width; ++i) current[i] = extension;
    uint32_t useful_stages = 0;
    // SN widths are capped below 2^31, so this unsigned shift never reaches 32.
    while ((UINT32_C(1) << useful_stages) < work_width)
        useful_stages++;
    uint32_t stage_count = amount_width < useful_stages ? amount_width : useful_stages;
    const sn_shift_use_t* use = sn_blast_shift_use(ctx, object);
    // The timing reference and partial-word path also use the exact table.
    // Raw extraction must preserve the original sequence of barrel stages.
    if (!ctx->options.simple_aig && work_width >= 64 && amount_width <= 64 &&
        sn_blast_known(current, work_width))
    {
        int* table = sn_blast_shift_table(ctx, current, work_width, amount, amount_width, width, use, left, fill,
                                           result_code);
        if (table) { free(current); return table; }
    }
    else if (result_code)
        *result_code = work_width < 64 ? SN_SHIFT_SMALL : amount_width > 64 ? SN_SHIFT_WIDE : SN_SHIFT_VARIABLE;
    if (use && use->count < work_width)
    {
        int overshift = amount_width > useful_stages ?
            sn_blast_or(ctx, amount + useful_stages, amount_width - useful_stages) : 0;
        int* selected = sn_blast_shift_selected(ctx, use, width, work_width, current, amount,
                                                 stage_count, left, fill, overshift);
        if (selected) { free(current); return selected; }
    }
    bool constant = specialize && width == work_width && sn_blast_known(current, work_width);
    if (constant && sn_blast_shift_run(ctx, current, width, amount, amount_width, left, fill))
        return current;
    for (uint32_t stage = 0; stage < stage_count; stage++)
    {
        if (!amount[stage] && !ctx->options.simple_aig) continue;
        uint64_t distance = UINT64_C(1) << stage;
        int* next = sn_blast_alloc_bits(work_width);
        for (uint32_t bit = 0; bit < work_width; bit++)
        {
            int shifted = fill;
            if (left)
                shifted = bit >= distance ? current[bit - distance] : Mini_AigLitConst0();
            else
                shifted = bit + distance < work_width ? current[bit + distance] : fill;
            if (constant)
            {
                // Complementary slices of a constant table share one mux.
                int phase = current[bit] & 1;
                next[bit] = sn_blast_mux_simplified(ctx, amount[stage], shifted ^ phase, current[bit] ^ phase) ^ phase;
            }
            else
                next[bit] = sn_blast_mux_lit(ctx, amount[stage], shifted, current[bit]);
        }
        free(current);
        current = next;
    }
    if (amount_width > useful_stages)
    {
        int overshift = sn_blast_or(ctx, amount + useful_stages, amount_width - useful_stages);
        for (uint32_t bit = 0; bit < work_width; bit++)
            current[bit] = sn_blast_mux_lit(ctx, overshift, fill, current[bit]);
    }
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t bit = 0; bit < width; bit++)
        result[bit] = current[bit];
    free(current);
    return result;
}

/**Function*************************************************************

  Synopsis    [Replays an expression AND in a caller-owned MiniAIG.]

***********************************************************************/
static inline sn_expr_lit_t sn_blast_expr_and(void* aig, sn_expr_lit_t a, sn_expr_lit_t b)
{
    return (sn_expr_lit_t)Mini_AigAnd((Mini_Aig_t*)aig, (int)a, (int)b);
}

/**Function*************************************************************

  Synopsis    [Replays an expression AND in the gate extraction context.]

***********************************************************************/
static inline sn_expr_lit_t sn_blast_gate_and(void* context, sn_expr_lit_t a, sn_expr_lit_t b)
{
    return (sn_expr_lit_t)sn_blast_and_lit((sn_blast_ctx_t*)context, (int)a, (int)b);
}

static inline int* sn_blast_gate_expression(sn_blast_ctx_t* ctx, sn_obj_id_t object, const sn_expr_t* e)
{
    assert(sn_expr_check(e));
    size_t scratch_count = (size_t)e->inputs + e->count + 1;
    uint32_t pins = sn_obj_fanin_count(ctx->module, object);
    // Resolve dependencies before borrowing frame scratch: recursion through another
    // gate in this frame may reuse it. Never traverse an unused FF data/clock pin.
    for (uint32_t node = 0; node < e->count; node++)
    {
        uint32_t variables[] = {e->nodes[node].left >> 1, e->nodes[node].right >> 1};
        for (uint32_t side = 0; side < 2; side++)
            if (variables[side] && variables[side] <= pins)
                sn_blast_eval(ctx, sn_obj_fanin(ctx->module, object, variables[side] - 1));
    }
    for (uint32_t output = 0; output < e->outputs; output++)
    {
        uint32_t variable = e->roots[output] >> 1;
        if (variable && variable <= pins)
            sn_blast_eval(ctx, sn_obj_fanin(ctx->module, object, variable - 1));
    }
    int* result = sn_blast_alloc_bits(e->outputs);
    if (ctx->failed && *ctx->failed)
    {
        memset(result, 0, e->outputs * sizeof(*result));
        return result;
    }
    sn_expr_lit_t* scratch = ctx->gate_scratch;
    sn_expr_lit_t* outputs = scratch + scratch_count;
    for (uint32_t input = 0; input < e->inputs; input++)
    {
        int* bits = input < pins ? ctx->bits[sn_obj_fanin(ctx->module, object, input)] : NULL;
        scratch[input + 1] = input < pins ? (bits ? (sn_expr_lit_t)bits[0] : 0) :
            (sn_expr_lit_t)ctx->gate_state[object][input - pins];
    }
    // Inputs occupy exactly the input slots of the replay map; the copy is in-place.
    bool ok = sn_expr_blast(e, scratch + 1, sn_blast_gate_and, ctx, scratch, scratch_count, outputs);
    assert(ok); (void)ok;
    for (uint32_t p = 0; p < e->outputs; p++) result[p] = (int)outputs[p];
    return result;
}

/**Function*************************************************************

  Synopsis    [Computes one object's literals with optional constant specialization.]

  Description [The timing reference for @blast2 keeps the original adders,
               comparators, products and variable shifts. Fixed shifts
               are available in both passes.]

***********************************************************************/
static inline int* sn_blast_lower_common(sn_blast_ctx_t* ctx, sn_obj_id_t object, bool specialize)
{
    const sn_module_t* m = ctx->module;
    sn_obj_type_t type = sn_obj_type(m, object);
    uint32_t width = sn_obj_width(m, object);
    int* result = NULL;
    if (type == SN_FA)
    {
        uint32_t w = sn_obj_width(m, object + 1);
        int* a = sn_blast_eval(ctx, sn_obj_fanin(m, object, 0));
        int* b = sn_blast_eval(ctx, sn_obj_fanin(m, object, 1));
        int* c = sn_blast_eval(ctx, sn_obj_fanin(m, object, 2));
        result = sn_blast_alloc_bits(2 * w);
        for (uint32_t i = 0; i < w; ++i)
            sn_blast_build_full_adder(ctx, a[i], b[i], c[i], &result[w + i], &result[i]);
    }
    else if (type == SN_FAN && sn_obj_type(m, sn_fan_owner(m, object)) == SN_FA)
    {
        int* outputs = sn_blast_eval(ctx, sn_fan_owner(m, object));
        result = sn_blast_alloc_bits(width);
        sn_blast_copy(result, outputs + sn_fan_output_index(m, object) * width, width);
    }
    else if (type == SN_GATE)
    {
        const sn_expr_t* e = &m->design->library->functions[sn_obj_gate_id(m, object)];
        result = sn_blast_gate_expression(ctx, object, e);
    }
    else if (type == SN_FAN && sn_obj_type(m, sn_fan_owner(m, object)) == SN_GATE)
    {
        int* outputs = sn_blast_eval(ctx, sn_fan_owner(m, object));
        result = sn_blast_alloc_bits(1);
        result[0] = outputs[sn_fan_output_index(m, object)];
    }
    else if ((type == SN_PI || type == SN_INST || type == SN_FAN) && ctx->special_eval)
        result = ctx->special_eval(ctx, object);
    else if (type == SN_PO || type == SN_LOOP_OUT || type == SN_LOOP_IN)
    {
        sn_obj_id_t fanin = sn_obj_fanin(m, object, 0);
        assert(fanin != SN_INVALID_ID);
        int* source = sn_blast_eval(ctx, fanin);
        result = sn_blast_alloc_bits(width);
        sn_blast_copy(result, source, width);
    }
    else if (type == SN_CONST0 || type == SN_CONST1 || type == SN_CONST)
    {
        result = sn_blast_alloc_bits(width);
        for (uint32_t i = 0; i < width; i++)
            result[i] = sn_const_bit(m, object, i) ? Mini_AigLitConst1() : Mini_AigLitConst0();
    }
    else if (type == SN_BUF || type == SN_POS || type == SN_CAST)
    {
        sn_obj_id_t fanin = sn_obj_fanin(m, object, 0);
        result = sn_blast_extend(ctx, fanin, width, type == SN_CAST ? sn_obj_is_signed(m, object)
                                                                     : sn_obj_is_signed(m, fanin));
    }
    else if (type == SN_CONCAT)
    {
        result = sn_blast_alloc_bits(width);
        uint32_t offset = 0;
        for (uint32_t i = 0; i < sn_obj_fanin_count(m, object); i++)
        {
            sn_obj_id_t fanin = sn_obj_fanin(m, object, i);
            int* source = sn_blast_eval(ctx, fanin);
            uint32_t source_width = sn_obj_width(m, fanin);
            sn_blast_copy(result + offset, source, source_width);
            offset += source_width;
        }
        assert(offset == width);
    }
    else if (type == SN_REPLICATE)
    {
        sn_obj_id_t fanin = sn_obj_fanin(m, object, 0);
        int* source = sn_blast_eval(ctx, fanin);
        uint32_t source_width = sn_obj_width(m, fanin);
        uint32_t count = sn_obj_repeat_count(m, object);
        result = sn_blast_alloc_bits(width);
        for (uint32_t i = 0; i < count; i++)
            sn_blast_copy(result + i * source_width, source, source_width);
    }
    else if (type == SN_SLICE)
    {
        sn_obj_id_t fanin = sn_obj_fanin(m, object, 0);
        int* source = sn_blast_eval(ctx, fanin);
        sn_slice_info_t info = sn_obj_slice_info(m, object);
        result = sn_blast_alloc_bits(width);
        for (uint32_t i = 0; i < width; i++)
        {
            int64_t index = info.left_index >= info.right_index ? (int64_t)info.right_index + i
                                                                 : (int64_t)info.right_index - i;
            assert(index >= 0 && (uint64_t)index < sn_obj_width(m, fanin));
            result[i] = source[index];
        }
    }
    else if (type == SN_BIT_NOT || type == SN_NEG || type == SN_LOG_NOT ||
             type == SN_REDUCE_AND || type == SN_REDUCE_NAND || type == SN_REDUCE_OR ||
             type == SN_REDUCE_NOR || type == SN_REDUCE_XOR || type == SN_REDUCE_XNOR)
    {
        sn_obj_id_t fanin = sn_obj_fanin(m, object, 0);
        int* source = sn_blast_eval(ctx, fanin);
        if (type == SN_BIT_NOT)
        {
            int* extended = sn_blast_extend(ctx, fanin, width, sn_obj_is_signed(m, fanin));
            result = sn_blast_alloc_bits(width);
            for (uint32_t i = 0; i < width; i++)
                result[i] = Mini_AigLitNot(extended[i]);
            free(extended);
        }
        else if (type == SN_NEG)
        {
            int* extended = sn_blast_extend(ctx, fanin, width, sn_obj_is_signed(m, fanin));
            result = sn_blast_negate_vector(ctx, extended, width, ctx->options.ripple_adders);
            free(extended);
        }
        else
        {
            int reduced = type == SN_LOG_NOT
                              ? Mini_AigLitNot(sn_blast_or(ctx, source, sn_obj_width(m, fanin)))
                              : type == SN_REDUCE_AND || type == SN_REDUCE_NAND
                                    ? sn_blast_and(ctx, source, sn_obj_width(m, fanin))
                                    : type == SN_REDUCE_OR || type == SN_REDUCE_NOR
                                          ? sn_blast_or(ctx, source, sn_obj_width(m, fanin))
                                          : sn_blast_xor(ctx, source, sn_obj_width(m, fanin));
            if (type == SN_REDUCE_NAND || type == SN_REDUCE_NOR || type == SN_REDUCE_XNOR)
                reduced = Mini_AigLitNot(reduced);
            result = sn_blast_alloc_bits(width);
            result[0] = reduced;
            for (uint32_t i = 1; i < width; i++)
                result[i] = 0;
        }
    }
    else if (type == SN_BIT_AND || type == SN_BIT_OR || type == SN_BIT_XOR || type == SN_BIT_XNOR ||
             type == SN_LOG_AND || type == SN_LOG_OR)
    {
        sn_obj_id_t a_id = sn_obj_fanin(m, object, 0), b_id = sn_obj_fanin(m, object, 1);
        bool logical = type == SN_LOG_AND || type == SN_LOG_OR;
        uint32_t a_width = logical ? sn_obj_width(m, a_id) : width;
        uint32_t b_width = logical ? sn_obj_width(m, b_id) : width;
        int* a = sn_blast_extend(ctx, a_id, a_width, sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id));
        int* b = sn_blast_extend(ctx, b_id, b_width, sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id));
        result = sn_blast_alloc_bits(width);
        if (logical)
        {
            int av = sn_blast_or(ctx, a, a_width);
            int bv = sn_blast_or(ctx, b, b_width);
            result[0] = type == SN_LOG_AND ? sn_blast_and_lit(ctx, av, bv) : sn_blast_or_lit(ctx, av, bv);
            for (uint32_t i = 1; i < width; i++)
                result[i] = 0;
        }
        else
            for (uint32_t i = 0; i < width; i++)
                result[i] = type == SN_BIT_AND ? sn_blast_and_lit(ctx, a[i], b[i])
                             : type == SN_BIT_OR ? sn_blast_or_lit(ctx, a[i], b[i])
                             : type == SN_BIT_XOR ? sn_blast_xor_lit(ctx, a[i], b[i])
                             : Mini_AigLitNot(sn_blast_xor_lit(ctx, a[i], b[i]));
        free(a);
        free(b);
    }
    else if (type == SN_EQ || type == SN_NE || type == SN_CASE_EQ || type == SN_CASE_NE ||
             type == SN_WILDCARD_EQ || type == SN_WILDCARD_NE || type == SN_LT || type == SN_LE ||
             type == SN_GT || type == SN_GE)
    {
        sn_obj_id_t a_id = sn_obj_fanin(m, object, 0), b_id = sn_obj_fanin(m, object, 1);
        uint32_t compare_width = sn_obj_width(m, a_id) > sn_obj_width(m, b_id) ? sn_obj_width(m, a_id)
                                                                                 : sn_obj_width(m, b_id);
        bool signed_compare = sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id);
        int* a = sn_blast_extend(ctx, a_id, compare_width, signed_compare);
        int* b = sn_blast_extend(ctx, b_id, compare_width, signed_compare);
        int value;
        if (type == SN_EQ || type == SN_CASE_EQ || type == SN_WILDCARD_EQ || type == SN_NE ||
            type == SN_CASE_NE || type == SN_WILDCARD_NE)
            value = sn_blast_eq_bits(ctx, a, b, compare_width);
        else
        {
            bool swap = type == SN_LT || type == SN_GE;
            int *x = swap ? b : a, *y = swap ? a : b;
            value = specialize ? sn_blast_const_gt(ctx, x, y, compare_width, signed_compare) : -1;
            if (value < 0)
                value = ctx->options.delay_comparators ? sn_blast_gt_delay(ctx, x, y, compare_width, signed_compare)
                                                       : sn_blast_gt(ctx, x, y, compare_width, signed_compare);
            value ^= (int)(type == SN_LE || type == SN_GE);
        }
        if (type == SN_NE || type == SN_CASE_NE || type == SN_WILDCARD_NE)
            value = Mini_AigLitNot(value);
        result = sn_blast_alloc_bits(width);
        result[0] = value;
        for (uint32_t i = 1; i < width; i++)
            result[i] = 0;
        free(a);
        free(b);
    }
    else if (type == SN_ADD || type == SN_SUB)
    {
        sn_obj_id_t a_id = sn_obj_fanin(m, object, 0), b_id = sn_obj_fanin(m, object, 1);
        bool signed_operands = sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id);
        int* a = sn_blast_extend(ctx, a_id, width, signed_operands);
        int* b = sn_blast_extend(ctx, b_id, width, signed_operands);
        if (specialize)
            result = sn_blast_const_sum(ctx, a, b, width, type == SN_SUB);
        if (!result)
            result = sn_blast_add_vectors(ctx, a, b, width, type == SN_SUB, ctx->options.ripple_adders);
        free(a);
        free(b);
    }
    else if (type == SN_MUL)
    {
        sn_obj_id_t a_id = sn_obj_fanin(m, object, 0), b_id = sn_obj_fanin(m, object, 1);
        int* a = sn_blast_eval(ctx, a_id), *b = sn_blast_eval(ctx, b_id);
        bool signed_operands = sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id);
        uint32_t a_width = sn_obj_width(m, a_id), b_width = sn_obj_width(m, b_id);
        if (specialize)
        {
            result = sn_blast_const_product(ctx, a, a_width, b, b_width, width, signed_operands);
            if (!result) result = sn_blast_const_product(ctx, b, b_width, a, a_width, width, signed_operands);
        }
        if (!result)
            result = sn_blast_product(ctx, a, signed_operands, a_width, b, signed_operands, b_width,
                                      width, ctx->options.mul_mode, ctx->options.ripple_adders);
    }
    else if (type == SN_LUT)
    {
        uint32_t count = sn_obj_fanin_count(m, object);
        int inputs[6];
        assert(count <= sizeof(inputs) / sizeof(inputs[0]));
        for (uint32_t i = 0; i < count; i++)
            inputs[i] = sn_blast_eval(ctx, sn_obj_fanin(m, object, i))[0];
        result = sn_blast_alloc_bits(1);
        result[0] = sn_blast_lut_rec(ctx, inputs, count, sn_obj_lut_truth(m, object));
    }
    else if (type == SN_DIV || type == SN_MOD)
    {
        sn_obj_id_t a_id = sn_obj_fanin(m, object, 0), b_id = sn_obj_fanin(m, object, 1);
        uint32_t work_width = sn_obj_width(m, a_id) > sn_obj_width(m, b_id) ? sn_obj_width(m, a_id)
                                                                             : sn_obj_width(m, b_id);
        if (work_width < width)
            work_width = width;
        bool signed_operands = sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id);
        int* a = sn_blast_extend(ctx, a_id, work_width, signed_operands);
        int* b = sn_blast_extend(ctx, b_id, work_width, signed_operands);
        int* quotient_or_remainder = sn_blast_div_vectors(ctx, a, b, work_width, signed_operands,
                                                          type == SN_MOD, ctx->options.ripple_adders,
                                                          ctx->options.delay_comparators);
        result = sn_blast_alloc_bits(width);
        for (uint32_t i = 0; i < width; i++)
            result[i] = quotient_or_remainder[i];
        free(a);
        free(b);
        free(quotient_or_remainder);
    }
    else if (type == SN_POW)
    {
        sn_obj_id_t base_id = sn_obj_fanin(m, object, 0), exponent_id = sn_obj_fanin(m, object, 1);
        int* base = sn_blast_eval(ctx, base_id);
        int* exponent = sn_blast_eval(ctx, exponent_id);
        result = sn_blast_power(ctx, base, sn_obj_width(m, base_id), sn_obj_is_signed(m, base_id), exponent,
                                sn_obj_width(m, exponent_id), sn_obj_is_signed(m, exponent_id), width,
                                ctx->options.mul_mode, ctx->options.ripple_adders);
    }
    else if (type == SN_SHL || type == SN_SHR || type == SN_ASHL || type == SN_ASHR)
        result = sn_blast_shift(ctx, object, type == SN_SHL || type == SN_ASHL, type == SN_ASHR, specialize);
    else if (type == SN_MUX)
    {
        int* select = sn_blast_eval(ctx, sn_obj_fanin(m, object, SN_MUX_SELECT));
        int* one = sn_blast_eval(ctx, sn_obj_fanin(m, object, SN_MUX_SELECTED));
        int* zero = sn_blast_eval(ctx, sn_obj_fanin(m, object, SN_MUX_DEFAULT));
        result = sn_blast_alloc_bits(width);
        const sn_shift_use_t* use = sn_blast_shift_use(ctx,object);
        for (uint32_t i = 0; i < width; i++)
            result[i] = !use || sn_shift_bit_used(use,width,i) ? sn_blast_mux_lit(ctx,select[0],one[i],zero[i]) : 0;
    }
    else if (type == SN_BMUX)
    {
        int* select = sn_blast_eval(ctx, sn_obj_fanin(m, object, 0));
        sn_obj_id_t alternatives_id = sn_obj_fanin(m, object, 1);
        sn_obj_type_t alternatives_type = sn_obj_type(m, alternatives_id);
        uint32_t select_width = sn_obj_width(m, sn_obj_fanin(m, object, 0));
        if (alternatives_type == SN_CONST0 || alternatives_type == SN_CONST1 || alternatives_type == SN_CONST)
            result = sn_blast_mux_tree(ctx, select, select_width, NULL, width, m, alternatives_id);
        else
        {
            int* alternatives = sn_blast_eval(ctx, alternatives_id);
            result = sn_blast_mux_tree(ctx, select, select_width, alternatives, width, m, alternatives_id);
        }
    }
    else if (type == SN_PMUX)
    {
        int* select = sn_blast_eval(ctx, sn_obj_fanin(m, object, 0));
        int* alternatives = sn_blast_eval(ctx, sn_obj_fanin(m, object, 1));
        int* default_value = sn_blast_eval(ctx, sn_obj_fanin(m, object, 2));
        uint32_t select_width = sn_obj_width(m, sn_obj_fanin(m, object, 0));
        int any_select = sn_blast_or(ctx, select, select_width);
        result = sn_blast_alloc_bits(width);
        int* terms = sn_blast_alloc_bits(select_width + 1);
        for (uint32_t bit = 0; bit < width; bit++)
        {
            for (uint32_t i = 0; i < select_width; i++)
                terms[i] = sn_blast_and_lit(ctx, select[i], alternatives[i * width + bit]);
            terms[select_width] = sn_blast_and_lit(ctx, Mini_AigLitNot(any_select), default_value[bit]);
            result[bit] = sn_blast_or(ctx, terms, select_width + 1);
        }
        free(terms);
    }
    else
        assert(false);
    return result;
}

/**Function*************************************************************

  Synopsis    [Uses constant specialization except during raw extraction.]

***********************************************************************/
static inline int* sn_blast_lower_default(sn_blast_ctx_t* ctx, sn_obj_id_t object)
{
    return sn_blast_lower_common(ctx, object, !ctx->options.simple_aig);
}

/**Function*************************************************************

  Synopsis    [Builds a full adder in a caller-owned MiniAIG.]

***********************************************************************/
static inline void sn_blast_full_adder(Mini_Aig_t* aig, int a, int b, int c, int* carry, int* sum)
{
    sn_blast_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.aig = aig;
    sn_blast_build_full_adder(&ctx, a, b, c, carry, sum);
}

/**Function*************************************************************

  Synopsis    [Checks for cycles, evaluates an object once and caches its literals.]

***********************************************************************/
static inline int* sn_blast_eval(sn_blast_ctx_t* ctx, sn_obj_id_t object)
{
    const sn_module_t* m = ctx->module;
    assert(object < m->obj_types.size);
    if (ctx->bits[object])
        return ctx->bits[object];
    if (ctx->state[object] && ctx->cycle_bits) {
        if (!*ctx->failed) fprintf(stderr, "SN blast: combinational cycle at '%s' (object %u).\n",
                                  sn_obj_name_id(ctx->module, object) != SN_INVALID_ID ?
                                      sn_obj_name(ctx->module, object) : "unnamed", object);
        *ctx->failed = true;
        return ctx->cycle_bits;
    }
    assert(ctx->state[object] == 0);
    ctx->state[object] = 1;
    sn_obj_type_t type = sn_obj_type(m, object);
    uint32_t width = sn_obj_width(m, object);
    if (ctx->failed && *ctx->failed)
    {
        if (type == SN_GATE) width = sn_gate_output_count(m, object);
        if (type == SN_FA) width = 2 * sn_obj_width(m, object + 1);
        int* bits = sn_blast_alloc_bits(width);
        memset(bits, 0, sizeof(int) * width);
        ctx->state[object] = 2;
        return ctx->bits[object] = bits;
    }
    sn_obj_type_t parent = SN_NONE;
    if (ctx->options.profile)
        parent = ctx->options.profile(ctx, type, true);
    int* result = ctx->options.lower_operator && sn_obj_type_is_operator(type)
                      ? ctx->options.lower_operator(ctx, object) : NULL;
    if (!result)
        result = sn_blast_lower_default(ctx, object);
    if (ctx->options.profile)
        ctx->options.profile(ctx, parent, false);
    assert(result);
    ctx->bits[object] = result;
    ctx->state[object] = 2;
    if (ctx->options.observe_object)
        ctx->options.observe_object(ctx->options.observe_context, m, object, ctx->aig, result,
                                    type == SN_GATE ? sn_gate_output_count(m, object) :
                                    type == SN_FA ? 2 * sn_obj_width(m, object + 1) : width);
    return result;
}

static inline void sn_blast_check_module(const sn_module_t* module, sn_blast_options_t options)
{
    assert(module);
    for (sn_obj_id_t object = 0; object < module->obj_types.size; object++)
    {
        sn_obj_type_t type = sn_obj_type(module, object);
        assert(type != SN_INST && (type != SN_FAN || sn_obj_type(module, sn_fan_owner(module, object)) != SN_INST));
        if (type == SN_LUT)
            assert(sn_obj_fanin_count(module, object) <= 6);
        if (type == SN_REG_OUT)
            assert(!(sn_obj_reg_flags(module, object) & SN_REG_LATCH));
        if (!options.abstract_memories)
            assert(type != SN_MEM_OUT && type != SN_MEM_IN && type != SN_MEM_READ && type != SN_MEM_WRITE);
    }
    assert(sn_module_is_topo(module));
}

static inline Mini_Aig_t* sn_module_blast_comb_options(const sn_module_t* module,
                                                       sn_blast_options_t options);

static inline Mini_Aig_t* sn_module_blast_comb(const sn_module_t* module)
{
    return sn_module_blast_comb_options(module, sn_blast_default_options());
}

static inline Mini_Aig_t* sn_module_blast_seq_options(const sn_module_t* module, sn_blast_options_t options)
{
    options.mode = SN_BLAST_SEQ;
    return sn_module_blast_comb_options(module, options);
}

static inline Mini_Aig_t* sn_module_blast_seq(const sn_module_t* module)
{
    return sn_module_blast_seq_options(module, sn_blast_default_options());
}

typedef struct sn_blast_hier_stats_t
{
    uint64_t primary_input_bits;
    uint64_t primary_output_bits;
    uint64_t flop_bits;
    uint64_t register_control_bits;
    uint64_t memory_count;
    uint64_t multiplier_count;
    uint64_t abstraction_input_bits;
    uint64_t abstraction_output_bits;
} sn_blast_hier_stats_t;

typedef struct sn_blast2_stats_t
{
    uint64_t operators, trials, changes;
    int reference_depth, final_depth;
    uint64_t reference_ns;
} sn_blast2_stats_t;

typedef enum sn_blast_boundary_kind_t
{
    SN_BLAST_BOUNDARY_TOP_PI,
    SN_BLAST_BOUNDARY_MEMORY_OUTPUT,
    SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT,
    SN_BLAST_BOUNDARY_REG_OUTPUT,
    SN_BLAST_BOUNDARY_LOOP_OUTPUT,
    SN_BLAST_BOUNDARY_TOP_PO,
    SN_BLAST_BOUNDARY_REG_CONTROL,
    SN_BLAST_BOUNDARY_MEMORY_INPUT,
    SN_BLAST_BOUNDARY_PRIMITIVE_INPUT,
    SN_BLAST_BOUNDARY_REG_INPUT,
    SN_BLAST_BOUNDARY_LOOP_INPUT,
    SN_BLAST_BOUNDARY_GATE_STATE,
    SN_BLAST_BOUNDARY_GATE_NEXT
} sn_blast_boundary_kind_t;

typedef struct sn_blast_hier_ref_t
{
    uint32_t occurrence;
    sn_obj_id_t object;
    uint32_t bit;
} sn_blast_hier_ref_t;

typedef struct sn_blast_boundary_bit_t
{
    sn_blast_boundary_kind_t kind;
    sn_blast_hier_ref_t signal;
    uint32_t owner;
    uint32_t port;
} sn_blast_boundary_bit_t;

typedef struct sn_blast_occurrence_t
{
    sn_module_id_t module;
    uint32_t parent_occurrence;
    sn_obj_id_t parent_inst;
} sn_blast_occurrence_t;

typedef struct sn_blast_primitive_t
{
    uint32_t occurrence;
    sn_obj_id_t inst;
    sn_module_id_t module; // SN_INVALID_ID for an opaque SN_GATE or SN_MUL; inst is its owner.
    uint32_t output_count;
    uint32_t ci_begin;
    uint32_t ci_count;
    uint32_t co_begin;
    uint32_t co_count;
    bool explicit_cut;
} sn_blast_primitive_t;

typedef struct sn_blast_register_t
{
    uint32_t occurrence;
    sn_obj_id_t reg_out;
    uint32_t ci_begin;
    uint32_t co_begin;
    uint32_t control_co_begin[SN_REG_FANIN_COUNT];
    uint32_t width;
} sn_blast_register_t;

typedef struct sn_blast_loop_t
{
    uint32_t occurrence;
    sn_obj_id_t loop_out;
    uint32_t co_begin;
    uint32_t width;
} sn_blast_loop_t;

typedef struct sn_blast_boundary_t
{
    uint32_t register_bits;
    sn_vec_t occurrences; // sn_blast_occurrence_t
    sn_vec_t primitives;  // sn_blast_primitive_t
    sn_vec_t registers;   // sn_blast_register_t
    sn_vec_t loops;       // sn_blast_loop_t
    sn_vec_t cis;         // sn_blast_boundary_bit_t in AIG CI order
    sn_vec_t cos;         // sn_blast_boundary_bit_t in AIG CO order
} sn_blast_boundary_t;

static inline void sn_blast_boundary_init(sn_blast_boundary_t* boundary)
{
    assert(boundary);
    boundary->register_bits = 0;
    sn_vec_init(&boundary->occurrences);
    sn_vec_init(&boundary->primitives);
    sn_vec_init(&boundary->registers);
    sn_vec_init(&boundary->loops);
    sn_vec_init(&boundary->cis);
    sn_vec_init(&boundary->cos);
}

static inline void sn_blast_boundary_destroy(sn_blast_boundary_t* boundary)
{
    assert(boundary);
    boundary->register_bits = 0;
    sn_vec_destroy(&boundary->occurrences);
    sn_vec_destroy(&boundary->primitives);
    sn_vec_destroy(&boundary->registers);
    sn_vec_destroy(&boundary->loops);
    sn_vec_destroy(&boundary->cis);
    sn_vec_destroy(&boundary->cos);
}

typedef struct sn_blast_hier_t sn_blast_hier_t;

typedef struct sn_blast_hier_frame_t
{
    sn_blast_hier_t* hierarchy;
    sn_blast_ctx_t blast;
    struct sn_blast_hier_frame_t** children;
    uint32_t occurrence;
    struct sn_blast_hier_frame_t* parent;
    sn_obj_id_t parent_inst;
    uint64_t* verification_order;
} sn_blast_hier_frame_t;

typedef struct sn_blast_hier_object_t
{
    sn_blast_hier_frame_t* frame;
    sn_obj_id_t object;
    uint32_t boundary_owner;
    uint64_t order;
    uint32_t port_order;
} sn_blast_hier_object_t;

// Optional direct-GIA backend. A cached child is a leaf in the evaluation
// tree. A marker in each affected boundary list reserves the child's place
// in the usual depth-first order, even if none of its POs is observed.
typedef struct sn_blast_plan_t
{
    struct sn_blast_plan_t** children; // Indexed in SN_INST order, including cuts.
} sn_blast_plan_t;

typedef struct sn_blast_cache_t
{
    sn_blast_plan_t* root;
    uint8_t* active;
    sn_shift_use_t** shifts;
    bool sampled_cells;
    uint32_t reads, cells;
    uint64_t read_inputs;
    sn_blast_hier_frame_t* (*attach)(sn_blast_hier_frame_t*, sn_obj_id_t, sn_blast_plan_t*);
    int* (*output)(sn_blast_hier_frame_t*, uint32_t);
    void (*expand)(sn_blast_hier_frame_t*);
    void (*terminals)(sn_blast_hier_object_t, sn_blast_boundary_kind_t);
} sn_blast_cache_t;

struct sn_blast_hier_t
{
    const sn_design_t* design;
    sn_blast_hash_t hash;
    Mini_Aig_t* aig;
    sn_blast_options_t options;
    sn_blast_hier_stats_t stats;
    sn_blast_boundary_t* boundary;
    sn_shift_use_t** shift_uses;
    uint8_t* active_modules;
    uint32_t occurrence_count;
    sn_vec_t memory_reads;
    sn_vec_t memory_writes;
    sn_vec_t latches;
    sn_vec_t registers;
    sn_vec_t loops;
    sn_vec_t abstract_insts;
    sn_vec_t sequential_gates;
    bool sampled_cells;
    sn_blast_cache_t* cache;
};

static inline bool sn_blast_hier_cached(sn_blast_hier_object_t entry, sn_blast_boundary_kind_t kind)
{
    if (entry.object != SN_INVALID_ID) return false;
    entry.frame->hierarchy->cache->terminals(entry, kind);
    return true;
}

static inline bool sn_blast_reg_control_is_comb_output(const sn_module_t* module, sn_obj_id_t reg_out,
                                                        uint32_t slot)
{
    uint32_t flags = sn_obj_reg_flags(module, reg_out);
    if (slot == SN_REG_ENABLE)
        return true;
    if (slot == SN_REG_SET)
        return !(flags & SN_REG_SET_ASYNC);
    if (slot == SN_REG_RESET)
        return !(flags & SN_REG_RESET_ASYNC);
    if (slot == SN_REG_RESET_VALUE)
        return sn_reg_fanin(module, reg_out, SN_REG_RESET) != SN_INVALID_ID && !(flags & SN_REG_RESET_ASYNC);
    return false;
}

static inline bool sn_blast_hier_is_abstract_inst(const sn_blast_hier_t* hierarchy,
                                                       const sn_module_t* module, sn_obj_id_t inst)
{
    const sn_module_t* child = sn_design_get_module_const(hierarchy->design,
                                                           sn_inst_module_id(module, inst));
    if (sn_module_is_blackbox(child))
        return true;
    // A latch-bearing module is a stateful macro from the combinational AIG's point of view. Keeping the complete
    // instance opaque avoids flattening implementation-specific clock gates and latch-based register files, while
    // the generic per-latch boundary below still handles a latch placed directly in the selected root module.
    for (size_t i = 0; i < child->type_objects[SN_REG_OUT].size; i++)
        if (!hierarchy->options.flatten_latch_modules &&
            (sn_obj_reg_flags(child, sn_vec_at(sn_obj_id_t, &child->type_objects[SN_REG_OUT], i)) & SN_REG_LATCH))
            return true;
    const char* name = sn_name_get(&hierarchy->design->names, child->name);
    bool memory = strncmp(name, "__sn_RAM", 8) == 0 || strncmp(name, "__sn_URAM", 9) == 0 ||
                  strncmp(name, "__sn_SRL", 8) == 0;
    bool multiplier = strncmp(name, "__sn_DSP", 8) == 0;
    bool carry = strncmp(name, "__sn_CARRY", 10) == 0;
    return hierarchy->options.abstract_instances ||
           (memory && hierarchy->options.abstract_memory_primitives) ||
           (multiplier && hierarchy->options.abstract_multipliers) ||
           (carry && hierarchy->options.abstract_carries);
}

static inline sn_blast_hier_object_t* sn_blast_hier_add_object(sn_vec_t* objects, sn_blast_hier_frame_t* frame,
                                                               sn_obj_id_t object)
{
    sn_blast_hier_object_t* entry = sn_vec_push(sn_blast_hier_object_t, objects);
    entry->frame = frame;
    entry->object = object;
    entry->boundary_owner = SN_INVALID_ID;
    entry->order = 0;
    entry->port_order = 0;
    return entry;
}

static inline uint64_t sn_blast_hier_memory_input_bits(const sn_module_t* module, sn_obj_id_t object)
{
    sn_obj_type_t type = sn_obj_type(module, object);
    uint32_t first = type == SN_MEM_READ ? (uint32_t)SN_MEM_READ_CLOCK : (uint32_t)SN_MEM_WRITE_CLOCK;
    uint32_t count = type == SN_MEM_READ ? (uint32_t)SN_MEM_READ_FANIN_COUNT
                                         : (uint32_t)SN_MEM_WRITE_FANIN_COUNT;
    uint64_t bits = 0;
    for (uint32_t slot = first; slot < count; slot++)
    {
        sn_obj_id_t fanin = sn_obj_fanin(module, object, slot);
        if (fanin != SN_INVALID_ID)
            bits += sn_obj_width(module, fanin);
    }
    return bits;
}

static inline int* sn_blast_hier_eval_inst(sn_blast_ctx_t* context, sn_obj_id_t object);

static inline sn_blast_hier_frame_t* sn_blast_hier_build_frame(sn_blast_hier_t* hierarchy, sn_module_id_t module_id,
                                                                uint32_t parent_occurrence,
                                                                sn_obj_id_t parent_inst,
                                                                sn_blast_hier_frame_t* parent_frame,
                                                                sn_blast_plan_t* plan)
{
    assert(module_id < hierarchy->design->modules.size);
    // Without a cache, abstract instances leave one frame and one slot.
    size_t active = hierarchy->cache || !hierarchy->options.abstract_instances ? module_id : 0;
    assert(!hierarchy->active_modules[active]);
    hierarchy->active_modules[active] = 1;
    const sn_module_t* module = sn_design_get_module_const(hierarchy->design, module_id);
    assert(sn_module_is_topo(module));
    for (size_t i = 0; i < module->type_objects[SN_LUT].size; i++)
        assert(sn_obj_fanin_count(module, sn_vec_at(sn_obj_id_t, &module->type_objects[SN_LUT], i)) <= 6);

    sn_blast_hier_frame_t* frame = (sn_blast_hier_frame_t*)calloc(1, sizeof(sn_blast_hier_frame_t));
    assert(frame);
    size_t object_count = module->obj_types.size;
    frame->hierarchy = hierarchy;
    frame->parent = parent_frame;
    frame->parent_inst = parent_inst;
    assert(hierarchy->occurrence_count < SN_INVALID_ID);
    frame->occurrence = hierarchy->occurrence_count++;
    if (hierarchy->boundary)
    {
        assert(hierarchy->boundary->occurrences.size < UINT32_MAX);
        assert(frame->occurrence == hierarchy->boundary->occurrences.size);
        sn_blast_occurrence_t* occurrence = sn_vec_push(sn_blast_occurrence_t, &hierarchy->boundary->occurrences);
        occurrence->module = module_id;
        occurrence->parent_occurrence = parent_occurrence;
        occurrence->parent_inst = parent_inst;
    }
    frame->blast.module = module;
    frame->blast.aig = hierarchy->aig;
    frame->blast.special_eval = sn_blast_hier_eval_inst;
    frame->blast.special_data = frame;
    bool raw = hierarchy->options.simple_aig || (hierarchy->options.lower_operator && !hierarchy->hash.target);
    frame->blast.hash = raw ? NULL : &hierarchy->hash;
    frame->blast.options = hierarchy->options;
    if (hierarchy->options.narrow_shifts && !hierarchy->options.simple_aig && !hierarchy->options.observe_object &&
        (module->type_objects[SN_SHR].size || module->type_objects[SN_SHL].size ||
         module->type_objects[SN_ASHR].size || module->type_objects[SN_ASHL].size))
    {
        size_t slots = hierarchy->options.abstract_instances ? 1 : hierarchy->design->modules.size;
        if (!hierarchy->shift_uses)
            hierarchy->shift_uses = (sn_shift_use_t**)calloc(slots, sizeof(*hierarchy->shift_uses));
        if (hierarchy->shift_uses)
            frame->blast.shift_slot = &hierarchy->shift_uses[slots == 1 ? 0 : module_id];
        else hierarchy->hash.failed = true;
    }
    frame->blast.failed = &hierarchy->hash.failed;
    frame->blast.bits = (int**)calloc(object_count, sizeof(int*));
    frame->blast.state = (uint8_t*)calloc(object_count, sizeof(uint8_t));
    frame->children = (sn_blast_hier_frame_t**)calloc(object_count, sizeof(sn_blast_hier_frame_t*));
    assert(frame->blast.bits && frame->blast.state && frame->children);
    if (module->type_objects[SN_GATE].size)
    {
        frame->blast.gate_scratch = (sn_expr_lit_t*)malloc(
            hierarchy->design->library->blast_scratch_count * sizeof(sn_expr_lit_t));
        assert(frame->blast.gate_scratch);
    }
    if (hierarchy->sampled_cells) {
        frame->blast.gate_state = (int**)calloc(object_count, sizeof(int*));
        uint32_t max_width = 1;
        for (sn_obj_id_t o = 0; o < object_count; o++) {
            uint32_t width = sn_obj_type(module, o) == SN_GATE ? sn_gate_output_count(module, o) : sn_obj_width(module, o);
            if (sn_obj_type(module, o) == SN_FA) width = 2 * sn_obj_width(module, o + 1);
            if (width > max_width) max_width = width;
        }
        frame->blast.cycle_bits = (int*)calloc(max_width, sizeof(int));
        assert(frame->blast.gate_state && frame->blast.cycle_bits);
        for (size_t g = 0; g < module->type_objects[SN_GATE].size; g++) {
            sn_obj_id_t gate = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_GATE], g);
            uint32_t cell = sn_obj_gate_id(module, gate);
            if (hierarchy->options.opaque_sequential_gates &&
                sn_library_opaque_boundary_mode(module->design->library, cell, true,
                                                hierarchy->options.opaque_multistate_gates))
                continue;
            if (sn_expr_check(&module->design->library->transitions[cell])) {
                sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->sequential_gates, frame, gate);
                if (hierarchy->cache) entry->boundary_owner = hierarchy->cache->cells++;
                hierarchy->stats.flop_bits += 3;
            }
        }
    }

    // Boundary order must not depend on physical/topological object order, because a word-level transform can
    // legitimately rebuild that order. Type IDs are the stable natural order preserved by SN duplication. Collect
    // each class in type-ID order and recurse through child occurrences in natural instance order. Register bits then
    // have the canonical key (depth-first instance path, register type ID, LSB-first bit index).
    hierarchy->stats.memory_count += module->type_objects[SN_MEM_OUT].size;
    uint32_t* memory_order = NULL;
    if (hierarchy->options.raw_state && module->type_objects[SN_MEM_OUT].size)
    {
        memory_order = (uint32_t*)calloc(module->obj_types.size, sizeof(uint32_t));
        assert(memory_order);
        for (size_t i = 0; i < module->type_objects[SN_MEM_OUT].size; ++i)
        {
            sn_obj_id_t mem = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_MEM_OUT], i);
            memory_order[mem] = (uint32_t)i;
            for (uint32_t k = 0; k < sn_obj_mem_write_count(module, mem); ++k)
                memory_order[sn_obj_mem_write(module, mem, k)] = (uint32_t)i;
        }
    }
    if (hierarchy->options.abstract_memories)
    {
        for (size_t i = 0; i < module->type_objects[SN_MEM_READ].size; i++)
        {
            sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_MEM_READ], i);
            sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->memory_reads, frame, object);
            if (memory_order)
                entry->order = ((uint64_t)frame->occurrence << 32) |
                    memory_order[sn_obj_fanin(module, object, SN_MEM_READ_MEMORY)];
            entry->port_order = (uint32_t)i;
            hierarchy->stats.abstraction_output_bits += sn_obj_width(module, object);
            uint64_t inputs = sn_blast_hier_memory_input_bits(module, object);
            hierarchy->stats.abstraction_input_bits += inputs;
            if (hierarchy->cache)
            {
                entry->boundary_owner = hierarchy->cache->reads++;
                hierarchy->cache->read_inputs += inputs;
            }
        }
    }
    if (hierarchy->options.abstract_memories)
    {
        for (size_t i = 0; i < module->type_objects[SN_MEM_WRITE].size; i++)
        {
            sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_MEM_WRITE], i);
            sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->memory_writes, frame, object);
            if (memory_order)
                entry->order = ((uint64_t)frame->occurrence << 32) | memory_order[object];
            entry->port_order = (uint32_t)i;
            hierarchy->stats.abstraction_input_bits += sn_blast_hier_memory_input_bits(module, object);
        }
    }
    free(memory_order);
    for (size_t i = 0; i < module->type_objects[SN_REG_OUT].size; i++)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_REG_OUT], i);
        bool is_latch = (sn_obj_reg_flags(module, object) & SN_REG_LATCH) != 0;
        sn_blast_hier_object_t* entry =
            sn_blast_hier_add_object(is_latch ? &hierarchy->latches : &hierarchy->registers, frame, object);
        if (hierarchy->boundary)
        {
            assert(hierarchy->boundary->registers.size < UINT32_MAX);
            entry->boundary_owner = (uint32_t)hierarchy->boundary->registers.size;
            sn_blast_register_t* reg = sn_vec_push(sn_blast_register_t, &hierarchy->boundary->registers);
            reg->occurrence = frame->occurrence;
            reg->reg_out = object;
            reg->ci_begin = SN_INVALID_ID;
            reg->co_begin = SN_INVALID_ID;
            for (uint32_t slot = 0; slot < SN_REG_FANIN_COUNT; slot++)
                reg->control_co_begin[slot] = SN_INVALID_ID;
            reg->width = sn_obj_width(module, object);
        }
        if (is_latch)
        {
            hierarchy->stats.abstraction_output_bits += sn_obj_width(module, object);
            hierarchy->stats.abstraction_input_bits += sn_obj_width(module, object);
        }
        else
            hierarchy->stats.flop_bits += sn_obj_width(module, object);
        if (is_latch || hierarchy->options.expose_register_controls)
        {
            const uint32_t slots[] = {SN_REG_CLOCK, SN_REG_ENABLE, SN_REG_SET, SN_REG_RESET, SN_REG_RESET_VALUE};
            for (size_t j = 0; j < sizeof(slots) / sizeof(slots[0]); j++)
            {
                if ((!is_latch && hierarchy->options.mode != SN_BLAST_COMB) ||
                    (!hierarchy->options.probe_all_register_controls &&
                     !sn_blast_reg_control_is_comb_output(module, object, slots[j])))
                    continue;
                sn_obj_id_t fanin = sn_reg_fanin(module, object, (sn_reg_fanin_t)slots[j]);
                if (fanin != SN_INVALID_ID)
                    hierarchy->stats.register_control_bits += sn_obj_width(module, fanin);
            }
        }
    }
    // LOOPs are explicit combinational cut points, including in sampled-cell mode.
    // Word-level merges may have apparent feedback even when each bit is acyclic.
    for (size_t i = 0; i < module->type_objects[SN_LOOP_OUT].size; i++)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_LOOP_OUT], i);
        sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->loops, frame, object);
        if (hierarchy->boundary)
        {
            assert(hierarchy->boundary->loops.size < UINT32_MAX);
            entry->boundary_owner = (uint32_t)hierarchy->boundary->loops.size;
            sn_blast_loop_t* loop = sn_vec_push(sn_blast_loop_t, &hierarchy->boundary->loops);
            loop->occurrence = frame->occurrence;
            loop->loop_out = object;
            loop->co_begin = SN_INVALID_ID;
            loop->width = sn_obj_width(module, object);
        }
        hierarchy->stats.abstraction_output_bits += sn_obj_width(module, object);
        hierarchy->stats.abstraction_input_bits += sn_obj_width(module, object);
    }
    for (size_t i = 0; i < module->type_objects[SN_GATE].size; i++)
    {
        sn_obj_id_t gate = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_GATE], i);
        if (!sn_library_latch_boundary(hierarchy->design->library, sn_obj_gate_id(module, gate)) &&
            !(hierarchy->options.opaque_sequential_gates &&
              sn_library_opaque_boundary_mode(hierarchy->design->library, sn_obj_gate_id(module, gate),
                                              true, hierarchy->options.opaque_multistate_gates)))
            continue;
        sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->abstract_insts, frame, gate);
        uint32_t outputs = sn_gate_output_count(module, gate);
        if (hierarchy->boundary)
        {
            entry->boundary_owner = (uint32_t)hierarchy->boundary->primitives.size;
            sn_blast_primitive_t* primitive = sn_vec_push(sn_blast_primitive_t, &hierarchy->boundary->primitives);
            memset(primitive, 0, sizeof(*primitive));
            primitive->occurrence = frame->occurrence;
            primitive->inst = gate;
            primitive->module = SN_INVALID_ID;
            primitive->output_count = outputs;
            primitive->ci_begin = primitive->co_begin = SN_INVALID_ID;
        }
        hierarchy->stats.abstraction_output_bits += outputs;
        hierarchy->stats.abstraction_input_bits += sn_obj_fanin_count(module, gate);
    }
    for (size_t i = 0; i < module->type_objects[SN_INST].size; i++)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_INST], i);
        const sn_module_t* child = sn_design_get_module_const(hierarchy->design,
                                                               sn_inst_module_id(module, object));
        bool explicit_cut = hierarchy->options.cut_instance &&
            hierarchy->options.cut_instance(hierarchy->options.cut_context, frame, object);
        if (explicit_cut || sn_blast_hier_is_abstract_inst(hierarchy, module, object))
        {
            sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->abstract_insts, frame, object);
            if (hierarchy->boundary)
            {
                assert(hierarchy->boundary->primitives.size < UINT32_MAX);
                entry->boundary_owner = (uint32_t)hierarchy->boundary->primitives.size;
                sn_blast_primitive_t* primitive =
                    sn_vec_push(sn_blast_primitive_t, &hierarchy->boundary->primitives);
                primitive->occurrence = frame->occurrence;
                primitive->inst = object;
                primitive->module = child->id;
                primitive->explicit_cut = explicit_cut;
                primitive->output_count = (uint32_t)child->type_objects[SN_PO].size;
                primitive->ci_begin = SN_INVALID_ID;
                primitive->ci_count = 0;
                primitive->co_begin = SN_INVALID_ID;
                primitive->co_count = 0;
            }
            const char* name = sn_name_get(&hierarchy->design->names, child->name);
            if (strncmp(name, "__sn_DSP", 8) == 0)
                hierarchy->stats.multiplier_count++;
            else if (strncmp(name, "__sn_RAM", 8) == 0 || strncmp(name, "__sn_URAM", 9) == 0)
                hierarchy->stats.memory_count++;
            for (size_t j = 0; j < child->type_objects[SN_PO].size; j++)
            {
                sn_obj_id_t output = sn_vec_at(sn_obj_id_t, &child->type_objects[SN_PO], j);
                hierarchy->stats.abstraction_output_bits += sn_obj_width(child, output);
            }
            for (uint32_t j = 0; j < sn_obj_fanin_count(module, object); j++)
                hierarchy->stats.abstraction_input_bits += sn_obj_width(module, sn_obj_fanin(module, object, j));
        }
        else
        {
            sn_blast_plan_t* child_plan = plan ? plan->children[i] : NULL;
            if (child_plan)
                frame->children[object] = hierarchy->cache->attach(frame, object, child_plan);
            if (!frame->children[object] && !hierarchy->hash.failed)
                frame->children[object] =
                    sn_blast_hier_build_frame(hierarchy, child->id, frame->occurrence, object, frame, child_plan);
        }
    }
    if (hierarchy->options.abstract_mul_operators)
        for (sn_obj_id_t object = 0; object < module->obj_types.size; ++object)
            if (sn_obj_type(module, object) == SN_MUL)
            {
                sn_blast_hier_object_t* entry = sn_blast_hier_add_object(&hierarchy->abstract_insts, frame, object);
                if (hierarchy->boundary)
                {
                    entry->boundary_owner = (uint32_t)hierarchy->boundary->primitives.size;
                    sn_blast_primitive_t* primitive =
                        sn_vec_push(sn_blast_primitive_t, &hierarchy->boundary->primitives);
                    memset(primitive, 0, sizeof(*primitive));
                    primitive->occurrence = frame->occurrence;
                    primitive->inst = object;
                    primitive->module = SN_INVALID_ID;
                    primitive->output_count = 1;
                    primitive->ci_begin = primitive->co_begin = SN_INVALID_ID;
                }
                hierarchy->stats.multiplier_count++;
                hierarchy->stats.abstraction_output_bits += sn_obj_width(module, object);
                for (uint32_t k = 0; k < sn_obj_fanin_count(module, object); ++k)
                    hierarchy->stats.abstraction_input_bits += sn_obj_width(module, sn_obj_fanin(module, object, k));
            }
    hierarchy->active_modules[active] = 0;
    return frame;
}

static inline int* sn_blast_hier_eval_inst(sn_blast_ctx_t* context, sn_obj_id_t object)
{
    // sn_blast_eval() caches this result on the parent SN_INST or SN_FAN object, while the child PO evaluation below
    // is cached in the child occurrence frame. Thus each used output cone is built once per instance occurrence;
    // subsequent fanouts neither re-enter the child nor rebuild its logic. Unused outputs remain unexpanded.
    sn_blast_hier_frame_t* frame = (sn_blast_hier_frame_t*)context->special_data;
    const sn_module_t* module = context->module;
    sn_obj_type_t type = sn_obj_type(module, object);
    if (type == SN_PI)
    {
        assert(frame->parent && frame->parent_inst != SN_INVALID_ID);
        uint32_t port = sn_obj_data(module, object);
        sn_obj_id_t parent_fanin = sn_obj_fanin(frame->parent->blast.module, frame->parent_inst, port);
        assert(sn_obj_width(module, object) == sn_obj_width(frame->parent->blast.module, parent_fanin));
        int* source = sn_blast_eval(&frame->parent->blast, parent_fanin);
        int* result = sn_blast_alloc_bits(sn_obj_width(module, object));
        sn_blast_copy(result, source, sn_obj_width(module, object));
        return result;
    }
    sn_obj_id_t inst = type == SN_INST ? object : sn_fan_inst_id(module, object);
    uint32_t output_index = type == SN_INST ? 0 : sn_fan_output_index(module, object);
    sn_blast_hier_frame_t* child = frame->children[inst];
    assert(child); // Abstract insts have their output bits pre-seeded as CIs.
    if (!child->blast.module)
        return frame->hierarchy->cache->output(child, output_index);
    const sn_module_t* child_module = child->blast.module;
    assert(output_index < child_module->type_objects[SN_PO].size);
    sn_obj_id_t child_po = sn_vec_at(sn_obj_id_t, &child_module->type_objects[SN_PO], output_index);
    int* source = sn_blast_eval(&child->blast, child_po);
    uint32_t width = sn_obj_width(module, object);
    assert(width == sn_obj_width(child_module, child_po));
    int* result = sn_blast_alloc_bits(width);
    sn_blast_copy(result, source, width);
    return result;
}

static inline int sn_blast_hier_ci(sn_blast_hier_t* hierarchy)
{
    const sn_blast_target_t* target = hierarchy->hash.target;
    if (!target) return Mini_AigCreatePi(hierarchy->aig);
    if (hierarchy->hash.failed) return 0;
    return sn_blast_checked_lit(&hierarchy->hash, target->append_ci(target->data));
}

static inline void sn_blast_hier_co(sn_blast_hier_t* hierarchy, int lit)
{
    const sn_blast_target_t* target = hierarchy->hash.target;
    if (!target) Mini_AigCreatePo(hierarchy->aig, lit);
    else if (!hierarchy->hash.failed)
        sn_blast_checked_lit(&hierarchy->hash, target->append_co(target->data, lit));
}

static inline void sn_blast_hier_seed_object(sn_blast_hier_frame_t* frame, sn_obj_id_t object, bool invert)
{
    const sn_module_t* module = frame->blast.module;
    uint32_t width = sn_obj_width(module, object);
    assert(!frame->blast.bits[object]);
    frame->blast.bits[object] = sn_blast_alloc_bits(width);
    for (uint32_t bit = 0; bit < width; bit++)
    {
        int input = sn_blast_hier_ci(frame->hierarchy) ^ (int)invert;
        if (frame->blast.options.port_constant)
        {
            int value = frame->blast.options.port_constant(frame->blast.options.port_context, module, object, bit);
            if (value >= 0) input = value;
        }
        frame->blast.bits[object][bit] = input;
    }
    frame->blast.state[object] = 2;
    if (frame->blast.options.observe_object)
        frame->blast.options.observe_object(frame->blast.options.observe_context, module, object, frame->blast.aig,
                                              frame->blast.bits[object], width);
}

// ---------------------------------------------------------------------------------------------------------------
// Canonical boundary names. A boundary bit is named after its hierarchical owner and pin rather than its position,
// so the CIs/COs of a blast taken before and after @put (or after any transformation that keeps the boundary) can be
// matched by name, for example by ABC's `cec` command. Instance paths use '.', pins use '/', and bits use [b].
// Unnamed objects fall back to type-and-ID names, which are reported as non-canonical because IDs change.

typedef struct sn_blast_name_t
{
    char* text;
    size_t size;
    size_t capacity;
} sn_blast_name_t;

static inline void sn_blast_name_append(sn_blast_name_t* name, const char* text)
{
    size_t length = strlen(text);
    if (name->size + length + 1 > name->capacity)
    {
        size_t capacity = name->capacity ? name->capacity : 64;
        while (name->size + length + 1 > capacity)
            capacity *= 2;
        name->text = (char*)realloc(name->text, capacity);
        assert(name->text);
        name->capacity = capacity;
    }
    memcpy(name->text + name->size, text, length + 1);
    name->size += length;
}

static inline void sn_blast_name_append_number(sn_blast_name_t* name, const char* prefix, uint32_t number)
{
    char text[32];
    snprintf(text, sizeof(text), "%s%u", prefix, number);
    sn_blast_name_append(name, text);
}

static inline void sn_blast_name_append_bit(sn_blast_name_t* name, uint32_t bit)
{
    char text[14], *p = text + sizeof(text);
    *--p = 0;
    *--p = ']';
    do { *--p = (char)('0' + bit % 10); bit /= 10; } while (bit);
    *--p = '[';
    sn_blast_name_append(name, p);
}

static inline void sn_blast_name_object(const sn_module_t* module, sn_obj_id_t object, const char* fallback,
                                        sn_blast_name_t* name, bool* canonical)
{
    if (sn_obj_name_id(module, object) != SN_INVALID_ID)
        sn_blast_name_append(name, sn_obj_name(module, object));
    else
    {
        sn_blast_name_append_number(name, fallback, object);
        *canonical = false;
    }
}

/**Function*************************************************************

  Synopsis    [Appends the dotted path from the root to an occurrence.]

  Description [A source path requires an SEC annotation at each step.
               A physical path can use a generated instance name.]

***********************************************************************/
static inline void sn_blast_append_occurrence_path(const sn_design_t* design, const sn_blast_boundary_t* boundary,
                                                   uint32_t occurrence, sn_blast_name_t* name, bool* canonical,
                                                   bool source_only)
{
    sn_vec_t chain;
    sn_vec_init(&chain);
    while (occurrence != 0 && occurrence < boundary->occurrences.size)
    {
        *sn_vec_push(uint32_t, &chain) = occurrence;
        occurrence = sn_vec_at(sn_blast_occurrence_t, &boundary->occurrences, occurrence).parent_occurrence;
    }
    for (size_t i = chain.size; i-- > 0;)
    {
        const sn_blast_occurrence_t* entry =
            &sn_vec_at(sn_blast_occurrence_t, &boundary->occurrences, sn_vec_at(uint32_t, &chain, i));
        const sn_module_t* parent = sn_design_get_module_const(
            design, sn_vec_at(sn_blast_occurrence_t, &boundary->occurrences, entry->parent_occurrence).module);
        if (source_only)
        {
            const char* path = sn_module_sec_instance_path(parent, entry->parent_inst);
            if (!path)
            {
                *canonical = false;
                break;
            }
            sn_blast_name_append(name, path);
        }
        else
            sn_blast_name_object(parent, entry->parent_inst, "inst", name, canonical);
        sn_blast_name_append(name, ".");
    }
    sn_vec_destroy(&chain);
}

/**Function*************************************************************

  Synopsis    [Appends the physical instance path, empty at the root.]

***********************************************************************/
static inline void sn_blast_occurrence_path(const sn_design_t* design, const sn_blast_boundary_t* boundary,
                                            uint32_t occurrence, sn_blast_name_t* name, bool* canonical)
{
    sn_blast_append_occurrence_path(design, boundary, occurrence, name, canonical, false);
}

/**Function*************************************************************

  Synopsis    [Appends a gate pin or instance port bit to its owner path.]

***********************************************************************/
static inline void sn_blast_owner_pin_name(const sn_design_t* design, const sn_module_t* module, sn_obj_id_t owner,
                                           bool is_output, uint32_t port, uint32_t bit, sn_blast_name_t* name,
                                           bool* canonical, const sn_name_id_t* state_names)
{
    bool gate = sn_obj_type(module, owner) == SN_GATE;
    // A local output-port alias disappears when the cell is promoted.
    // Use the same logical owner for the opaque pins on both sides of @put.
    sn_name_id_t id = gate && state_names ? state_names[owner] : SN_INVALID_ID;
    const char* logical = id < SN_INVALID_ID - 1 ? sn_name_get(&design->names, id) : NULL;
    if (logical && sn_obj_name_id(module, owner) != SN_INVALID_ID &&
        sn_state_port_alias(module, id, logical, sn_obj_name(module, owner)))
        sn_blast_name_append(name, logical);
    else
        sn_blast_name_object(module, owner, gate ? "gate" : "inst", name, canonical);
    sn_blast_name_append(name, "/");
    if (gate)
    {
        const char* pin = design->library ? sn_library_pin_name(design->library, sn_obj_gate_id(module, owner),
                                                                is_output ? SN_LIB_OUTPUT : SN_LIB_INPUT, port)
                                          : NULL;
        if (pin)
            sn_blast_name_append(name, pin);
        else
            sn_blast_name_append_number(name, is_output ? "out" : "in", port);
        return;
    }
    const sn_module_t* child = sn_design_get_module_const(design, sn_inst_module_id(module, owner));
    sn_obj_id_t port_object = sn_vec_at(sn_obj_id_t, &child->type_objects[is_output ? SN_PO : SN_PI], port);
    sn_blast_name_object(child, port_object, is_output ? "po" : "pi", name, canonical);
    sn_blast_name_append_bit(name, bit);
}

/**Function*************************************************************

  Synopsis    [Derives a bit name from a named signal or driver.]

  Description [Follow slices, buffers, casts, concatenations and unnamed
               loops to a named signal or an output pin. Return false
               without appending a name if no such driver exists.]

***********************************************************************/
static inline bool sn_blast_signal_name(const sn_design_t* design, const sn_module_t* module, sn_obj_id_t object,
                                        uint32_t bit, sn_blast_name_t* name, bool* canonical, unsigned depth)
{
    if (object == SN_INVALID_ID || depth > 64)
        return false;
    if (sn_obj_name_id(module, object) != SN_INVALID_ID)
    {
        sn_blast_name_append(name, sn_obj_name(module, object));
        sn_blast_name_append_bit(name, bit);
        return true;
    }
    sn_obj_type_t type = sn_obj_type(module, object);
    if (type == SN_FAN)
    {
        sn_obj_id_t owner = sn_fan_owner(module, object);
        sn_obj_type_t owner_type = sn_obj_type(module, owner);
        if (owner_type != SN_GATE && owner_type != SN_INST)
            return false;
        sn_blast_owner_pin_name(design, module, owner, true, sn_fan_output_index(module, object),
                                bit, name, canonical, NULL);
        return true;
    }
    if (type == SN_GATE || type == SN_INST)
    {
        sn_blast_owner_pin_name(design, module, object, true, 0, bit, name, canonical, NULL);
        return true;
    }
    if (type == SN_SLICE)
    {
        sn_slice_info_t info = sn_obj_slice_info(module, object);
        int64_t index = info.left_index >= info.right_index ? (int64_t)info.right_index + bit
                                                             : (int64_t)info.right_index - bit;
        if (index < 0)
            return false;
        return sn_blast_signal_name(design, module, sn_obj_fanin(module, object, 0), (uint32_t)index, name,
                                    canonical, depth + 1);
    }
    if (type == SN_BUF || type == SN_CAST || type == SN_POS)
    {
        sn_obj_id_t fanin = sn_obj_fanin(module, object, 0);
        if (fanin == SN_INVALID_ID || bit >= sn_obj_width(module, fanin))
            return false;
        return sn_blast_signal_name(design, module, fanin, bit, name, canonical, depth + 1);
    }
    if (type == SN_CONCAT)
    {
        for (uint32_t i = 0; i < sn_obj_fanin_count(module, object); i++)
        {
            sn_obj_id_t fanin = sn_obj_fanin(module, object, i);
            uint32_t width = fanin == SN_INVALID_ID ? 0 : sn_obj_width(module, fanin);
            if (bit < width)
                return sn_blast_signal_name(design, module, fanin, bit, name, canonical, depth + 1);
            bit -= width;
        }
        return false;
    }
    if (type == SN_LOOP_OUT)
        return sn_blast_signal_name(design, module, sn_obj_fanin(module, sn_obj_pair_in(module, object), 0), bit,
                                    name, canonical, depth + 1);
    return false;
}

// Appends the canonical base name of a loop pair: its own name, or "loop:" followed by the canonical name of bit 0
// of its driver. The same rule names reconstructed loops, so blasts before and after @put agree.
static inline void sn_blast_loop_base_name(const sn_design_t* design, const sn_module_t* module,
                                           sn_obj_id_t loop_out, sn_blast_name_t* name, bool* canonical)
{
    if (sn_obj_name_id(module, loop_out) != SN_INVALID_ID)
    {
        sn_blast_name_append(name, sn_obj_name(module, loop_out));
        return;
    }
    size_t size = name->size;
    sn_blast_name_append(name, "loop:");
    if (sn_blast_signal_name(design, module, sn_obj_fanin(module, sn_obj_pair_in(module, loop_out), 0), 0, name,
                             canonical, 0))
        return;
    name->size = size;
    name->text[size] = '\0';
    sn_blast_name_append_number(name, "loop", loop_out);
    *canonical = false;
}

static const char* const sn_blast_reg_slot_names[SN_REG_FANIN_COUNT] = {"d", "clock", "enable", "set", "reset",
                                                                        "init", "mask", "reset_value"};

/**Function*************************************************************

  Synopsis    [Allocates a boundary name using optional module name maps.]

  Description [Cache state layouts by module when maps are supplied. Clear
               the canonical flag when a fallback name is needed. The caller
               frees the returned name and any cached maps. With a prefix
               the caller owns one reusable buffer and the returned name
               is borrowed until the next bit.]

***********************************************************************/
static inline char* sn_blast_boundary_bit_name_buf(const sn_design_t* design, const sn_blast_boundary_t* boundary,
                                                       const sn_blast_boundary_bit_t* bit, bool* canonical,
                                                       sn_name_id_t** maps, sn_blast_name_t* prefix)
{
    sn_blast_name_t name = {NULL, 0, 0};
    bool ok = true;
    uint32_t occurrence = bit->signal.occurrence;
    const sn_module_t* module =
        occurrence < boundary->occurrences.size
            ? sn_design_get_module_const(design,
                                         sn_vec_at(sn_blast_occurrence_t, &boundary->occurrences, occurrence).module)
            : NULL;
    if (prefix) name = *prefix;
    if (!module)
    {
        name.size = 0;
        sn_blast_name_append_number(&name, "bit", bit->signal.object);
        sn_blast_name_append_bit(&name, bit->signal.bit);
        *canonical = false;
        if (prefix)
        {
            *prefix = name;
            prefix->size = 0;
        }
        return name.text;
    }
    if (!prefix) sn_blast_occurrence_path(design, boundary, occurrence, &name, &ok);
    const sn_name_id_t* names = NULL;
    if (maps && (bit->kind == SN_BLAST_BOUNDARY_REG_INPUT || bit->kind == SN_BLAST_BOUNDARY_REG_OUTPUT ||
                 bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_INPUT || bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT))
    {
        if (!maps[module->id])
            maps[module->id] = sn_module_state_name_map(module);
        names = maps[module->id];
        if (!names)
            ok = false;
    }
    switch (bit->kind)
    {
    case SN_BLAST_BOUNDARY_TOP_PI:
    case SN_BLAST_BOUNDARY_TOP_PO:
        sn_blast_name_object(module, bit->signal.object, bit->kind == SN_BLAST_BOUNDARY_TOP_PI ? "pi" : "po", &name,
                             &ok);
        sn_blast_name_append_bit(&name, bit->signal.bit);
        break;
    case SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT:
    case SN_BLAST_BOUNDARY_PRIMITIVE_INPUT:
        if (bit->owner < boundary->primitives.size)
        {
            const sn_blast_primitive_t* entry = &sn_vec_at(sn_blast_primitive_t, &boundary->primitives, bit->owner);
            if (sn_obj_type(module, entry->inst) == SN_MUL)
            {
                sn_blast_name_object(module, entry->inst, "mul", &name, &ok);
                sn_blast_name_append_number(&name,
                    bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT ? "/result" : "/operand", bit->port);
                sn_blast_name_append_bit(&name, bit->signal.bit);
                break;
            }
            sn_blast_owner_pin_name(design, module, entry->inst, bit->kind == SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT,
                                    bit->port, bit->signal.bit, &name, &ok, names);
        }
        else
        {
            sn_blast_name_append_number(&name, "primitive", bit->signal.object);
            sn_blast_name_append_bit(&name, bit->signal.bit);
            ok = false;
        }
        break;
    case SN_BLAST_BOUNDARY_REG_OUTPUT:
    case SN_BLAST_BOUNDARY_REG_INPUT:
    case SN_BLAST_BOUNDARY_REG_CONTROL:
        if (bit->owner < boundary->registers.size)
        {
            const sn_blast_register_t* entry = &sn_vec_at(sn_blast_register_t, &boundary->registers, bit->owner);
            sn_blast_name_object(module, entry->reg_out, "reg", &name, &ok);
            if (bit->kind == SN_BLAST_BOUNDARY_REG_INPUT)
                sn_blast_name_append(&name, "/d");
            else if (bit->kind == SN_BLAST_BOUNDARY_REG_CONTROL)
            {
                sn_blast_name_append(&name, "/");
                sn_blast_name_append(&name, bit->port < SN_REG_FANIN_COUNT ? sn_blast_reg_slot_names[bit->port]
                                                                            : "control");
            }
            if (names && sn_obj_name_id(module, entry->reg_out) != SN_INVALID_ID)
            {
                char* label = sn_register_bit_name(module, entry->reg_out, names, bit->signal.bit);
                if (label)
                    sn_blast_name_append(&name, label + strlen(sn_obj_name(module, entry->reg_out)));
                else
                {
                    ok = false;
                    sn_blast_name_append_bit(&name, bit->signal.bit);
                }
                free(label);
            }
            else
                sn_blast_name_append_bit(&name, bit->signal.bit);
        }
        else
        {
            sn_blast_name_append_number(&name, "reg", bit->signal.object);
            sn_blast_name_append_bit(&name, bit->signal.bit);
            ok = false;
        }
        break;
    case SN_BLAST_BOUNDARY_LOOP_OUTPUT:
    case SN_BLAST_BOUNDARY_LOOP_INPUT:
        if (bit->owner < boundary->loops.size)
        {
            const sn_blast_loop_t* entry = &sn_vec_at(sn_blast_loop_t, &boundary->loops, bit->owner);
            sn_blast_loop_base_name(design, module, entry->loop_out, &name, &ok);
            if (bit->kind == SN_BLAST_BOUNDARY_LOOP_INPUT)
                sn_blast_name_append(&name, "/d");
            sn_blast_name_append_bit(&name, bit->port);
        }
        else
        {
            sn_blast_name_append_number(&name, "loop", bit->signal.object);
            sn_blast_name_append_bit(&name, bit->signal.bit);
            ok = false;
        }
        break;
    case SN_BLAST_BOUNDARY_GATE_STATE:
    case SN_BLAST_BOUNDARY_GATE_NEXT:
        sn_blast_name_object(module, bit->signal.object, "gate", &name, &ok);
        sn_blast_name_append(&name, bit->kind == SN_BLAST_BOUNDARY_GATE_STATE ? "/state" : "/next");
        sn_blast_name_append_bit(&name, bit->port);
        break;
    case SN_BLAST_BOUNDARY_MEMORY_OUTPUT:
        sn_blast_name_object(module, bit->signal.object, "mem", &name, &ok);
        sn_blast_name_append_number(&name, "/read", bit->port);
        sn_blast_name_append_bit(&name, bit->signal.bit);
        break;
    case SN_BLAST_BOUNDARY_MEMORY_INPUT:
    default:
        // The memory owner is not recorded on its input bits; @put rejects generic memories anyway.
        sn_blast_name_append_number(&name, "memory_input", bit->signal.object);
        sn_blast_name_append_number(&name, "/port", bit->port);
        sn_blast_name_append_bit(&name, bit->signal.bit);
        ok = false;
        break;
    }
    if (!ok)
        *canonical = false;
    if (prefix)
    {
        prefix->text = name.text;
        prefix->capacity = name.capacity;
    }
    return name.text;
}

static inline char* sn_blast_boundary_bit_name_indexed(const sn_design_t* design, const sn_blast_boundary_t* boundary,
                                                       const sn_blast_boundary_bit_t* bit, bool* canonical,
                                                       sn_name_id_t** maps)
{
    return sn_blast_boundary_bit_name_buf(design, boundary, bit, canonical, maps, NULL);
}

/**Function*************************************************************

  Synopsis    [Allocates a boundary name without looking up state layouts.]

***********************************************************************/
static inline char* sn_blast_boundary_bit_name(const sn_design_t* design, const sn_blast_boundary_t* boundary,
                                               const sn_blast_boundary_bit_t* bit, bool* canonical)
{
    return sn_blast_boundary_bit_name_indexed(design, boundary, bit, canonical, NULL);
}

static inline void sn_blast_boundary_add_bit(sn_blast_hier_t* hierarchy, bool is_ci,
                                              sn_blast_boundary_kind_t kind, sn_blast_hier_frame_t* frame,
                                              sn_obj_id_t object, uint32_t bit, uint32_t owner, uint32_t port)
{
    if (!hierarchy->boundary)
        return;
    sn_vec_t* bits = is_ci ? &hierarchy->boundary->cis : &hierarchy->boundary->cos;
    sn_blast_boundary_bit_t* entry = sn_vec_push(sn_blast_boundary_bit_t, bits);
    entry->kind = kind;
    entry->signal.occurrence = frame->occurrence;
    entry->signal.object = object;
    entry->signal.bit = bit;
    entry->owner = owner;
    entry->port = port;
}

static inline void sn_blast_hier_seed_abstract_inst(sn_blast_hier_object_t occurrence)
{
    if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT)) return;
    const sn_module_t* module = occurrence.frame->blast.module;
    sn_obj_id_t inst = occurrence.object;
    bool is_mul = sn_obj_type(module, inst) == SN_MUL;
    uint32_t output_count = is_mul ? 1 : sn_owner_output_count(module, inst);
    sn_blast_primitive_t* primitive = NULL;
    if (occurrence.frame->hierarchy->boundary)
    {
        primitive = &sn_vec_at(sn_blast_primitive_t, &occurrence.frame->hierarchy->boundary->primitives,
                               occurrence.boundary_owner);
        // The boundary vector is the running CI count. Mini_AigPiNum() scans the whole manager and must not be used
        // here because this routine is called once per primitive occurrence.
        primitive->ci_begin = (uint32_t)occurrence.frame->hierarchy->boundary->cis.size;
    }
    for (uint32_t i = 0; i < output_count; i++)
    {
        sn_obj_id_t output = is_mul ? inst : sn_owner_output(module, inst, i);
        sn_blast_hier_seed_object(occurrence.frame, output, false);
        for (uint32_t bit = 0; bit < sn_obj_width(module, output); bit++)
            sn_blast_boundary_add_bit(occurrence.frame->hierarchy, true,
                                      SN_BLAST_BOUNDARY_PRIMITIVE_OUTPUT, occurrence.frame, output, bit,
                                      occurrence.boundary_owner, i);
    }
    if (primitive)
        primitive->ci_count = (uint32_t)occurrence.frame->hierarchy->boundary->cis.size - primitive->ci_begin;
}

static inline void sn_blast_hier_emit_memory_inputs(sn_blast_hier_object_t occurrence)
{
    if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_MEMORY_INPUT)) return;
    const sn_module_t* module = occurrence.frame->blast.module;
    sn_obj_type_t type = sn_obj_type(module, occurrence.object);
    uint32_t first = type == SN_MEM_READ ? (uint32_t)SN_MEM_READ_CLOCK : (uint32_t)SN_MEM_WRITE_CLOCK;
    uint32_t count = type == SN_MEM_READ ? (uint32_t)SN_MEM_READ_FANIN_COUNT
                                         : (uint32_t)SN_MEM_WRITE_FANIN_COUNT;
    for (uint32_t slot = first; slot < count; slot++)
    {
        sn_obj_id_t fanin = sn_obj_fanin(module, occurrence.object, slot);
        if (fanin == SN_INVALID_ID)
            continue;
        int* bits = sn_blast_eval(&occurrence.frame->blast, fanin);
        for (uint32_t bit = 0; bit < sn_obj_width(module, fanin); bit++)
        {
            sn_blast_hier_co(occurrence.frame->hierarchy, bits[bit]);
            sn_blast_boundary_add_bit(occurrence.frame->hierarchy, false, SN_BLAST_BOUNDARY_MEMORY_INPUT,
                                      occurrence.frame, fanin, bit, SN_INVALID_ID, slot);
        }
    }
}

static inline void sn_blast_hier_emit_register_controls(sn_blast_hier_object_t occurrence)
{
    if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_REG_CONTROL)) return;
    sn_blast_hier_t* hierarchy = occurrence.frame->hierarchy;
    const sn_module_t* module = occurrence.frame->blast.module;
    bool is_latch = (sn_obj_reg_flags(module, occurrence.object) & SN_REG_LATCH) != 0;
    if (!is_latch && (!hierarchy->options.expose_register_controls || hierarchy->options.mode != SN_BLAST_COMB))
        return;
    const uint32_t slots[] = {SN_REG_CLOCK, SN_REG_ENABLE, SN_REG_SET, SN_REG_RESET, SN_REG_RESET_VALUE};
    for (size_t i = 0; i < sizeof(slots) / sizeof(slots[0]); i++)
    {
        uint32_t slot = slots[i];
        if (!hierarchy->options.probe_all_register_controls &&
            !sn_blast_reg_control_is_comb_output(module, occurrence.object, slot))
            continue;
        sn_obj_id_t fanin = sn_reg_fanin(module, occurrence.object, (sn_reg_fanin_t)slot);
        if (fanin == SN_INVALID_ID)
            continue;
        int* bits = sn_blast_eval(&occurrence.frame->blast, fanin);
        if (hierarchy->boundary)
            sn_vec_at(sn_blast_register_t, &hierarchy->boundary->registers,
                      occurrence.boundary_owner).control_co_begin[slot] =
                (uint32_t)hierarchy->boundary->cos.size;
        for (uint32_t bit = 0; bit < sn_obj_width(module, fanin); bit++)
        {
            sn_blast_hier_co(occurrence.frame->hierarchy, bits[bit]);
            sn_blast_boundary_add_bit(hierarchy, false, SN_BLAST_BOUNDARY_REG_CONTROL, occurrence.frame,
                                      fanin, bit, occurrence.boundary_owner, slot);
        }
    }
}

// Constructs the edge-triggered next-state function. Synchronous reset has
// highest priority, followed by synchronous set, enable, and the raw data input,
// matching the SN Verilog writer. Clock and asynchronous controls deliberately
// remain outside the sequential AIG transition relation.
static inline int* sn_blast_hier_reg_next(sn_blast_hier_object_t occurrence)
{
    sn_blast_ctx_t* context = &occurrence.frame->blast;
    const sn_module_t* module = context->module;
    sn_obj_id_t reg_out = occurrence.object;
    sn_obj_id_t reg_in = sn_obj_pair_in(module, reg_out);
    sn_obj_id_t data = sn_obj_fanin(module, reg_in, 0);
    uint32_t width = sn_obj_width(module, reg_out);
    uint32_t flags = sn_obj_reg_flags(module, reg_out);
    int* source = sn_blast_eval(context, data);
    int* result = sn_blast_alloc_bits(width);
    sn_blast_copy(result, source, width);

    sn_obj_id_t enable = sn_reg_fanin(module, reg_out, SN_REG_ENABLE);
    if (enable != SN_INVALID_ID)
    {
        int control = sn_blast_eval(context, enable)[0];
        int* state = sn_blast_eval(context, reg_out);
        for (uint32_t bit = 0; bit < width; bit++)
            result[bit] = sn_blast_mux_lit(context, control, result[bit], state[bit]);
    }

    sn_obj_id_t set = sn_reg_fanin(module, reg_out, SN_REG_SET);
    if (set != SN_INVALID_ID && !(flags & SN_REG_SET_ASYNC))
    {
        int control = sn_blast_eval(context, set)[0];
        if (flags & SN_REG_SET_NEGEDGE)
            control = Mini_AigLitNot(control);
        for (uint32_t bit = 0; bit < width; bit++)
            result[bit] = sn_blast_mux_lit(context, control, Mini_AigLitConst1(), result[bit]);
    }

    sn_obj_id_t reset = sn_reg_fanin(module, reg_out, SN_REG_RESET);
    if (reset != SN_INVALID_ID && !(flags & SN_REG_RESET_ASYNC))
    {
        int control = sn_blast_eval(context, reset)[0];
        if (flags & SN_REG_RESET_NEGEDGE)
            control = Mini_AigLitNot(control);
        sn_obj_id_t value = sn_reg_fanin(module, reg_out, SN_REG_RESET_VALUE);
        int* reset_bits = value == SN_INVALID_ID ? NULL : sn_blast_eval(context, value);
        for (uint32_t bit = 0; bit < width; bit++)
            result[bit] = sn_blast_mux_lit(context, control,
                                      reset_bits ? reset_bits[bit] : Mini_AigLitConst0(), result[bit]);
    }
    return result;
}

// Verification cut order follows dependency DFS, independently of source-ordered state enumeration.
static inline void sn_blast_hier_rank_cuts(sn_blast_hier_frame_t* frame, uint64_t* next, sn_vec_t* orders)
{
    const sn_module_t* module = frame->blast.module;
    frame->verification_order = (uint64_t*)calloc(module->obj_types.size, sizeof(uint64_t));
    assert(frame->verification_order);
    sn_vec_t* order = &orders[module->id];
    if (!order->data)
        *order = sn_module_topo_order(module);
    for (size_t i = 0; i < order->size; ++i)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, order, i);
        if (frame->children[object])
            sn_blast_hier_rank_cuts(frame->children[object], next, orders);
        frame->verification_order[object] = (*next)++;
    }
}

static inline int sn_blast_hier_compare_order(const void* a, const void* b)
{
    uint64_t x = ((const sn_blast_hier_object_t*)a)->order;
    uint64_t y = ((const sn_blast_hier_object_t*)b)->order;
    if (x == y)
    {
        uint32_t u = ((const sn_blast_hier_object_t*)a)->port_order;
        uint32_t v = ((const sn_blast_hier_object_t*)b)->port_order;
        return (u > v) - (u < v);
    }
    return (x > y) - (x < y);
}

static inline void sn_blast_hier_destroy_frame(sn_blast_hier_frame_t* frame)
{
    if (!frame->blast.module) { free(frame); return; }
    for (sn_obj_id_t object = 0; object < frame->blast.module->obj_types.size; object++)
    {
        if (frame->children[object])
            sn_blast_hier_destroy_frame(frame->children[object]);
        free(frame->blast.bits[object]);
        if (frame->blast.gate_state) free(frame->blast.gate_state[object]);
    }
    free(frame->blast.bits);
    free(frame->blast.state);
    free(frame->blast.gate_state);
    free(frame->blast.cycle_bits);
    free(frame->blast.gate_scratch);
    free(frame->children);
    free(frame->verification_order);
    free(frame);
}

/**Function*************************************************************

  Synopsis    [Checks the reachable gate functions once per extraction.]

***********************************************************************/
static inline bool sn_blast_hier_preflight(const sn_design_t* design, sn_module_id_t top_module_id,
                                            sn_blast_options_t options, bool* sampled)
{
    // Compile once per attached library, never once per occurrence. Reject
    // absent/unsupported semantics before emitting any nodes or boundary state.
    if (design->library && !sn_library_compile(design->library))
        return false;
    // Abstract instances are not entered, so only the selected module is seen.
    size_t slots = options.abstract_instances ? 1 : design->modules.size;
    uint8_t* gate_seen = (uint8_t*)calloc(slots, 1);
    sn_module_id_t* gate_pending = (sn_module_id_t*)malloc(slots * sizeof(*gate_pending));
    if (!gate_seen || !gate_pending)
    {
        free(gate_seen); free(gate_pending);
        return false;
    }
    size_t gate_pending_count = 1;
    gate_pending[0] = top_module_id;
    gate_seen[options.abstract_instances ? 0 : top_module_id] = 1;
    bool gates_supported = true;
    bool sampled_cells = false, word_state = false;
    while (gate_pending_count && gates_supported)
    {
        const sn_module_t* module = sn_design_get_module_const(design, gate_pending[--gate_pending_count]);
        word_state |= module->type_objects[SN_REG_OUT].size != 0 || module->type_objects[SN_MEM_OUT].size != 0;
        if (!options.abstract_instances)
            for (size_t ii = 0; ii < module->type_objects[SN_INST].size; ii++)
            {
                sn_module_id_t child = sn_inst_module_id(module, sn_vec_at(sn_obj_id_t, &module->type_objects[SN_INST], ii));
                if (!gate_seen[child] && (!options.verification_modules || options.verification_modules[child]))
                {
                    gate_seen[child] = 1;
                    gate_pending[gate_pending_count++] = child;
                }
            }
        for (size_t gi = 0; gi < module->type_objects[SN_GATE].size; gi++)
        {
            sn_obj_id_t gate = sn_vec_at(sn_obj_id_t, &module->type_objects[SN_GATE], gi);
            uint32_t cell = sn_obj_gate_id(module, gate);
            if (sn_library_latch_boundary(design->library, cell) ||
                (options.opaque_sequential_gates &&
                 sn_library_opaque_boundary_mode(design->library, cell, true, options.opaque_multistate_gates)))
                continue;
            if (design->library && cell < design->library->cell_count)
                sampled_cells |= sn_expr_check(&design->library->transitions[cell]);
            if (!design->library || cell >= design->library->cell_count ||
                !sn_expr_check(&design->library->functions[cell]))
            {
                fprintf(stderr, "SN blast: gate '%s' has no supported bound function (cell ID %u).\n",
                        sn_obj_name_id(module, gate) != SN_INVALID_ID ? sn_obj_name(module, gate) : "unnamed", cell);
                if (design->library && cell < design->library->cell_count)
                    fprintf(stderr, "SN blast: %s: %s.\n",
                            sn_library_cell_name(design->library, cell),
                            design->library->cells[cell].unsupported_reason);
                gates_supported = false;
                break;
            }
        }
    }
    free(gate_pending); free(gate_seen);
    if (!gates_supported)
        return false;
    if (sampled_cells && word_state) {
        fprintf(stderr, "SN blast: cannot mix sampled Liberty FFs with clock-abstracted SN state.\n");
        return false;
    }
    if (sampled_cells && options.abstract_instances) {
        fprintf(stderr, "SN blast: sampled Liberty FFs do not support partition reconstruction yet.\n");
        return false;
    }
    *sampled = sampled_cells;
    return true;
}

// Derive one flat AIG directly from a hierarchical SN design. The first
// walk creates an evaluation frame per occurrence and counts terminals.
// The second binds child PIs to parent literals and evaluates CO cones on
// demand, sharing ANDs across instances. In both GIA and MiniAIG, all CIs
// precede the ANDs, all COs follow them, and flop terminals come last.
//
// The boundary variant fills an initialized, empty descriptor whose stable
// occurrence/object/bit references survive destruction of the temporary frames.
// In combinational mode, synchronous enable/set/reset inputs become side COs
// before the raw register-data COs; clock and asynchronous controls are omitted.
// In sequential mode these synchronous controls are folded into the effective D
// function instead. The caller releases the descriptor with
// sn_blast_boundary_destroy().
static inline bool sn_design_blast_hier_into(const sn_design_t* design, sn_module_id_t top_module_id,
                                             sn_blast_options_t options, sn_blast_hier_stats_t* returned_stats,
                                             sn_blast_boundary_t* boundary, Mini_Aig_t* aig,
                                             sn_blast_target_t* target)
{
    assert((aig != NULL) != (target != NULL));
    assert(!target || (boundary && !options.simple_aig && !options.observe_object));
    assert(design && top_module_id < design->modules.size);
    if (options.flatten_latch_modules &&
        (options.mode != SN_BLAST_COMB || !options.probe_all_register_controls || !boundary))
        return false;
    sn_blast_cache_t* cache = target ? target->cache : NULL;
    bool sampled_cells = cache && cache->sampled_cells;
    if (!cache && !sn_blast_hier_preflight(design, top_module_id, options, &sampled_cells))
        return false;
    sn_blast_hier_t hierarchy;
    memset(&hierarchy, 0, sizeof(hierarchy));
    hierarchy.design = design;
    hierarchy.aig = aig;
    hierarchy.hash.target = target;
    hierarchy.options = options;
    hierarchy.boundary = boundary;
    hierarchy.sampled_cells = sampled_cells;
    if (boundary)
        assert(boundary->occurrences.size == 0 && boundary->primitives.size == 0 &&
               boundary->registers.size == 0 && boundary->loops.size == 0 &&
               boundary->cis.size == 0 && boundary->cos.size == 0);
    hierarchy.cache = cache;
    if (cache) { cache->reads = cache->cells = 0; cache->read_inputs = 0; }
    hierarchy.shift_uses = cache ? cache->shifts : NULL;
    hierarchy.active_modules = cache ? cache->active :
        (uint8_t*)calloc(options.abstract_instances ? 1 : design->modules.size, sizeof(uint8_t));
    assert(hierarchy.active_modules);
    sn_vec_init(&hierarchy.memory_reads);
    sn_vec_init(&hierarchy.memory_writes);
    sn_vec_init(&hierarchy.latches);
    sn_vec_init(&hierarchy.registers);
    sn_vec_init(&hierarchy.loops);
    sn_vec_init(&hierarchy.abstract_insts);
    sn_vec_init(&hierarchy.sequential_gates);

    sn_blast_hier_frame_t* root =
        sn_blast_hier_build_frame(&hierarchy, top_module_id, SN_INVALID_ID, SN_INVALID_ID, NULL, cache ? cache->root : NULL);
    if (options.raw_state)
    {
        if (hierarchy.memory_reads.size > 1)
            qsort(hierarchy.memory_reads.data, hierarchy.memory_reads.size,
                  sizeof(sn_blast_hier_object_t), sn_blast_hier_compare_order);
        if (hierarchy.memory_writes.size > 1)
            qsort(hierarchy.memory_writes.data, hierarchy.memory_writes.size,
                  sizeof(sn_blast_hier_object_t), sn_blast_hier_compare_order);
    }
    if (options.raw_state && hierarchy.abstract_insts.size)
    {
        uint64_t next = 0;
        sn_vec_t* orders = (sn_vec_t*)calloc(design->modules.size, sizeof(sn_vec_t));
        assert(orders);
        sn_blast_hier_rank_cuts(root, &next, orders);
        for (size_t i = 0; i < design->modules.size; ++i)
            sn_vec_destroy(&orders[i]);
        free(orders);
        for (size_t i = 0; i < hierarchy.abstract_insts.size; ++i)
        {
            sn_blast_hier_object_t* entry = &sn_vec_at(sn_blast_hier_object_t, &hierarchy.abstract_insts, i);
            entry->order = entry->frame->verification_order[entry->object];
        }
        qsort(hierarchy.abstract_insts.data, hierarchy.abstract_insts.size,
              sizeof(sn_blast_hier_object_t), sn_blast_hier_compare_order);
    }
    const sn_module_t* top = root->blast.module;
    for (size_t i = 0; i < top->type_objects[SN_PI].size; i++)
        hierarchy.stats.primary_input_bits +=
            sn_obj_width(top, sn_vec_at(sn_obj_id_t, &top->type_objects[SN_PI], i));
    for (size_t i = 0; i < top->type_objects[SN_PO].size; i++)
        hierarchy.stats.primary_output_bits +=
            sn_obj_width(top, sn_vec_at(sn_obj_id_t, &top->type_objects[SN_PO], i));

    int** reg_next = NULL;
    int** cell_next = NULL;
    uint64_t inputs = hierarchy.stats.primary_input_bits + hierarchy.stats.abstraction_output_bits +
                      hierarchy.stats.flop_bits;
    uint64_t outputs = hierarchy.stats.primary_output_bits + hierarchy.stats.abstraction_input_bits +
                       hierarchy.stats.register_control_bits + hierarchy.stats.flop_bits;
    if (hierarchy.hash.failed) goto cleanup;
    if (target)
    {
        target->data = target->start(inputs + outputs);
        if (!target->data)
        {
            hierarchy.hash.failed = true;
            goto cleanup;
        }
    }
    if (options.simple_aig && !sn_blast_reserve(&root->blast, inputs))
        goto cleanup;
    for (size_t i = 0; i < top->type_objects[SN_PI].size; i++)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &top->type_objects[SN_PI], i);
        sn_blast_hier_seed_object(root, object, false);
        for (uint32_t bit = 0; bit < sn_obj_width(top, object); bit++)
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_TOP_PI, root, object, bit,
                                      SN_INVALID_ID, (uint32_t)i);
    }
    for (size_t i = 0; i < hierarchy.memory_reads.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.memory_reads, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_MEMORY_OUTPUT)) continue;
        sn_blast_hier_seed_object(occurrence.frame, occurrence.object, false);
        for (uint32_t bit = 0; bit < sn_obj_width(occurrence.frame->blast.module, occurrence.object); bit++)
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_MEMORY_OUTPUT, occurrence.frame,
                                      occurrence.object, bit, SN_INVALID_ID, cache ? occurrence.boundary_owner : (uint32_t)i);
    }
    for (size_t i = 0; i < hierarchy.abstract_insts.size; i++)
        sn_blast_hier_seed_abstract_inst(
            sn_vec_at(sn_blast_hier_object_t, &hierarchy.abstract_insts, i));
    for (size_t i = 0; i < hierarchy.latches.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.latches, i);
        if (boundary)
            sn_vec_at(sn_blast_register_t, &boundary->registers, occurrence.boundary_owner).ci_begin =
                (uint32_t)boundary->cis.size;
        sn_blast_hier_seed_object(occurrence.frame, occurrence.object, false);
        for (uint32_t bit = 0; bit < sn_obj_width(occurrence.frame->blast.module, occurrence.object); bit++)
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_REG_OUTPUT, occurrence.frame,
                                      occurrence.object, bit, occurrence.boundary_owner, bit);
    }
    for (size_t i = 0; i < hierarchy.loops.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.loops, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_LOOP_OUTPUT)) continue;
        sn_blast_hier_seed_object(occurrence.frame, occurrence.object, false);
        for (uint32_t bit = 0; bit < sn_obj_width(occurrence.frame->blast.module, occurrence.object); bit++)
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_LOOP_OUTPUT, occurrence.frame,
                                      occurrence.object, bit, occurrence.boundary_owner, bit);
    }
    for (size_t i = 0; i < hierarchy.registers.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.registers, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_REG_OUTPUT)) continue;
        if (boundary)
            sn_vec_at(sn_blast_register_t, &boundary->registers, occurrence.boundary_owner).ci_begin =
                (uint32_t)boundary->cis.size;
        sn_blast_hier_seed_object(occurrence.frame, occurrence.object, false);
        if (sn_blast_mode_has_transition(options.mode) && !options.raw_state)
            for (uint32_t bit = 0;
                 bit < sn_obj_width(occurrence.frame->blast.module, occurrence.object); bit++)
                if (sn_blast_reg_init_bit(occurrence.frame->blast.module, occurrence.object, bit))
                    occurrence.frame->blast.bits[occurrence.object][bit] =
                        Mini_AigLitNot(occurrence.frame->blast.bits[occurrence.object][bit]);
        for (uint32_t bit = 0; bit < sn_obj_width(occurrence.frame->blast.module, occurrence.object); bit++)
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_REG_OUTPUT, occurrence.frame,
                                      occurrence.object, bit, occurrence.boundary_owner, bit);
    }
    for (size_t i = 0; i < hierarchy.sequential_gates.size; i++) {
        sn_blast_hier_object_t cell = sn_vec_at(sn_blast_hier_object_t, &hierarchy.sequential_gates, i);
        if (sn_blast_hier_cached(cell, SN_BLAST_BOUNDARY_GATE_STATE)) continue;
        int* bits = sn_blast_alloc_bits(3);
        cell.frame->blast.gate_state[cell.object] = bits;
        for (uint32_t b = 0; b < 3; b++) {
            bits[b] = sn_blast_hier_ci(&hierarchy);
            // Zero-initialized AIG state represents IQ=0, IQN=1, previous-clock=0.
            if (b == 1) bits[b] = Mini_AigLitNot(bits[b]);
            sn_blast_boundary_add_bit(&hierarchy, true, SN_BLAST_BOUNDARY_GATE_STATE, cell.frame, cell.object,
                                      b, cache ? cell.boundary_owner : (uint32_t)i, b);
        }
    }
    if (hierarchy.hash.failed) goto cleanup;
    assert(!aig || (uint64_t)Mini_AigPiNum(aig) == inputs);

    // Finish every output cone before the first CO so both builders have
    // a contiguous AND range. This also avoids elaborating clock and
    // asynchronous-control cones.
    reg_next = (int**)calloc(hierarchy.registers.size, sizeof(int*));
    assert(reg_next || hierarchy.registers.size == 0);
    cell_next = (int**)calloc(hierarchy.sequential_gates.size, sizeof(int*));
    assert(cell_next || !hierarchy.sequential_gates.size);
    for (size_t i = 0; i < hierarchy.sequential_gates.size; i++) {
        sn_blast_hier_object_t cell = sn_vec_at(sn_blast_hier_object_t, &hierarchy.sequential_gates, i);
        if (cell.object == SN_INVALID_ID) { cache->expand(cell.frame); continue; }
        if (options.profile) options.profile(&cell.frame->blast, SN_GATE, true);
        cell_next[i] = sn_blast_gate_expression(&cell.frame->blast, cell.object,
            &design->library->transitions[sn_obj_gate_id(cell.frame->blast.module, cell.object)]);
        if (options.profile) options.profile(&cell.frame->blast, SN_NONE, false);
    }
    for (size_t i = 0; i < top->type_objects[SN_PO].size; i++)
        sn_blast_eval(&root->blast, sn_vec_at(sn_obj_id_t, &top->type_objects[SN_PO], i));
    for (size_t i = 0; i < hierarchy.latches.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.latches, i);
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_obj_id_t reg_in = sn_obj_pair_in(module, occurrence.object);
        sn_blast_eval(&occurrence.frame->blast, sn_obj_fanin(module, reg_in, 0));
        const uint32_t slots[] = {SN_REG_ENABLE, SN_REG_SET, SN_REG_RESET, SN_REG_RESET_VALUE};
        for (size_t k = 0; k < sizeof(slots) / sizeof(slots[0]); k++)
        {
            sn_obj_id_t fanin = sn_reg_fanin(module, occurrence.object, (sn_reg_fanin_t)slots[k]);
            if (fanin != SN_INVALID_ID && (options.probe_all_register_controls ||
                sn_blast_reg_control_is_comb_output(module, occurrence.object, slots[k])))
                sn_blast_eval(&occurrence.frame->blast, fanin);
        }
    }
    for (size_t i = 0; i < hierarchy.registers.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.registers, i);
        if (occurrence.object == SN_INVALID_ID) { cache->expand(occurrence.frame); continue; }
        const sn_module_t* module = occurrence.frame->blast.module;
        if (sn_blast_mode_has_transition(options.mode))
        {
            if (options.profile) options.profile(&occurrence.frame->blast, SN_REG_IN, true);
            reg_next[i] = sn_blast_hier_reg_next(occurrence);
            if (options.profile) options.profile(&occurrence.frame->blast, SN_NONE, false);
        }
        else
        {
            sn_obj_id_t reg_in = sn_obj_pair_in(module, occurrence.object);
            sn_blast_eval(&occurrence.frame->blast, sn_obj_fanin(module, reg_in, 0));
            const uint32_t slots[] = {SN_REG_CLOCK, SN_REG_ENABLE, SN_REG_SET, SN_REG_RESET, SN_REG_RESET_VALUE};
            for (size_t k = 0; k < sizeof(slots) / sizeof(slots[0]); k++)
                if (options.probe_all_register_controls ||
                    sn_blast_reg_control_is_comb_output(module, occurrence.object, slots[k]))
                {
                    sn_obj_id_t fanin = sn_reg_fanin(module, occurrence.object, (sn_reg_fanin_t)slots[k]);
                    if (fanin != SN_INVALID_ID)
                        sn_blast_eval(&occurrence.frame->blast, fanin);
                }
        }
    }
    for (size_t i = 0; i < hierarchy.memory_reads.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.memory_reads, i);
        if (occurrence.object == SN_INVALID_ID) { cache->expand(occurrence.frame); continue; }
        const sn_module_t* module = occurrence.frame->blast.module;
        for (uint32_t slot = SN_MEM_READ_CLOCK; slot < SN_MEM_READ_FANIN_COUNT; slot++)
        {
            sn_obj_id_t fanin = sn_obj_fanin(module, occurrence.object, slot);
            if (fanin != SN_INVALID_ID)
                sn_blast_eval(&occurrence.frame->blast, fanin);
        }
    }
    for (size_t i = 0; i < hierarchy.memory_writes.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.memory_writes, i);
        if (occurrence.object == SN_INVALID_ID) { cache->expand(occurrence.frame); continue; }
        const sn_module_t* module = occurrence.frame->blast.module;
        for (uint32_t slot = SN_MEM_WRITE_CLOCK; slot < SN_MEM_WRITE_FANIN_COUNT; slot++)
        {
            sn_obj_id_t fanin = sn_obj_fanin(module, occurrence.object, slot);
            if (fanin != SN_INVALID_ID)
                sn_blast_eval(&occurrence.frame->blast, fanin);
        }
    }
    for (size_t i = 0; i < hierarchy.abstract_insts.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.abstract_insts, i);
        if (occurrence.object == SN_INVALID_ID) { cache->expand(occurrence.frame); continue; }
        const sn_module_t* module = occurrence.frame->blast.module;
        for (uint32_t slot = 0; slot < sn_obj_fanin_count(module, occurrence.object); slot++)
            sn_blast_eval(&occurrence.frame->blast, sn_obj_fanin(module, occurrence.object, slot));
    }
    for (size_t i = 0; i < hierarchy.loops.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.loops, i);
        if (occurrence.object == SN_INVALID_ID) { cache->expand(occurrence.frame); continue; }
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_obj_id_t loop_in = sn_obj_pair_in(module, occurrence.object);
        sn_blast_eval(&occurrence.frame->blast, sn_obj_fanin(module, loop_in, 0));
    }

    if (hierarchy.hash.failed || (options.simple_aig && !sn_blast_reserve(&root->blast, outputs)))
        goto cleanup;
    for (size_t i = 0; i < top->type_objects[SN_PO].size; i++)
    {
        sn_obj_id_t object = sn_vec_at(sn_obj_id_t, &top->type_objects[SN_PO], i);
        int* bits = sn_blast_eval(&root->blast, object);
        for (uint32_t bit = 0; bit < sn_obj_width(top, object); bit++)
        {
            sn_blast_hier_co(&hierarchy, bits[bit]);
            sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_TOP_PO, root, object, bit,
                                      SN_INVALID_ID, (uint32_t)i);
        }
    }
    for (size_t i = 0; i < hierarchy.registers.size; i++)
        sn_blast_hier_emit_register_controls(
            sn_vec_at(sn_blast_hier_object_t, &hierarchy.registers, i));
    for (size_t i = 0; i < hierarchy.latches.size; i++)
        sn_blast_hier_emit_register_controls(
            sn_vec_at(sn_blast_hier_object_t, &hierarchy.latches, i));
    for (size_t i = 0; i < hierarchy.memory_reads.size; i++)
        sn_blast_hier_emit_memory_inputs(sn_vec_at(sn_blast_hier_object_t, &hierarchy.memory_reads, i));
    for (size_t i = 0; i < hierarchy.memory_writes.size; i++)
        sn_blast_hier_emit_memory_inputs(sn_vec_at(sn_blast_hier_object_t, &hierarchy.memory_writes, i));
    for (size_t i = 0; i < hierarchy.abstract_insts.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.abstract_insts, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_PRIMITIVE_INPUT)) continue;
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_blast_primitive_t* primitive = NULL;
        if (boundary)
        {
            primitive = &sn_vec_at(sn_blast_primitive_t, &boundary->primitives, occurrence.boundary_owner);
            // As above, the boundary vector provides a constant-time running count; Mini_AigPoNum() is linear.
            primitive->co_begin = (uint32_t)boundary->cos.size;
        }
        for (uint32_t slot = 0; slot < sn_obj_fanin_count(module, occurrence.object); slot++)
        {
            sn_obj_id_t fanin = sn_obj_fanin(module, occurrence.object, slot);
            int* bits = sn_blast_eval(&occurrence.frame->blast, fanin);
            for (uint32_t bit = 0; bit < sn_obj_width(module, fanin); bit++)
            {
                sn_blast_hier_co(&hierarchy, bits[bit]);
                sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_PRIMITIVE_INPUT,
                                          occurrence.frame, fanin, bit, occurrence.boundary_owner, slot);
            }
        }
        if (primitive)
            primitive->co_count = (uint32_t)boundary->cos.size - primitive->co_begin;
    }
    for (size_t i = 0; i < hierarchy.loops.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.loops, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_LOOP_INPUT)) continue;
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_obj_id_t loop_in = sn_obj_pair_in(module, occurrence.object);
        sn_obj_id_t data = sn_obj_fanin(module, loop_in, 0);
        int* bits = sn_blast_eval(&occurrence.frame->blast, data);
        if (boundary)
            sn_vec_at(sn_blast_loop_t, &boundary->loops, occurrence.boundary_owner).co_begin =
                (uint32_t)boundary->cos.size;
        for (uint32_t bit = 0; bit < sn_obj_width(module, occurrence.object); bit++)
        {
            sn_blast_hier_co(&hierarchy, bits[bit]);
            sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_LOOP_INPUT, occurrence.frame,
                                      data, bit, occurrence.boundary_owner, bit);
        }
    }

    // Latches remain opaque state boundaries in every mode. Their output bits are ordinary CIs and their raw data
    // bits are ordinary COs, keeping them separate from edge-triggered registers. @put reconnects the saved
    // latch flags and controls around the transformed combinational cloud.
    for (size_t i = 0; i < hierarchy.latches.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.latches, i);
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_obj_id_t reg_in = sn_obj_pair_in(module, occurrence.object);
        sn_obj_id_t data = sn_obj_fanin(module, reg_in, 0);
        int* bits = sn_blast_eval(&occurrence.frame->blast, data);
        if (boundary)
            sn_vec_at(sn_blast_register_t, &boundary->registers, occurrence.boundary_owner).co_begin =
                (uint32_t)boundary->cos.size;
        for (uint32_t bit = 0; bit < sn_obj_width(module, occurrence.object); bit++)
        {
            sn_blast_hier_co(&hierarchy, bits[bit]);
            sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_REG_INPUT, occurrence.frame,
                                      data, bit, occurrence.boundary_owner, bit);
        }
    }

    // Register inputs are deliberately emitted last; nRegs pairs the final CIs and final COs.
    for (size_t i = 0; i < hierarchy.registers.size; i++)
    {
        sn_blast_hier_object_t occurrence = sn_vec_at(sn_blast_hier_object_t, &hierarchy.registers, i);
        if (sn_blast_hier_cached(occurrence, SN_BLAST_BOUNDARY_REG_INPUT)) continue;
        const sn_module_t* module = occurrence.frame->blast.module;
        sn_obj_id_t reg_in = sn_obj_pair_in(module, occurrence.object);
        sn_obj_id_t data = sn_obj_fanin(module, reg_in, 0);
        int* bits = sn_blast_mode_has_transition(options.mode) ? reg_next[i]
                                                               : sn_blast_eval(&occurrence.frame->blast, data);
        if (boundary)
            sn_vec_at(sn_blast_register_t, &boundary->registers, occurrence.boundary_owner).co_begin =
                (uint32_t)boundary->cos.size;
        for (uint32_t bit = 0; bit < sn_obj_width(module, occurrence.object); bit++)
        {
            bool invert = sn_blast_mode_has_transition(options.mode) && !options.raw_state &&
                          sn_blast_reg_init_bit(module, occurrence.object, bit);
            sn_blast_hier_co(&hierarchy, invert ? Mini_AigLitNot(bits[bit]) : bits[bit]);
            sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_REG_INPUT, occurrence.frame,
                                      data, bit, occurrence.boundary_owner, bit);
        }
    }
    for (size_t i = 0; i < hierarchy.sequential_gates.size; i++) {
        sn_blast_hier_object_t cell = sn_vec_at(sn_blast_hier_object_t, &hierarchy.sequential_gates, i);
        if (sn_blast_hier_cached(cell, SN_BLAST_BOUNDARY_GATE_NEXT)) continue;
        for (uint32_t b = 0; b < 3; b++) {
            sn_blast_hier_co(&hierarchy, b == 1 ? Mini_AigLitNot(cell_next[i][b]) : cell_next[i][b]);
            sn_blast_boundary_add_bit(&hierarchy, false, SN_BLAST_BOUNDARY_GATE_NEXT, cell.frame, cell.object,
                                      b, cache ? cell.boundary_owner : (uint32_t)i, b);
        }
    }

    if (hierarchy.hash.failed) goto cleanup;
    if (boundary)
        boundary->register_bits = options.mode == SN_BLAST_SEQ ? (uint32_t)hierarchy.stats.flop_bits : 0;
    if (aig)
    {
        Mini_AigSetRegNum(aig, options.mode == SN_BLAST_SEQ ? (int)hierarchy.stats.flop_bits : 0);
        assert(Mini_AigIsNormalized(aig));
        assert(!boundary || boundary->cis.size == (size_t)Mini_AigPiNum(aig));
        assert(!boundary || boundary->cos.size == (size_t)Mini_AigPoNum(aig));
    }
    if (returned_stats)
        *returned_stats = hierarchy.stats;
cleanup:
    if (reg_next && sn_blast_mode_has_transition(options.mode))
        for (size_t i = 0; i < hierarchy.registers.size; ++i)
            free(reg_next[i]);
    if (cell_next)
        for (size_t i = 0; i < hierarchy.sequential_gates.size; ++i)
            free(cell_next[i]);
    free(reg_next);
    free(cell_next);
    free(hierarchy.hash.slots);
    sn_blast_hier_destroy_frame(root);
    if (hierarchy.shift_uses && !cache)
    {
        size_t slots = options.abstract_instances ? 1 : design->modules.size;
        for (size_t i = 0; i < slots; ++i)
            if (hierarchy.shift_uses[i])
                sn_shift_uses_free(hierarchy.shift_uses[i], sn_design_get_module_const(design,
                    options.abstract_instances ? top_module_id : (sn_module_id_t)i)->obj_types.size);
        free(hierarchy.shift_uses);
    }
    sn_vec_destroy(&hierarchy.memory_reads);
    sn_vec_destroy(&hierarchy.memory_writes);
    sn_vec_destroy(&hierarchy.latches);
    sn_vec_destroy(&hierarchy.registers);
    sn_vec_destroy(&hierarchy.loops);
    sn_vec_destroy(&hierarchy.abstract_insts);
    sn_vec_destroy(&hierarchy.sequential_gates);
    if (!cache) free(hierarchy.active_modules);
    if (!hierarchy.hash.failed) return true;
    if (boundary) { sn_blast_boundary_destroy(boundary); sn_blast_boundary_init(boundary); }
    return false;
}

static inline Mini_Aig_t* sn_design_blast_hier_boundary_options(const sn_design_t* design,
                                                                sn_module_id_t top_module_id,
                                                                sn_blast_options_t options,
                                                                sn_blast_hier_stats_t* returned_stats,
                                                                sn_blast_boundary_t* boundary)
{
    Mini_Aig_t* aig = Mini_AigStart();
    if (sn_design_blast_hier_into(design, top_module_id, options, returned_stats, boundary, aig, NULL))
        return aig;
    Mini_AigStop(aig);
    return NULL;
}

static inline Mini_Aig_t* sn_design_blast_hier_options(const sn_design_t* design, sn_module_id_t top_module_id,
                                                       sn_blast_options_t options,
                                                       sn_blast_hier_stats_t* returned_stats)
{
    return sn_design_blast_hier_boundary_options(design, top_module_id, options, returned_stats, NULL);
}

static inline Mini_Aig_t* sn_design_blast_hier(const sn_design_t* design, sn_module_id_t top_module_id)
{
    return sn_design_blast_hier_options(design, top_module_id, sn_blast_default_options(), NULL);
}

static inline Mini_Aig_t* sn_design_blast_hier_seq_options(const sn_design_t* design, sn_module_id_t top_module_id,
                                                           sn_blast_options_t options,
                                                           sn_blast_hier_stats_t* returned_stats)
{
    options.mode = SN_BLAST_SEQ;
    return sn_design_blast_hier_options(design, top_module_id, options, returned_stats);
}

static inline Mini_Aig_t* sn_design_blast_hier_seq(const sn_design_t* design, sn_module_id_t top_module_id)
{
    return sn_design_blast_hier_seq_options(design, top_module_id, sn_blast_default_options(), NULL);
}

static inline Mini_Aig_t* sn_design_blast_hier_transition(const sn_design_t* design,
                                                          sn_module_id_t top_module_id)
{
    sn_blast_options_t options = sn_blast_default_options();
    options.mode = SN_BLAST_TRANSITION;
    return sn_design_blast_hier_options(design, top_module_id, options, NULL);
}

// Keep the standalone-module API as a thin adapter around the hierarchical
// driver so register controls, loop boundaries, and initialization semantics
// cannot drift between the two exported blasting paths.
static inline Mini_Aig_t* sn_module_blast_comb_options(const sn_module_t* module,
                                                       sn_blast_options_t options)
{
    sn_blast_check_module(module, options);
    sn_design_t wrapper;
    memset(&wrapper, 0, sizeof(wrapper));
    wrapper.library = module->design->library; // borrowed for this invocation
    sn_vec_init(&wrapper.modules);
    *sn_vec_push(sn_module_t*, &wrapper.modules) = (sn_module_t*)module;
    Mini_Aig_t* aig = sn_design_blast_hier_options(&wrapper, 0, options, NULL);
    sn_vec_destroy(&wrapper.modules);
    return aig;
}

static inline Mini_Aig_t* sn_design_blast_comb_options(sn_design_t* design, sn_module_id_t module_id,
                                                       sn_blast_options_t options)
{
    assert(design);
    assert(module_id < design->modules.size);
    return sn_design_blast_hier_options(design, module_id, options, NULL);
}

static inline Mini_Aig_t* sn_design_blast_comb(sn_design_t* design, sn_module_id_t module_id)
{
    return sn_design_blast_comb_options(design, module_id, sn_blast_default_options());
}

static inline Mini_Aig_t* sn_design_blast_seq_options(sn_design_t* design, sn_module_id_t module_id,
                                                      sn_blast_options_t options)
{
    options.mode = SN_BLAST_SEQ;
    return sn_design_blast_comb_options(design, module_id, options);
}

static inline Mini_Aig_t* sn_design_blast_seq(sn_design_t* design, sn_module_id_t module_id)
{
    return sn_design_blast_seq_options(design, module_id, sn_blast_default_options());
}

static inline void sn_module_write_aiger(const sn_module_t* module, const char* file_name,
                                         sn_blast_options_t options)
{
    assert(module && file_name);
    Mini_Aig_t* aig = sn_module_blast_comb_options(module, options);
    if (!aig)
        return;
    Mini_AigerWrite((char*)file_name, aig, 0);
    Mini_AigStop(aig);
}

ABC_NAMESPACE_HEADER_END

#endif
