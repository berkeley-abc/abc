/**CFile****************************************************************

  FileName    [snBlast2.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Context-aware bit-blasting of individual SN operators.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snBlast2.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef SN_BLAST2_H
#define SN_BLAST2_H

#include "snBlast.h"
// Standalone MiniAIG callers do not need GIA headers or an ABC library.
#ifdef SN_BLAST2_USE_GIA
#include "aig/gia/gia.h"
#endif

ABC_NAMESPACE_HEADER_START

// Keep the hierarchy, state transitions, port order and object cache in snBlast.h.
// Each trial starts after its fanins have been evaluated. A trial can inspect
// and bypass logic in those cones, but leaves earlier nodes and the SN graph
// intact. Only this operator's output literals are chosen here.
typedef struct sn_blast2_node_t
{
    int level;
    int next; // hash chain, newest first
} sn_blast2_node_t;

// An entry describes the value of a positive variable under one condition.
// Only committed nodes may appear in the cache, including the result.
typedef struct sn_blast2_alias_t
{
    int condition, variable, result;
} sn_blast2_alias_t;

enum { SN_BLAST2_ALIAS_BITS = 16, SN_BLAST2_VISITS = 384, SN_BLAST2_PLAN_WIDTH = 64 };

typedef struct sn_blast2_t
{
    Mini_Aig_t* aig;
    struct Gia_Man_t_* gia;
    int power_first;        // local IDs during repeated squaring, zero otherwise
    bool* failed;
    int first_and;
    sn_vec_t nodes;         // sn_blast2_node_t indexed by variable, excluding COs
    sn_vec_t buckets;       // heads of AND chains, zero = empty
    sn_vec_t map;           // scratch for hashing, marking and compacting one trial
    sn_vec_t targets;       // first pass: literals, second pass: required levels
    size_t cursor;
    sn_vec_t mux_areas;     // first-pass ANDs added by each BMUX with alternatives
    size_t mux_area_cursor;
    sn_vec_t factors;       // factor variables, compacted to one sharing flag per product
    size_t product;
    sn_vec_t mux_inputs;    // wide mux data variables, then single-use flags
    size_t mux_cursor;
    const int* single_use;
    int64_t bypassed;       // estimated saving in input ANDs for one trial
    sn_blast2_alias_t* aliases;
    int first_trial_node;
    bool measure;
    sn_blast2_stats_t stats;
} sn_blast2_t;

static inline int sn_blast2_fanin(const sn_blast2_t* p, int id, int k)
{
    // During compaction the old ANDs are still readable past the rewound cursor.
#ifdef SN_BLAST2_USE_GIA
    if (p->gia)
    {
        assert(id >= 0 && id < p->gia->nObjsAlloc);
        return Gia_ObjFaninLit(p->gia->pObjs + id, id, k);
    }
#endif
    return p->aig->pArray[2 * id + k];
}

static inline int sn_blast2_append_and(sn_blast2_t* p, int a, int b)
{
#ifdef SN_BLAST2_USE_GIA
    if (p->gia)
        return Gia_ManObjNum(p->gia) < GIA_NONE ? Gia_ManAppendAnd(p->gia, a, b) : -1;
#endif
    return Mini_AigAnd(p->aig, a, b);
}

static inline bool sn_blast2_is_and(const sn_blast2_t* p, int id)
{
    return id >= p->first_and && (size_t)id < p->nodes.size;
}

/**Function*************************************************************

  Synopsis    [Returns the arrival level of either phase of a literal.]

***********************************************************************/
static inline int sn_blast2_level(const sn_blast2_t* p, int lit)
{
    return sn_vec_at(sn_blast2_node_t, &p->nodes, lit >> 1).level;
}

/**Function*************************************************************

  Synopsis    [Returns the hash bucket for an ordered pair of literals.]

***********************************************************************/
static inline int* sn_blast2_bin(const sn_blast2_t* p, int a, int b)
{
    uint32_t hash = (uint32_t)a * 12582917u ^ (uint32_t)b * 4256249u;
    hash ^= hash >> 16;
    return &sn_vec_at(int, &p->buckets, hash & (p->buckets.size - 1));
}

/**Function*************************************************************

  Synopsis    [Adds an AND to the structural hash table.]

***********************************************************************/
static inline void sn_blast2_link(sn_blast2_t* p, int id)
{
    int* bin = sn_blast2_bin(p, sn_blast2_fanin(p, id, 0), sn_blast2_fanin(p, id, 1));
    sn_vec_at(sn_blast2_node_t, &p->nodes, id).next = *bin;
    *bin = id;
}

/**Function*************************************************************

  Synopsis    [Imports levels and hash entries for nodes added by the shared driver.]

  Description [Import CIs and any intervening driver logic (gate expressions, register
               controls). An internal module port is just an alias of its parent's literal.]

***********************************************************************/
static inline void sn_blast2_sync(sn_blast2_t* p, Mini_Aig_t* aig, const sn_blast_target_t* target)
{
    if (!p->nodes.size)
    {
        p->aig = aig;
#ifdef SN_BLAST2_USE_GIA
        p->gia = target ? (Gia_Man_t*)target->data : NULL;
        p->first_and = 1 + (p->gia ? Gia_ManCiNum(p->gia) : Mini_AigPiNum(aig));
#else
        (void)target;
        p->first_and = 1 + Mini_AigPiNum(aig);
#endif
        sn_vec_resize(sn_blast2_node_t, &p->nodes, p->first_and);
    }
    // The direct builder routes driver logic through the same hash as trials.
    if (p->gia) return;
    int end = Mini_AigNodeNum(aig);
    int first = (int)p->nodes.size;
    if (first == end) return;
    while (end > first && Mini_AigNodeIsPo(aig, end - 1)) --end;
    sn_vec_resize(sn_blast2_node_t, &p->nodes, end);
    for (int i = first; i < end; ++i)
    {
        assert(Mini_AigNodeIsAnd(aig, i));
        int x = sn_blast2_fanin(p, i, 0), y = sn_blast2_fanin(p, i, 1);
        sn_vec_at(sn_blast2_node_t, &p->nodes, i).level =
            1 + sn_blast_mul_max(sn_blast2_level(p, x), sn_blast2_level(p, y));
        sn_blast2_link(p, i);
    }
}

/**Function*************************************************************

  Synopsis    [Looks up an AND without modifying the graph.]

  Description [Look up an ordered pair. The implication check may reuse an existing
               AND but must never create one while walking an input cone.]

***********************************************************************/
static inline int sn_blast2_find(const sn_blast2_t* p, int a, int b)
{
    for (int i = *sn_blast2_bin(p, a, b); i; i = sn_vec_at(sn_blast2_node_t, &p->nodes, i).next)
        if (sn_blast2_fanin(p, i, 0) == a && sn_blast2_fanin(p, i, 1) == b)
            return 2 * i;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Simplifies and structurally hashes a two-input AND.]

***********************************************************************/
static inline int sn_blast2_and(sn_blast2_t* p, int a, int b)
{
    int trivial = sn_blast_and_trivial(a, b);
    if (trivial >= 0) return trivial;
    if (a > b) { int tmp = a; a = b; b = tmp; }
    if (p->nodes.size > p->buckets.size)
    {
        p->buckets.size = 0;
        sn_vec_resize(int, &p->buckets, p->nodes.cap);
        for (int i = p->first_and; i < (int)p->nodes.size; ++i)
            sn_blast2_link(p, i);
    }
    int result = sn_blast2_find(p, a, b);
    if (result) return result;
    int* bin = sn_blast2_bin(p, a, b);
    result = sn_blast2_append_and(p, a, b);
    if (result < 0)
    {
        *p->failed = true;
        return 0;
    }
    assert((size_t)(result >> 1) == p->nodes.size);
    sn_blast2_node_t* entry = sn_vec_push(sn_blast2_node_t, &p->nodes);
    entry->level = 1 + sn_blast_mul_max(sn_blast2_level(p, a), sn_blast2_level(p, b));
    entry->next = *bin;
    *bin = result >> 1;
    return result;
}

/**Function*************************************************************

  Synopsis    [Builds an OR using complemented edges.]

***********************************************************************/
static inline int sn_blast2_or(sn_blast2_t* p, int a, int b)
{
    return sn_blast2_and(p, a ^ 1, b ^ 1) ^ 1;
}

/**Function*************************************************************

  Synopsis    [Builds a two-input parity function.]

***********************************************************************/
static inline int sn_blast2_xor(sn_blast2_t* p, int a, int b)
{
    // Share the generate term with a carry whenever possible.
    int both = sn_blast2_and(p, a, b);
    int neither = sn_blast2_and(p, a ^ 1, b ^ 1);
    return sn_blast2_and(p, both ^ 1, neither ^ 1);
}

/**Function*************************************************************

  Synopsis    [Builds a conditional selection with literal simplifications.]

***********************************************************************/
static inline int sn_blast2_mux(sn_blast2_t* p, int c, int a, int b)
{
    if (a == b) return a;
    if (c < 2) return c ? a : b;
    if (a == (b ^ 1)) return sn_blast2_xor(p, c, b);
    if (a == c) a = 1;
    if (a == (c ^ 1)) a = 0;
    if (b == c) b = 0;
    if (b == (c ^ 1)) b = 1;
    if (a == 1) return sn_blast2_or(p, c, b);
    if (b == 1) return sn_blast2_or(p, c ^ 1, a);
    int yes = sn_blast2_and(p, c, a);
    int no = sn_blast2_and(p, c ^ 1, b);
    return sn_blast2_or(p, yes, no);
}

/**Function*************************************************************

  Synopsis    [Removes all trial nodes and hash entries after a checkpoint.]

  Description [Rewind in reverse creation order. Rehashing preserves that order, so
               removing a trial never disturbs an earlier operator or a reused AND.]

***********************************************************************/
static inline void sn_blast2_rewind(sn_blast2_t* p, int first)
{
    for (int i = (int)p->nodes.size - 1; i >= first; --i)
    {
        int* bin = sn_blast2_bin(p, sn_blast2_fanin(p, i, 0), sn_blast2_fanin(p, i, 1));
        assert(*bin == i);
        *bin = sn_vec_at(sn_blast2_node_t, &p->nodes, i).next;
    }
    p->nodes.size = first;
#ifdef SN_BLAST2_USE_GIA
    if (p->gia)
    {
        // Only an AND suffix is speculative. No GIA hash or fanout table is active.
        assert(!Vec_IntSize(&p->gia->vHTable) && !Gia_ManCoNum(p->gia) && !p->gia->pFanData);
        assert(first >= p->first_and && first <= Gia_ManObjNum(p->gia));
        p->gia->nObjs = first;
        return;
    }
#endif
    p->aig->nSize = 2 * first;
}

/**Function*************************************************************

  Synopsis    [Replays an imported AND in the timing-aware hash.]

***********************************************************************/
static inline int sn_blast2_import_and(void* context, int a, int b)
{
    return sn_blast2_and((sn_blast2_t*)context, a, b);
}

/**Function*************************************************************

  Synopsis    [Imports a reference candidate into the timing-aware hash.]

***********************************************************************/
static inline void sn_blast2_import(sn_blast2_t* p, int* out, uint32_t width)
{
    if (!p->gia)
        sn_blast_import(p->aig, (int)p->nodes.size, out, width, &p->map, sn_blast2_import_and, p);
}

// Reference candidates and shared driver logic use the same reversible hash.
static inline int sn_blast2_hash_and(sn_blast_ctx_t* ctx, int a, int b)
{
    sn_blast2_t* p = (sn_blast2_t*)ctx->options.lower_context;
    if (!p->nodes.size)
    {
        p->failed = ctx->failed;
        sn_blast2_sync(p, NULL, ctx->hash->target);
    }
    if (p->power_first)
    {
        // Preserve identities across consecutive products even when the global
        // hash folds their bits. Only a literal map is needed, no raw ANDs.
        int first = p->power_first;
        if (p->map.size > (size_t)(INT_MAX / 2 - first))
        {
            fprintf(stderr, "@blast2: power exceeds the local literal limit.\n");
            return -1;
        }
        const int* map = sn_vec_data(int, &p->map);
        int lit = sn_blast2_and(p, sn_blast_remap(map, first, a), sn_blast_remap(map, first, b));
        int id = first + (int)p->map.size;
        *sn_vec_push(int, &p->map) = lit;
        return 2 * id;
    }
    return sn_blast2_and(p, a, b);
}

/**Function*************************************************************

  Synopsis    [Counts reachable trial ANDs and optionally compacts them in place.]

  Description [Mark only new ANDs that reach the operator's result. At commit, compact
               those nodes and translate their literals in place. The global table still
               contains every cone preceding 'first'.]

***********************************************************************/
static inline int sn_blast2_live(sn_blast2_t* p, int first, int* out, uint32_t width, bool commit)
{
    int end = (int)p->nodes.size, count = 0;
    if (end == first) return 0;
    p->map.size = 0;
    sn_vec_resize(int, &p->map, end - first);
    int* map = sn_vec_data(int, &p->map);
    for (uint32_t i = 0; i < width; ++i)
        if ((out[i] >> 1) >= first)
            map[(out[i] >> 1) - first] = 1;
    for (int i = end - 1; i >= first; --i)
        if (map[i - first])
        {
            count++;
            int a = sn_blast2_fanin(p, i, 0) >> 1;
            int b = sn_blast2_fanin(p, i, 1) >> 1;
            if (a >= first) map[a - first] = 1;
            if (b >= first) map[b - first] = 1;
        }
    if (commit && count < end - first)
    {
        // Keep the live prefix in the graph and hash without replaying it.
        while (map[0]) { ++map; ++first; }
        sn_blast2_rewind(p, first);
        for (int i = first; i < end; ++i)
            if (map[i - first])
            {
                int a = sn_blast_remap(map, first, sn_blast2_fanin(p, i, 0));
                int b = sn_blast_remap(map, first, sn_blast2_fanin(p, i, 1));
                map[i - first] = sn_blast2_and(p, a, b);
            }
        for (uint32_t i = 0; i < width; ++i)
            out[i] = sn_blast_remap(map, first, out[i]);
    }
    return count;
}

/**Function*************************************************************

  Synopsis    [Marks products whose two operands overlap other products.]

  Description [Both operands of a product may overlap other products, making shared
               partial products possible. Reuse the hash links after the final lookup.
               Zero separates factors. Record a product number, or -1 for several
               products. Repeated bits within one product do not count as sharing.]

***********************************************************************/
static inline void sn_blast2_shared_factors(sn_blast2_t* p)
{
    if (!p->factors.size) return;
    sn_blast2_node_t* nodes = sn_vec_data(sn_blast2_node_t, &p->nodes);
    int* bits = sn_vec_data(int, &p->factors);
    for (size_t i = 0; i < p->factors.size; ++i) nodes[bits[i]].next = 0;
    size_t pos = 0;
    for (int product = 1; pos < p->factors.size; ++product)
        for (int side = 0; side < 2; ++side)
        {
            while (bits[pos])
            {
                int* owner = &nodes[bits[pos++]].next;
                if (*owner != product) *owner = *owner ? -1 : product;
            }
            ++pos;
        }
    pos = 0;
    size_t count = 0;
    while (pos < p->factors.size)
    {
        bool shared = true;
        for (int side = 0; side < 2; ++side)
        {
            bool found = false;
            while (bits[pos])
                if (nodes[bits[pos++]].next < 0) found = true;
            ++pos;
            shared &= found;
        }
        bits[count++] = shared;
    }
    p->factors.size = count;
}

/**Function*************************************************************

  Synopsis    [Finds mux data bits with a single use in the reference AIG.]

  Description [Reference fanout is a cost estimate only. Recheck each Boolean
               identity with the actual second-pass literals before using it.]

***********************************************************************/
static inline void sn_blast2_mux_uses(sn_blast2_t* p, int outputs)
{
    if (!p->mux_inputs.size) return;
    sn_blast2_node_t* nodes = sn_vec_data(sn_blast2_node_t, &p->nodes);
    for (size_t i = 0; i < p->nodes.size; ++i) nodes[i].next = 0;
    int end = (int)p->nodes.size;
    for (int i = p->first_and; i < end; ++i)
    {
        ++nodes[sn_blast2_fanin(p, i, 0) >> 1].next;
        ++nodes[sn_blast2_fanin(p, i, 1) >> 1].next;
    }
    for (int i = end; i < end + outputs; ++i)
        ++nodes[sn_blast2_fanin(p, i, 0) >> 1].next;
    for (size_t j = 0; j < p->mux_inputs.size; ++j)
    {
        int* bit = &sn_vec_at(int, &p->mux_inputs, j);
        *bit = nodes[*bit >> 1].next == 1;
    }
}

static inline int sn_blast2_depth(const sn_blast2_t* p, int outputs)
{
    int depth = 0, end = (int)p->nodes.size;
    for (int i = end; i < end + outputs; ++i)
        depth = sn_blast_mul_max(depth, sn_blast2_level(p, sn_blast2_fanin(p, i, 0)));
    return depth;
}

/**Function*************************************************************

  Synopsis    [Propagates output deadlines to the observed bits of each operator.]

  Description [The first pass uses the reference topologies with immediate hashing.
               Propagate deadlines back from every CO, including effective D functions
               and cut inputs. A negative deadline denotes an unobserved result or
               a wire with no local timing decision.
               Both passes visit operators in the same occurrence-specific postorder.]

***********************************************************************/
static inline void sn_blast2_required(sn_blast2_t* p, int outputs)
{
    int end = (int)p->nodes.size;
    p->stats.reference_depth = sn_blast2_depth(p, outputs);
    sn_blast2_shared_factors(p);
    sn_blast2_mux_uses(p, outputs);
    // Reuse the hash links after the last lookup in this pass.
    sn_blast2_node_t* nodes = sn_vec_data(sn_blast2_node_t, &p->nodes);
    for (int i = 0; i < end; ++i) nodes[i].next = -1;
    for (int i = end; i < end + outputs; ++i)
        nodes[sn_blast2_fanin(p, i, 0) >> 1].next = p->stats.reference_depth;
    for (int i = end - 1; i >= p->first_and; --i)
        if (nodes[i].next >= 0)
        {
            int required = nodes[i].next - 1;
            for (int k = 0; k < 2; ++k)
            {
                int id = sn_blast2_fanin(p, i, k) >> 1;
                if (nodes[id].next < 0 || nodes[id].next > required)
                    nodes[id].next = required;
            }
        }
    for (size_t j = 0; j < p->targets.size; ++j)
    {
        int* bit = &sn_vec_at(int, &p->targets, j);
        if (*bit >= 0) *bit = nodes[*bit >> 1].next;
    }
}

typedef struct sn_blast2_cost_t
{
    int late, area, depth;
    uint64_t total;
} sn_blast2_cost_t;

/**Function*************************************************************

  Synopsis    [Scores live area, worst lateness, peak and total arrival levels.]

***********************************************************************/
static inline sn_blast2_cost_t sn_blast2_cost(sn_blast2_t* p, int first, int* out, const int* required,
                                              uint32_t width, int local_limit, int reserve)
{
    sn_blast2_cost_t cost = {0, 0, 0, 0};
    cost.area = sn_blast2_live(p, first, out, width, false);
    for (uint32_t i = 0; i < width; ++i)
        if (required[i] >= 0)
        {
            int level = sn_blast2_level(p, out[i]);
            int target = required[i] - reserve;
            cost.depth = sn_blast_mul_max(cost.depth, level);
            // Synthesis can shorten the path responsible for global slack.
            // Do not spend it all on a long local ripple chain.
            if (target > local_limit) target = local_limit;
            cost.late = sn_blast_mul_max(cost.late, level - target);
            cost.total += level;
        }
    return cost;
}

/**Function*************************************************************

  Synopsis    [Compares two candidates using a common price for missed levels.]

***********************************************************************/
static inline bool sn_blast2_better(sn_blast2_cost_t a, sn_blast2_cost_t b, int reference_area, bool prefer_tie)
{
    // One missed level costs ten gates plus 20% of the local reference
    // area. Use the same price for all trials. Compare in fifths of an
    // AND to keep ties exact, including when the reference is a wire.
    int64_t price = (int64_t)reference_area + 50;
    int64_t delta = 5 * ((int64_t)a.area - b.area) + price * (a.late - b.late);
    if (delta) return delta < 0;
    if (a.late != b.late) return a.late < b.late;
    if (a.area != b.area) return a.area < b.area;
    return a.total < b.total || (prefer_tie && a.total == b.total);
}

/**Function*************************************************************

  Synopsis    [Orders literals by arrival time and then by literal value.]

***********************************************************************/
static inline bool sn_blast2_earlier(const sn_blast2_t* p, int a, int b)
{
    int la = sn_blast2_level(p, a), lb = sn_blast2_level(p, b);
    return la != lb ? la < lb : a < b;
}

/**Function*************************************************************

  Synopsis    [Restores the arrival order of the heap below one position.]

***********************************************************************/
static inline void sn_blast2_sift(const sn_blast2_t* p, int* heap, uint32_t n, uint32_t pos)
{
    int value = heap[pos];
    while (pos < n / 2)
    {
        uint32_t child = 2 * pos + 1;
        if (child + 1 < n && sn_blast2_earlier(p, heap[child + 1], heap[child]))
            ++child;
        if (!sn_blast2_earlier(p, heap[child], value)) break;
        heap[pos] = heap[child];
        pos = child;
    }
    heap[pos] = value;
}

/**Function*************************************************************

  Synopsis    [Orders literal values to group equal and complementary inputs.]

***********************************************************************/
static inline int sn_blast2_compare_lit(const void* pa, const void* pb)
{
    return *(const int*)pa - *(const int*)pb;
}

/**Function*************************************************************

  Synopsis    [Reduces an array of literals by AND or parity in arrival order.]

  Description [Reduce AND or XOR, including the parity of complemented XOR leaves.
               The heap merges early inputs first, leaving late inputs near the root.]

***********************************************************************/
static inline int sn_blast2_reduce(sn_blast2_t* p, int* heap, uint32_t n, bool parity)
{
    int phase = 0;
    uint32_t live = 0;
    if (n > 1) qsort(heap, n, sizeof(int), sn_blast2_compare_lit);
    for (uint32_t i = 0; i < n;)
    {
        uint32_t j = i + 1;
        int lit = heap[i];
        while (j < n && (heap[j] >> 1) == (lit >> 1)) ++j;
        if (parity)
        {
            for (uint32_t k = i; k < j; ++k) phase ^= heap[k] & 1;
            if (((j - i) & 1) && lit > 1) heap[live++] = lit & ~1;
        }
        else
        {
            if (lit == 0 || lit != heap[j - 1]) return 0;
            if (lit != 1) heap[live++] = lit;
        }
        i = j;
    }
    if (!live) return parity ? phase : 1;
    for (uint32_t i = live / 2; i-- > 0;) sn_blast2_sift(p, heap, live, i);
    while (live > 1)
    {
        int a = heap[0];
        heap[0] = heap[--live];
        sn_blast2_sift(p, heap, live, 0);
        heap[0] = parity ? sn_blast2_xor(p, a, heap[0]) : sn_blast2_and(p, a, heap[0]);
        sn_blast2_sift(p, heap, live, 0);
    }
    return heap[0] ^ phase;
}

/**Function*************************************************************

  Synopsis    [Copies a word into reduction scratch space with optional inversion.]

***********************************************************************/
static inline int sn_blast2_reduce_word(sn_blast2_t* p, const int* bits, uint32_t n, bool invert, bool parity)
{
    int* heap = sn_blast_alloc_bits(n);
    for (uint32_t i = 0; i < n; ++i) heap[i] = bits[i] ^ (int)invert;
    int result = sn_blast2_reduce(p, heap, n, parity) ^ (int)invert;
    free(heap);
    return result;
}

/**Function*************************************************************

  Synopsis    [Computes sum and carry with a short path for the latest input.]

  Description [Keep the latest arrival on the short input of the second XOR. Repeated
               and complementary literals can eliminate both half adders altogether.]

***********************************************************************/
static inline void sn_blast2_full_adder(sn_blast2_t* p, int a, int b, int c, int* carry, int* sum)
{
    if (a == b) { *carry = a; *sum = c; return; }
    if (a == c) { *carry = a; *sum = b; return; }
    if (b == c) { *carry = b; *sum = a; return; }
    if (a == (b ^ 1)) { *carry = c; *sum = c ^ 1; return; }
    if (a == (c ^ 1)) { *carry = b; *sum = b ^ 1; return; }
    if (b == (c ^ 1)) { *carry = a; *sum = a ^ 1; return; }
    if (sn_blast2_level(p, a) > sn_blast2_level(p, c)) { int tmp = a; a = c; c = tmp; }
    if (sn_blast2_level(p, b) > sn_blast2_level(p, c)) { int tmp = b; b = c; c = tmp; }
    int flip = a == 1 || b == 1 || c == 1;
    a ^= flip; b ^= flip; c ^= flip;
    int x = sn_blast2_xor(p, a, b);
    int ab = sn_blast2_and(p, a, b);
    int cx = sn_blast2_and(p, c, x);
    *sum = sn_blast2_xor(p, x, c) ^ flip;
    *carry = sn_blast2_or(p, ab, cx) ^ flip;
}

typedef struct sn_blast2_group_t
{
    int generate, propagate, carry;
} sn_blast2_group_t;

/**Function*************************************************************

  Synopsis    [Extends the carry prefix and merges adjacent groups by arrival time.]

  Description [Adjacent segments of a single carry chain. Form an independent upper
               group when the lower group is late. Merge as soon as it catches up.
               Cache the actual carry at each boundary so each group is joined once.]

***********************************************************************/
static inline int sn_blast2_prefix(sn_blast2_t* p, sn_blast2_group_t* stack, unsigned* n, int g, int prop)
{
    if (prop == 0) *n = 0;
    while (*n)
    {
        const sn_blast2_group_t* lo = &stack[*n - 1];
        int earlier = sn_blast_mul_max(sn_blast2_level(p, g), sn_blast2_level(p, prop));
        int lower = sn_blast_mul_max(sn_blast2_level(p, lo->generate), sn_blast2_level(p, lo->propagate));
        if (lower > earlier && *n < 32) break;
        g = sn_blast2_or(p, g, sn_blast2_and(p, prop, lo->generate));
        prop = sn_blast2_and(p, prop, lo->propagate);
        --*n;
        if (!prop) *n = 0;
    }
    int carry = *n ? sn_blast2_or(p, g, sn_blast2_and(p, prop, stack[*n - 1].carry)) : g;
    stack[*n].generate = g;
    stack[*n].propagate = prop;
    stack[*n].carry = carry;
    ++*n;
    return carry;
}

/**Function*************************************************************

  Synopsis    [Computes a sum or difference in place by ripple or prefix addition.]

  Description [a - b = ~(~a + b) at the result width. Ripple and prefix trials
               use identical extended operands and have no external carry output.]

***********************************************************************/
static inline void sn_blast2_add(sn_blast2_t* p, int* a, const int* b, uint32_t width, bool sub, bool ripple)
{
    sn_blast2_group_t stack[32];
    unsigned n = 0;
    int carry = 0;
    for (uint32_t i = 0; i < width; ++i)
    {
        int x = a[i] ^ (int)sub, y = b[i], sum;
        if (ripple)
            sn_blast2_full_adder(p, x, y, carry, &carry, &sum);
        else
        {
            int prop = sn_blast2_xor(p, x, y);
            sum = sn_blast2_xor(p, prop, carry);
            // The OR is already available from the first XOR. It is a
            // level earlier, and generate covers the case x = y = 1.
            // Keep the carry cut when x and y are the same literal.
            if (i + 1 < width)
                carry = sn_blast2_prefix(p, stack, &n, sn_blast2_and(p, x, y), prop ? sn_blast2_or(p, x, y) : 0);
        }
        a[i] = sum ^ (int)sub;
    }
}

/**Function*************************************************************

  Synopsis    [Computes a sum or difference using Sklansky prefixes.]

  Description [Sklansky parallel prefixes. At each doubling, broadcast the carry of
               the low half to every prefix in the high half. Only a carry into a
               result bit is needed, so omit the last bit's generate and propagate.]

***********************************************************************/
static inline void sn_blast2_parallel_add(sn_blast2_t* p, int* a, const int* b, uint32_t n, bool sub)
{
    int* gen = sn_blast_alloc_bits(n);
    int* prop = sn_blast_alloc_bits(n);
    for (uint32_t i = 0; i < n; ++i)
    {
        int x = a[i] ^ (int)sub, y = b[i];
        if (i + 1 < n)
        {
            gen[i] = sn_blast2_and(p, x, y);
            prop[i] = x == y ? 0 : sn_blast2_or(p, x, y);
        }
        a[i] = sn_blast2_xor(p, x, y) ^ (int)sub;
    }
    for (uint32_t d = 1; d < n - 1; d *= 2)
        for (uint32_t i = d; i < n - 1; ++i)
            if (i & d)
            {
                uint32_t lower = (i & ~(d - 1)) - 1;
                gen[i] = sn_blast2_or(p, gen[i], sn_blast2_and(p, prop[i], gen[lower]));
                prop[i] = sn_blast2_and(p, prop[i], prop[lower]);
            }
    for (uint32_t i = 1; i < n; ++i)
        a[i] = sn_blast2_xor(p, a[i], gen[i - 1]);
    free(gen);
    free(prop);
}

/**Function*************************************************************

  Synopsis    [Computes signed or unsigned greater-than by carry propagation.]

  Description [Compare via the carry of a + ~b. Flipping the two sign bits maps
               signed order to unsigned order. An equal bit pair passes its carry.]

***********************************************************************/
static inline int sn_blast2_gt(sn_blast2_t* p, const int* a, const int* b, uint32_t width, bool sign, bool ripple)
{
    sn_blast2_group_t stack[32];
    unsigned n = 0;
    int carry = 0;
    for (uint32_t i = 0; i < width; ++i)
    {
        int flip = sign && i + 1 == width;
        int x = a[i] ^ flip, y = b[i] ^ flip ^ 1;
        if (x == (y ^ 1)) continue;
        int g = sn_blast2_and(p, x, y);
        int prop = x == y ? 0 : sn_blast2_or(p, x, y);
        carry = ripple ? sn_blast2_or(p, g, sn_blast2_and(p, prop, carry))
                       : sn_blast2_prefix(p, stack, &n, g, prop);
    }
    return carry;
}

// For an interval [lo,hi], generate is the carry with carry-in zero.
// Propagate is the AND of all bit propagates. At a split between
// intervals L and H the carry is G_H | (P_H & G_L). Minimize their
// arrival levels separately, then materialize only needed intervals.
typedef struct sn_blast2_segment_t
{
    int gen, prop;
    int gen_level, prop_level;
    unsigned gen_split, prop_split;
} sn_blast2_segment_t;

/**Function*************************************************************

  Synopsis    [Materializes the selected generate or propagate for one interval.]

***********************************************************************/
static inline int sn_blast2_segment(sn_blast2_t* p, sn_blast2_segment_t* table, unsigned n,
                                      unsigned lo, unsigned hi, bool gen)
{
    sn_blast2_segment_t* s = &table[lo * n + hi];
    int* result = gen ? &s->gen : &s->prop;
    if (*result < 0)
    {
        unsigned split = gen ? s->gen_split : s->prop_split;
        int lower = sn_blast2_segment(p, table, n, lo, split, gen);
        int prop = sn_blast2_segment(p, table, n, split + 1, hi, false);
        *result = sn_blast2_and(p, lower, prop);
        if (gen)
        {
            int upper = sn_blast2_segment(p, table, n, split + 1, hi, true);
            *result = sn_blast2_or(p, upper, *result);
        }
    }
    return *result;
}

/**Function*************************************************************

  Synopsis    [Estimates a two-input arrival level with constant propagation.]

  Description [A constant input adds no delay to the other input. This is a timing
               estimate only. Trial cost is measured on the structurally hashed AIG.]

***********************************************************************/
static inline int sn_blast2_join_level(int a, int b)
{
    if (a < 0) return b;
    if (b < 0) return a;
    return 1 + sn_blast_mul_max(a, b);
}

/**Function*************************************************************

  Synopsis    [Plans carry splits for a sum, difference or final borrow.]

  Description [For a sum we need each incoming carry. For a comparison or the
               divider's final borrow we need only the outgoing carry. Bound the
               O(n^3) planning work and O(n^2) storage to small and medium words.]

***********************************************************************/
static inline int sn_blast2_plan(sn_blast2_t* p, int* a, const int* b, unsigned width, bool sub, bool sums)
{
    unsigned n = sums ? width - 1 : width;
    assert(n && n <= SN_BLAST2_PLAN_WIDTH);
    assert(sums || sub);
    sn_blast2_segment_t* table = (sn_blast2_segment_t*)malloc(n * n * sizeof(*table));
    if (!table)
    {
        // The carry of ~a + b is the borrow of a - b.
        if (!sums) return sn_blast2_gt(p, b, a, width, false, false);
        sn_blast2_add(p, a, b, width, sub, false);
        return 0;
    }
    for (unsigned i = 0; i < width; ++i)
    {
        int x = a[i] ^ (int)sub, y = b[i];
        if (i < n)
        {
            sn_blast2_segment_t* bit = &table[i * n + i];
            bit->gen = sn_blast2_and(p, x, y);
            bit->prop = x == y ? 0 : sn_blast2_or(p, x, y);
            bit->gen_level = bit->gen < 2 ? -1 : sn_blast2_level(p, bit->gen);
            bit->prop_level = bit->prop < 2 ? -1 : sn_blast2_level(p, bit->prop);
        }
        if (sums) a[i] = sn_blast2_xor(p, x, y) ^ (int)sub;
    }
    for (unsigned hi = 1; hi < n; ++hi)
    {
        for (unsigned lo = hi; lo-- > 0;)
        {
            sn_blast2_segment_t* cur = &table[lo * n + hi];
            cur->gen = cur->prop = -1;
            cur->gen_level = cur->prop_level = INT_MAX;
            for (unsigned k = lo; k < hi; ++k)
            {
                const sn_blast2_segment_t* l = &table[lo * n + k];
                const sn_blast2_segment_t* h = &table[(k + 1) * n + hi];
                int prop = sn_blast2_join_level(l->prop_level, h->prop_level);
                int mixed = sn_blast2_join_level(l->gen_level, h->prop_level);
                int gen = sn_blast2_join_level(h->gen_level, mixed);
                if (prop <= cur->prop_level)
                {
                    cur->prop_level = prop;
                    cur->prop_split = k;
                }
                if (gen <= cur->gen_level)
                {
                    cur->gen_level = gen;
                    cur->gen_split = k;
                }
            }
        }
    }
    if (sums)
        for (unsigned i = 1; i < width; ++i)
        {
            sn_blast2_segment_t* root = &table[i - 1];
            // Prefer the shortest new high interval that meets the budget
            // when using the actual carry generated for an earlier sum.
            for (unsigned j = i - 1; j > 0; --j)
            {
                sn_blast2_segment_t* h = &table[j * n + i - 1];
                int level = sn_blast2_level(p, table[j - 1].gen);
                int t = sn_blast_mul_max(h->gen_level + 1, sn_blast_mul_max(h->prop_level, level) + 2);
                if (t <= root->gen_level)
                {
                    root->gen_split = j - 1;
                    break;
                }
            }
            int carry = sn_blast2_segment(p, table, n, 0, i - 1, true);
            a[i] = sn_blast2_xor(p, a[i], carry);
        }
    int result = sums ? 0 : sn_blast2_segment(p, table, n, 0, n - 1, true);
    free(table);
    return result;
}

/**Function*************************************************************

  Synopsis    [Conditionally negates a word in place at its declared width.]

  Description [Conditional two's complement for the signed divider. The first set bit
               remains unchanged. All subsequent bits flip when negation is enabled.]

***********************************************************************/
static inline void sn_blast2_cond_negate(sn_blast2_t* p, int* bits, uint32_t width, int sign)
{
    if (!sign) return;
    int seen = 0;
    for (uint32_t i = 0; i < width; ++i)
    {
        int bit = bits[i];
        bits[i] = sn_blast2_xor(p, bit, sn_blast2_and(p, sign, seen));
        seen = sn_blast2_or(p, seen, bit);
    }
}

/**Function*************************************************************

  Synopsis    [Computes quotient or remainder using up to two bits per step.]

  Description [For a radix-four step form T = 4R + two more dividend bits, then
               compare T with B, 2B and 3B in parallel. R < B implies T < 4B, so
               the largest multiple that fits gives both new quotient bits. The
               first step consumes just one bit when the dividend width is odd.
               Switch to one bit per step once the remainder reaches the divisor
               width. This avoids three full-width differences at each later step.]

***********************************************************************/
static inline void sn_blast2_divide_pairs(sn_blast2_t* p, int* a, const int* b, uint32_t n, uint32_t d,
                                           int* rem, bool mod)
{
    int multiples[4][SN_BLAST2_PLAN_WIDTH] = {{0}};
    uint32_t span = d + 2;
    assert(span <= SN_BLAST2_PLAN_WIDTH);
    sn_blast_copy(multiples[1], b, d);
    sn_blast_copy(multiples[2] + 1, b, d);
    sn_blast_copy(multiples[3], b, d);
    sn_blast2_parallel_add(p, multiples[3], multiples[2], span, false);
    for (uint32_t k = n; k;)
    {
        uint32_t step = (k & 1) || n - k >= d ? 1 : 2;
        uint32_t choices = 1u << step;
        k -= step;
        uint32_t live = d < n - k ? d : n - k;
        int diff[4][SN_BLAST2_PLAN_WIDTH] = {{0}};
        int fits[5] = {1}, select[4];
        sn_blast_copy(diff[0], a + k, step);
        sn_blast_copy(diff[0] + step, rem, d);
        for (uint32_t j = 1; j < choices; ++j)
        {
            fits[j] = sn_blast2_plan(p, diff[0], multiples[j], span, true, false) ^ 1;
            sn_blast_copy(diff[j], diff[0], live);
            sn_blast2_add(p, diff[j], multiples[j], live, true, false);
        }
        for (uint32_t j = 0; j < choices; ++j)
            select[j] = sn_blast2_and(p, fits[j], fits[j + 1] ^ 1);
        if (!mod)
        {
            a[k] = sn_blast2_or(p, select[1], fits[3]);
            if (step == 2) a[k + 1] = fits[2];
        }
        for (uint32_t i = 0; i < live; ++i)
        {
            int terms[4];
            for (uint32_t j = 0; j < choices; ++j)
                terms[j] = sn_blast2_and(p, diff[j][i], select[j]) ^ 1;
            rem[i] = sn_blast2_reduce(p, terms, choices, false) ^ 1;
        }
    }
}

/**Function*************************************************************

  Synopsis    [Performs one-bit restoring division of two magnitudes.]

  Description [Restoring division of the magnitudes. With a nonzero d-bit divisor,
               the remainder always fits in d bits. Keep one more bit for the shift
               into the next subtraction. The final borrow is the quotient bit's
               complement. An all-zero divisor requires the original full remainder.]

***********************************************************************/
static inline void sn_blast2_divide_bits(sn_blast2_t* p, int* a, const int* b, uint32_t n, uint32_t d,
                                          int* rem, bool mod)
{
    uint32_t span = d < n ? d + 1 : d;
    int* diff = sn_blast_alloc_bits(span);
    int* shifted = span <= SN_BLAST2_PLAN_WIDTH ? sn_blast_alloc_bits(span) : NULL;
    for (uint32_t i = n; i-- > 0;)
    {
        uint32_t live = n - i < d ? n - i : d;
        int borrow = 0;
        if (shifted)
        {
            shifted[0] = a[i];
            if (span > 1) sn_blast_copy(shifted + 1, rem, span - 1);
            borrow = sn_blast2_plan(p, shifted, b, span, true, false);
        }
        // While the remainder is growing, time the difference prefixes
        // as well. Use the compact stack for the full-width iterations.
        if (shifted && live > 1 && live < d)
        {
            sn_blast_copy(diff, shifted, live);
            sn_blast2_plan(p, diff, b, live, true, true);
        }
        else
        {
            sn_blast2_group_t stack[32];
            unsigned count = 0;
            int carry = 0;
            for (uint32_t k = 0; k < (shifted ? live : span); ++k)
            {
                int x = (k ? rem[k - 1] : a[i]) ^ 1;
                int prop = sn_blast2_xor(p, x, b[k]);
                diff[k] = sn_blast2_xor(p, prop, carry) ^ 1;
                if (shifted && k + 1 == live) break;
                int gen = sn_blast2_and(p, x, b[k]);
                carry = sn_blast2_prefix(p, stack, &count, gen, sn_blast2_or(p, x, b[k]));
            }
            if (!shifted) borrow = carry;
        }
        for (uint32_t k = live; k-- > 0;)
            rem[k] = sn_blast2_mux(p, borrow, k ? rem[k - 1] : a[i], diff[k]);
        if (!mod) a[i] = borrow ^ 1;
    }
    free(shifted);
    free(diff);
}

/**Function*************************************************************

  Synopsis    [Handles signs and selects a division implementation.]

***********************************************************************/
static inline void sn_blast2_divide(sn_blast2_t* p, int* a, int* b, uint32_t n, bool sign, bool mod, bool pairs)
{
    int sa = sign ? a[n - 1] : 0, sb = sign ? b[n - 1] : 0;
    sn_blast2_cond_negate(p, a, n, sa);
    sn_blast2_cond_negate(p, b, n, sb);
    uint32_t d = n;
    while (d > 1 && !b[d - 1]) --d;
    int* rem = sn_blast_alloc_bits(d);
    memset(rem, 0, d * sizeof(int));
    if (pairs && d <= SN_BLAST2_PLAN_WIDTH - 2)
        sn_blast2_divide_pairs(p, a, b, n, d, rem, mod);
    else
        sn_blast2_divide_bits(p, a, b, n, d, rem, mod);
    // A zero divisor produces all ones for the unsigned quotient.
    // Suppress its negation and restore all dividend bits for the remainder.
    int nonzero = sign || (mod && d < n) ? sn_blast2_reduce_word(p, b, d, true, false) : 1;
    if (mod)
        for (uint32_t i = 0; i < n; ++i)
            a[i] = sn_blast2_mux(p, nonzero, i < d ? rem[i] : 0, a[i]);
    if (sign)
    {
        int neg = mod ? sa : sn_blast2_and(p, sn_blast2_xor(p, sa, sb), nonzero);
        sn_blast2_cond_negate(p, a, n, neg);
    }
    free(rem);
}

/**Function*************************************************************

  Synopsis    [Inserts a partial product into its column by arrival time.]

***********************************************************************/
static inline void sn_blast2_mul_push(sn_blast2_t* p, sn_blast_column_t* columns,
                                      uint32_t width, uint32_t col, int literal)
{
    // In a column two copies of x contribute 2*x and x + ~x contributes 1.
    // Search only a short run of equally early bits on very large products.
    while (literal && col < width)
    {
        sn_blast_column_t* c = columns + col;
        uint32_t level = (uint32_t)sn_blast2_level(p, literal);
        uint32_t i = c->size, stop = i > 32 ? i - 32 : 0;
        while (i > stop && c->levels[i - 1] <= level && (c->values[i - 1] >> 1) != (literal >> 1))
            --i;
        if (i == stop || (c->values[i - 1] >> 1) != (literal >> 1))
        {
            sn_blast_column_push(c, literal, level);
            return;
        }
        int old = c->values[i - 1];
        memmove(c->values + i - 1, c->values + i, (c->size - i) * sizeof(int));
        memmove(c->levels + i - 1, c->levels + i, (c->size - i) * sizeof(uint32_t));
        --c->size;
        if (old == literal) ++col;
        else literal = 1;
    }
}

/**Function*************************************************************

  Synopsis    [Compresses earliest arrivals, leaving a late third bit for the prefix adder.]

***********************************************************************/
static inline int * sn_blast2_reduce_columns(sn_blast2_t* p,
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
                column->levels[0] >= (uint32_t)sn_blast2_level(p, b) + 6)
            {
                sum = sn_blast2_xor(p, a, b);
                carry = sn_blast2_and(p, a, b);
            }
            else
            {
                int c = column->values[--column->size];
                sn_blast2_full_adder(p, a, b, c, &carry, &sum);
            }
            sn_blast2_mul_push(p, columns, width, i, sum);
            sn_blast2_mul_push(p, columns, width, i + 1, carry);
        }
        row0[i] = column->size ? column->values[0] : 0;
        row1[i] = column->size > 1 ? column->values[1] : 0;
    }
    sn_blast2_add(p, row0, row1, width, false, ripple);
    free(row1);
    return row0;
}

/**Function*************************************************************

  Synopsis    [Builds arrival-driven unsigned or signed Baugh-Wooley partial products.]

***********************************************************************/
static inline int * sn_blast2_mul_baugh_wooley(sn_blast2_t* p, const int * a, bool a_signed, uint32_t a_width,
                                              const int * b, bool b_signed, uint32_t b_width, uint32_t result_width,
                                              bool ripple)
{
    bool signed_matrix = a_signed && b_signed;
    uint32_t product_width = a_width + b_width;
    uint32_t width = result_width < product_width ? result_width : product_width;
    sn_blast_column_t * columns = sn_blast_columns_alloc(width, 8);
    int * product, * result = sn_blast_alloc_bits(result_width);
    uint32_t i, j;
    for (i = 0; i < a_width && i < width; ++i)
        for (j = 0; j < b_width && j < width - i; ++j)
        {
            int complement = signed_matrix && ((i + 1 == a_width) != (j + 1 == b_width));
            int bit = sn_blast2_and(p, a[i], b[j]) ^ complement;
            sn_blast2_mul_push(p, columns, width, i + j, bit);
        }
    if (signed_matrix)
    {
        sn_blast2_mul_push(p, columns, width, a_width - 1, 1);
        sn_blast2_mul_push(p, columns, width, b_width - 1, 1);
        sn_blast2_mul_push(p, columns, width, product_width - 1, 1);
    }
    product = sn_blast2_reduce_columns(p, columns, width, ripple);
    for (i = 0; i < result_width; ++i)
        result[i] = i < width ? product[i] : (signed_matrix ? product[width - 1] : 0);
    free(product); sn_blast_columns_free(columns, width);
    return result;
}

/**Function*************************************************************

  Synopsis    [Builds Yeh-Jen Booth rows with folded LSB correction and arrival-driven addition.]

***********************************************************************/
static inline int * sn_blast2_mul_booth(sn_blast2_t* p, const int * a, bool a_signed, uint32_t a_width,
                                       const int * b, bool b_signed, uint32_t b_width, uint32_t result_width,
                                       bool ripple)
{
    bool signed_matrix = a_signed && b_signed;
    uint32_t product_width = a_width + b_width;
    uint32_t width = result_width < product_width ? result_width : product_width;
    sn_blast_column_t * columns = sn_blast_columns_alloc(width, 8);
    int * extended = sn_blast_alloc_bits(b_width + 4), * negated = sn_blast_alloc_bits(a_width + 2);
    int * product, * result = sn_blast_alloc_bits(result_width);
    int fill_a = signed_matrix ? a[a_width - 1] : 0, fill_b = signed_matrix ? b[b_width - 1] : 0;
    uint32_t size = 0, i, k;
    extended[size++] = 0;
    for (i = 0; i < b_width; ++i) extended[size++] = b[i];
    if (!signed_matrix) { extended[size++] = fill_b; extended[size++] = fill_b; }
    if (!(size & 1)) extended[size++] = fill_b;
    for (k = 0; k + 2 < size && k < width; k += 2)
    {
        int qm = extended[k], q = extended[k + 1], neg = extended[k + 2];
        int one = sn_blast2_xor(p, q, qm);
        int two = sn_blast2_and(p, sn_blast2_xor(p, neg, q), one ^ 1);
        int negc = sn_blast2_and(p, neg, sn_blast2_and(p, q, qm) ^ 1);
        int lsb = sn_blast2_and(p, one, a[0]);
        int cin = sn_blast2_or(p, sn_blast2_and(p, neg, sn_blast2_and(p, q ^ 1, qm ^ 1)),
                                      sn_blast2_and(p, one, sn_blast2_and(p, neg, a[0] ^ 1)));
        int pp = 0, sign;
        negated[0] = neg;
        for (i = 0; i <= a_width; ++i)
            negated[i + 1] = sn_blast2_xor(p, i == a_width ? fill_a : a[i], neg);
        for (i = 0; i <= a_width; ++i)
        {
            pp = sn_blast2_or(p, sn_blast2_and(p, one, negated[i + 1]),
                                      sn_blast2_and(p, two, negated[i]));
            if (i && !(signed_matrix && i == a_width))
                sn_blast2_mul_push(p, columns, width, k + i, pp);
        }
        sn_blast2_mul_push(p, columns, width, k, lsb);
        sn_blast2_mul_push(p, columns, width, k + 1, cin);
        if (signed_matrix) --i;
        sign = signed_matrix ? pp : negc;
        if (k == 0)
        {
            sn_blast2_mul_push(p, columns, width, k + i, sign);
            sn_blast2_mul_push(p, columns, width, k + i + 1, sign);
            sn_blast2_mul_push(p, columns, width, k + i + 2, sign ^ 1);
        }
        else
        {
            sn_blast2_mul_push(p, columns, width, k + i, sign ^ 1);
            sn_blast2_mul_push(p, columns, width, k + i + 1, 1);
        }
    }
    product = sn_blast2_reduce_columns(p, columns, width, ripple);
    for (i = 0; i < result_width; ++i)
        result[i] = i < width ? product[i] : (signed_matrix ? product[width - 1] : 0);
    free(extended); free(negated); free(product);
    sn_blast_columns_free(columns, width);
    return result;
}

/**Function*************************************************************

  Synopsis    [Builds a radix-four product with a shared triple of the multiplicand.]

  Description [Non-overlapping base-four digits. Compute 3A once, then select
               0, A, 2A or 3A for every pair of multiplier bits. Only the highest
               digit of a signed multiplier can be negative. Its patterns 10 and 11
               mean -2 and -1. Complement the selected multiple and add the sign
               in column k for these patterns.]

***********************************************************************/
static inline int* sn_blast2_mul_radix4(sn_blast2_t* p, const int* a, uint32_t wa, const int* b, uint32_t wb,
                                         uint32_t width, bool sign)
{
    if (wa > width) wa = width;
    if (wb > width) wb = width;
    while (wa > 1 && a[wa - 1] == (sign ? a[wa - 2] : 0)) --wa;
    while (wb > 1 && b[wb - 1] == (sign ? b[wb - 2] : 0)) --wb;
    uint32_t n = wa + wb < width ? wa + wb : width;
    uint32_t len = wa + 2;
    sn_blast_column_t* cols = sn_blast_columns_alloc(n, 8);
    int* x = sn_blast_alloc_bits(len);
    int* triple = sn_blast_alloc_bits(len);
    int* result = sn_blast_alloc_bits(width);
    memset(result, 0, n * sizeof(int));
    for (uint32_t i = 0; i < len; ++i)
    {
        x[i] = i < wa ? a[i] : sign ? a[wa - 1] : 0;
        triple[i] = i ? x[i - 1] : 0;
    }
    sn_blast2_parallel_add(p, triple, x, len, false);
    for (uint32_t k = 0; k < wb; k += 2)
    {
        int lo = b[k], hi = k + 1 < wb ? b[k + 1] : sign ? lo : 0;
        if (!lo && !hi) continue;
        bool last = sign && k + 2 >= wb;
        if (last) sn_blast2_mul_push(p, cols, n, k, hi);
        int one = sn_blast2_and(p, lo, hi ^ 1);
        int two = sn_blast2_and(p, lo ^ 1, hi);
        int both = sn_blast2_and(p, lo, hi);
        for (uint32_t i = 0; i < len && k + i < n; ++i)
        {
            int twice = i ? x[i - 1] : 0;
            int terms[3] = {sn_blast2_and(p, one, x[i]) ^ 1,
                            sn_blast2_and(p, two, twice ^ (int)last) ^ 1,
                            sn_blast2_and(p, both, last ? x[i] ^ 1 : triple[i]) ^ 1};
            int pp = sn_blast2_reduce(p, terms, 3, false) ^ 1;
            // Replace a negatively weighted sign bit by its complement
            // and record a subtraction of one at the same position.
            if (sign && i + 1 == len)
            {
                pp ^= 1;
                result[k + i] = 1;
            }
            sn_blast2_mul_push(p, cols, n, k + i, pp);
        }
    }
    // Subtract the recorded mask from zero, one column at a time.
    int borrow = 0;
    for (uint32_t i = 0; i < n; ++i)
    {
        sn_blast2_mul_push(p, cols, n, i, result[i] ^ borrow);
        borrow |= result[i];
    }
    free(triple);
    free(x);
    int* product = sn_blast2_reduce_columns(p, cols, n, false);
    sn_blast_columns_free(cols, n);
    for (uint32_t i = 0; i < width; ++i)
        result[i] = i < n ? product[i] : sign ? product[n - 1] : 0;
    free(product);
    return result;
}

/**Function*************************************************************

  Synopsis    [Orders shift or mux stages by control arrival time.]

  Description [Stable sort on select arrival, with an alternative tie break for
               equal arrivals. Constants go first to prune the remaining mux stages.]

***********************************************************************/
static inline void sn_blast2_stages(sn_blast2_t* p, const int* select, uint32_t n, bool reverse, uint32_t* order)
{
    assert(n <= 32);
    for (uint32_t i = 0; i < n; ++i)
    {
        uint32_t j = i, k = reverse ? n - 1 - i : i;
        int level = select[k] < 2 ? -1 : sn_blast2_level(p, select[k]);
        while (j && select[order[j - 1]] >= 2 && sn_blast2_level(p, select[order[j - 1]]) > level)
        {
            order[j] = order[j - 1];
            --j;
        }
        order[j] = k;
    }
}

/**Function*************************************************************

  Synopsis    [Returns one shifted bit with the appropriate fill outside the word.]

***********************************************************************/
static inline int sn_blast2_shift_bit(const int* bits, uint32_t width, uint32_t bit,
                                       uint64_t distance, bool left, int fill)
{
    if (left) return bit >= distance ? bits[bit - distance] : 0;
    return bit + distance < width ? bits[bit + distance] : fill;
}

/**Function*************************************************************

  Synopsis    [Builds a barrel shifter with single or paired stages.]

***********************************************************************/
static inline int* sn_blast2_shift(sn_blast2_t* p, sn_blast_ctx_t* ctx, sn_obj_id_t object,
                                    bool left, bool arithmetic, unsigned choice)
{
    const sn_module_t* m = ctx->module;
    sn_obj_id_t value_id = sn_obj_fanin(m, object, 0);
    sn_obj_id_t amount_id = sn_obj_fanin(m, object, 1);
    uint32_t width = sn_obj_width(m, object);
    uint32_t value_width = sn_obj_width(m, value_id);
    uint32_t amount_width = sn_obj_width(m, amount_id);
    uint32_t work_width = width > value_width ? width : value_width;
    int* current = sn_blast_extend(ctx, value_id, work_width, sn_obj_is_signed(m, value_id));
    const int* amount = sn_blast_eval(ctx, amount_id);
    int fill = arithmetic && !left && sn_obj_is_signed(m, value_id) ? current[work_width - 1]
                                                                    : Mini_AigLitConst0();
    uint32_t useful_stages = 0;
    // SN widths are capped below 2^31, so this unsigned shift never reaches 32.
    while ((UINT32_C(1) << useful_stages) < work_width)
        useful_stages++;
    uint32_t stage_count = amount_width < useful_stages ? amount_width : useful_stages;
    uint32_t order[32];
    sn_blast2_stages(p, amount, stage_count, !(choice & 1), order);
    for (uint32_t i = 0; i < stage_count; ++i)
    {
        uint32_t stage = order[i];
        if (!amount[stage]) continue;
        uint64_t distance = UINT64_C(1) << stage;
        int* next = sn_blast_alloc_bits(work_width);
        // A pair of stages can use a shared 2-to-4 decoder. Shifted-in
        // constants and repeated signs often eliminate several terms.
        if (choice >= 3 && i + 1 < stage_count && amount[stage] > 1 && amount[order[i + 1]] > 1)
        {
            uint32_t other = order[++i];
            uint64_t step = UINT64_C(1) << other;
            uint64_t offsets[4] = {0, distance, step, distance + step};
            int decoded[4];
            for (int k = 0; k < 4; ++k)
                decoded[k] = sn_blast2_and(p, amount[stage] ^ 1 ^ (k & 1), amount[other] ^ 1 ^ (k >> 1));
            for (uint32_t bit = 0; bit < work_width; ++bit)
            {
                int terms[4];
                for (int k = 0; k < 4; ++k)
                {
                    int x = sn_blast2_shift_bit(current, work_width, bit, offsets[k], left, fill);
                    terms[k] = sn_blast2_and(p, decoded[k], x) ^ 1;
                }
                next[bit] = sn_blast2_reduce(p, terms, 4, false) ^ 1;
            }
        }
        else
            for (uint32_t bit = 0; bit < work_width; ++bit)
            {
                int x = sn_blast2_shift_bit(current, work_width, bit, distance, left, fill);
                next[bit] = sn_blast2_mux(p, amount[stage], x, current[bit]);
            }
        free(current);
        current = next;
    }
    if (amount_width > useful_stages)
    {
        int overshift = sn_blast2_reduce_word(p, amount + useful_stages, amount_width - useful_stages, true, false);
        for (uint32_t bit = 0; bit < work_width; bit++)
            current[bit] = sn_blast2_mux(p, overshift, fill, current[bit]);
    }
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t bit = 0; bit < width; bit++)
        result[bit] = current[bit];
    free(current);
    return result;
}

/**Function*************************************************************

  Synopsis    [Checks whether the data input can be read as a constant table.]

***********************************************************************/
static inline bool sn_blast2_const_table(const sn_module_t* m, sn_obj_id_t id)
{
    sn_obj_type_t type = sn_obj_type(m, id);
    return type == SN_CONST0 || type == SN_CONST1 || type == SN_CONST;
}

/**Function*************************************************************

  Synopsis    [Builds shared minterms in the requested address order.]

  Description [Build the minterms once for all data bits of one binary mux. The
               selector permutation is also used to permute the leaves below.]

***********************************************************************/
static inline void sn_blast2_decode(sn_blast2_t* p, const int* select, const uint32_t* order,
                                    uint32_t n, int* decoded)
{
    int lits[9];
    assert(n <= 9);
    for (uint32_t i = 0; i < (1u << n); ++i)
    {
        for (uint32_t j = 0; j < n; ++j)
            lits[j] = select[order[j]] ^ (int)((i >> j) & 1) ^ 1;
        decoded[i] = sn_blast2_reduce(p, lits, n, false);
    }
}

/**Function*************************************************************

  Synopsis    [Implements a four-input cofactor using shared decoded literals.]

  Description [For a 4-bit address group choose the less populated polarity of each
               truth table. Use the first entry to break ties so complements share
               exactly the same cone. Adjacent pairs give different outputs a chance
               to reuse partial sums even when their full functions differ.]

***********************************************************************/
static inline int sn_blast2_cofactor(sn_blast2_t* p, const int* values, const int* decoded)
{
    int terms[16], ones = 0;
    for (int i = 0; i < 16; ++i) ones += values[i];
    int phase = ones > 8 || (ones == 8 && values[0]);
    for (int i = 0; i < 16; ++i) terms[i] = values[i] == phase ? 0 : decoded[i];
    for (int n = 16; n > 1; n >>= 1)
        for (int i = 0; i < n; i += 2)
            terms[i >> 1] = sn_blast2_or(p, terms[i], terms[i + 1]);
    return terms[0] ^ phase;
}

/**Function*************************************************************

  Synopsis    [Tests two AND nodes for a common input.]

  Description [Find a common input of two ANDs. Read the literals into local arrays
               before recursing, since adding nodes may move graph storage.]

***********************************************************************/
static inline bool sn_blast2_common(const sn_blast2_t* p, int a, int b)
{
    if (((a ^ b) & 1) || !sn_blast2_is_and(p, a >> 1) || !sn_blast2_is_and(p, b >> 1))
        return false;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            if (sn_blast2_fanin(p, a >> 1, i) == sn_blast2_fanin(p, b >> 1, j))
                return true;
    return false;
}

/**Function*************************************************************

  Synopsis    [Factors common logic out of a bounded mux cone.]

  Description [M(c, x & y, x & z) = x & M(c, y, z). With no direct match,
               distribute M over two ANDs only if doing so exposes a common input
               one level below. Both data inputs can have the same inverted phase.
               Only preexisting nodes may contribute to the estimated saving.]

***********************************************************************/
static inline int sn_blast2_factor_mux(sn_blast2_t* p, int c, int a, int b, unsigned depth)
{
    if (!depth || !sn_blast2_level(p, c) || a < 2 || b < 2 || (a >> 1) == (b >> 1) ||
        ((a ^ b) & 1) || !sn_blast2_is_and(p, a >> 1) || !sn_blast2_is_and(p, b >> 1))
        return sn_blast2_mux(p, c, a, b);
    int x[2] = {sn_blast2_fanin(p, a >> 1, 0), sn_blast2_fanin(p, a >> 1, 1)};
    int y[2] = {sn_blast2_fanin(p, b >> 1, 0), sn_blast2_fanin(p, b >> 1, 1)};
    bool old = (a >> 1) < p->first_trial_node && (b >> 1) < p->first_trial_node;
    for (unsigned pass = 0; pass < (depth > 1 ? 2u : 1u); ++pass)
        for (int i = 0; i < 2; ++i)
            for (int j = 0; j < 2; ++j)
            {
                if (pass ? !sn_blast2_common(p, x[i], y[j]) : x[i] != y[j]) continue;
                if (old) p->bypassed += 2;
                int left = pass ? sn_blast2_factor_mux(p, c, x[i], y[j], depth - 1) : x[i];
                int right = sn_blast2_factor_mux(p, c, x[1-i], y[1-j], depth - 1);
                return sn_blast2_and(p, left, right) ^ (a & 1);
            }
    return sn_blast2_mux(p, c, a, b);
}

static inline int sn_blast2_read_mux(const sn_blast2_t* p, int lit, int* a, int* b);

/**Function*************************************************************

  Synopsis    [Detects a conditional XOR permutation of the data address.]

  Description [A common control may permute the data words by an XOR of their index.
               If high[i] == low[i ^ mask] at every bit, XOR the control into just
               those address bits and use a single decoder on the low data. A word
               independent of the control contributes identical cofactors.]

***********************************************************************/
static inline int* sn_blast2_fold_address(sn_blast2_t* p, const int* select, const int* data,
                                          uint32_t n, uint32_t width, int* address)
{
    assert(n <= 4);
    uint32_t words = 1u << n, size = words * width;
    int x, y, control = 0;
    for (uint32_t i = 0; i < size; ++i)
    {
        int c = sn_blast2_read_mux(p, data[i], &x, &y);
        if (c && (x >> 1) != (y >> 1)) { control = c; break; }
    }
    if (!control) return NULL;
    int* low = sn_blast_alloc_bits(size);
    int* high = sn_blast_alloc_bits(size);
    for (uint32_t i = 0; i < size; ++i)
    {
        int c = sn_blast2_read_mux(p, data[i], &x, &y);
        if ((c >> 1) == (control >> 1))
        {
            low[i] = c == control ? y : x;
            high[i] = c == control ? x : y;
        }
        else low[i] = high[i] = data[i];
    }
    for (uint32_t mask = 1; mask < words; ++mask)
    {
        uint32_t j = 0;
        for (; j < words; ++j)
            if (memcmp(low + j * width, high + (j ^ mask) * width, width * sizeof(int))) break;
        if (j != words) continue;
        for (uint32_t i = 0; i < n; ++i)
            address[i] = ((mask >> i) & 1) ? sn_blast2_xor(p, select[i], control) : select[i];
        free(high);
        return low;
    }
    free(low);
    free(high);
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Synthesizes eight binary linear forms with shared XORs.]

  Description [For a binary linear map with eight inputs, each form fits in a byte.
               dist[f] is the minimum number of currently available forms whose XOR
               gives f. Add a pair that shortens many rows, preferring shallow pairs.
               A new form is needed at most once in each sum, so one relaxation per
               distance suffices. A bounded search can always fall back to the ROM.]

***********************************************************************/
static inline bool sn_blast2_linear8(sn_blast2_t* p, const int* in, const uint8_t* rows,
                                     int count, int* out, bool transpose)
{
    enum { capacity = 64 };
    int left[capacity], right[capacity], level[capacity] = {0}, lit[capacity];
    int form[capacity], position[256] = {0}, dist[256] = {0};
    assert(count <= 22);
    for (int i = 1; i < 256; ++i) dist[i] = (i & 1) + dist[i >> 1];
    int n = 8;
    for (int i = 0; i < n; ++i)
    {
        form[i] = 1 << i;
        position[form[i]] = i;
    }
    for (;;)
    {
        int best = INT_MIN, selected = 0, a = 0, b = 0;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j)
            {
                int v = form[i] ^ form[j];
                if (dist[v] <= 1) continue;
                int gain = 0;
                for (int k = 0; k < count; ++k)
                {
                    int f = rows[k];
                    if (dist[f ^ v] + 1 < dist[f])
                        gain += 10 - dist[f] + (f == v);
                }
                if (!gain) continue;
                int score = gain - 3 * sn_blast_mul_max(level[i], level[j]);
                if (score <= best) continue;
                best = score;
                selected = v;
                a = i;
                b = j;
            }
        if (!selected) break;
        if (n == capacity) return false;
        left[n] = a;
        right[n] = b;
        level[n] = 1 + sn_blast_mul_max(level[a], level[b]);
        position[selected] = n;
        form[n++] = selected;
        for (int i = 0; i < 256; ++i)
            if (dist[i] > dist[i ^ selected] + 1)
                dist[i] = dist[i ^ selected] + 1;
    }
    for (int k = 0; k < count; ++k)
        if (dist[rows[k]] > 1) return false;
    if (transpose)
    {
        // Reverse all edges. A fanout becomes an XOR of the values
        // returned by its consumers, including the external inputs.
        for (int i = n - 1; i >= 0; --i)
        {
            int terms[capacity + 22], size = 0;
            for (int k = 0; k < count; ++k)
                if (rows[k] && position[rows[k]] == i) terms[size++] = in[k];
            for (int j = n - 1; j > i && j >= 8; --j)
                if (left[j] == i || right[j] == i) terms[size++] = lit[j];
            lit[i] = sn_blast2_reduce(p, terms, size, true);
        }
        sn_blast_copy(out, lit, 8);
    }
    else
    {
        sn_blast_copy(lit, in, 8);
        for (int i = 8; i < n; ++i)
            lit[i] = sn_blast2_xor(p, lit[left[i]], lit[right[i]]);
        for (int k = 0; k < count; ++k)
            out[k] = rows[k] ? lit[position[rows[k]]] : 0;
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Multiplies two bytes in the polynomial basis of GF(256).]

  Description [Polynomial basis for GF(256) modulo x^8 + x^4 + x^3 + x + 1.
               Arithmetic on bytes is used only to recognize the function.]

***********************************************************************/
static inline unsigned sn_blast2_field_mul(unsigned x, unsigned y)
{
    unsigned r = 0;
    while (y)
    {
        if (y & 1) r ^= x;
        y >>= 1;
        x = (x << 1) ^ ((x & 128) ? 0x11bu : 0u);
    }
    return r;
}

/**Function*************************************************************

  Synopsis    [Checks all table entries and derives the maps around inversion.]

  Description [Test both the permutation and its inverse for T(x) = L(1/x) ^ c,
               with 1/0 defined as zero. Derive L from the eight basis vectors
               and check every entry. Return the two linear maps and translations
               in input -> reciprocal in tower coordinates -> output order.]

***********************************************************************/
static inline bool sn_blast2_field_maps(const uint8_t* table, uint8_t* enter, uint8_t* leave,
                                        int* before, int* after)
{
    // Products of the ordered pairs (u,u+1), (v,v+1), (w,w+1),
    // w=188, v=92, u=254. w(w+1)=1, v(v+1)=w, u^16=u+1.
    static const uint8_t basis[8] = {0x6e,0x8c,0x64,0x78,0xde,0x60,0x68,0x29};
    uint8_t inverse[256], recip[256], polynomial[256], tower[256], linear[256];
    bool seen[256] = {false};
    for (int x = 0; x < 256; ++x)
    {
        if (seen[table[x]]) return false;
        seen[table[x]] = true;
        inverse[table[x]] = (uint8_t)x;
        unsigned r = x;
        for (int i = 0; i < 6; ++i)
            r = sn_blast2_field_mul(sn_blast2_field_mul(r, r), x);
        recip[x] = (uint8_t)sn_blast2_field_mul(r, r); // x^254
        int y = 0;
        for (int i = 0; i < 8; ++i)
            if ((x >> i) & 1) y ^= basis[i];
        polynomial[x] = (uint8_t)y;
        tower[y] = (uint8_t)x;
    }
    for (int reverse = 0; reverse <= 1; ++reverse)
    {
        const uint8_t* t = reverse ? inverse : table;
        int x = 0;
        for (; x < 256; ++x)
        {
            int y = 0;
            for (int i = 0; i < 8; ++i)
                if ((x >> i) & 1) y ^= t[recip[1 << i]] ^ t[0];
            if (y != (t[recip[x]] ^ t[0])) break;
            linear[x] = (uint8_t)y;
        }
        if (x != 256) continue;
        // The inverse of L(1/x) ^ c is 1/L^-1(x ^ c).
        *before = reverse ? t[0] : 0;
        *after = reverse ? 0 : t[0];
        for (x = 0; x < 256; ++x)
        {
            enter[reverse ? linear[x] : x] = tower[x];
            leave[x] = reverse ? polynomial[x] : linear[polynomial[x]];
        }
        return true;
    }
    return false;
}

/**Function*************************************************************

  Synopsis    [Builds a recognized byte permutation using a tower field inverse.]

  Description [In the normal basis above, 4-bit multiplication uses nine ANDs.
               The factors are the parities selected by forms[], and the output
               contribution of product j is column[j]. The middle inverse uses
               the same nine forms applied directly to the inverse of the norm.]

***********************************************************************/
static inline int* sn_blast2_field(sn_blast2_t* p, const int* select, const uint8_t* table)
{
    static const uint8_t forms[9] = {1,2,3,4,8,12,5,10,15};
    static const uint8_t column[9] = {1,2,3,4,8,12,10,15,5};
    // For x = a*u + b*(u+1), the norm is a*b + u*(u+1)*(a+b)^2.
    // These four masks express the linear correction on a+b.
    static const uint8_t correction[4] = {3,2,10,5};
    uint8_t enter[256], leave[256], rows[22] = {0}, columns[18];
    int before, after;
    if (!sn_blast2_field_maps(table, enter, leave, &before, &after)) return NULL;
    int input[8], x[22], products[18], norm[4], v[9];
    for (int i = 0; i < 8; ++i)
    {
        input[i] = select[i] ^ ((before >> i) & 1);
        int basis_bits = enter[1 << i];
        for (int j = 0; j < 22; ++j)
        {
            int mask = j < 9 ? forms[j] : j < 18 ? forms[j - 9] << 4 : correction[j - 18] * 17;
            int bits = basis_bits & mask;
            bits ^= bits >> 4;
            bits ^= bits >> 2;
            rows[j] |= (uint8_t)(((bits ^ (bits >> 1)) & 1) << i);
        }
    }
    if (!sn_blast2_linear8(p, input, rows, 22, x, false)) return NULL;
    for (int i = 0; i < 9; ++i) products[i] = sn_blast2_and(p, x[i], x[i + 9]);
    int cross[2];
    cross[1] = sn_blast2_xor(p, products[6], products[7]);
    cross[0] = sn_blast2_xor(p, products[7], products[8]);
    for (int i = 0; i < 4; ++i)
    {
        int k = 3 * (i / 2);
        int terms[4] = {products[k + i % 2], products[k + 2], cross[i % 2], x[18 + i]};
        norm[i] = sn_blast2_reduce(p, terms, 4, true);
    }

    // SOP covers for parity(forms[j] & inverse16[norm]), where inverse16
    // in this basis is 0,4,12,8,1,10,14,13,3,11,5,9,2,7,6,15.
    // The first entry gives the output phase. Each remaining byte (m,v)
    // denotes the cube (norm & m) == v, with m in the upper nibble.
    static const uint8_t covers[9][6] = {
        {0,0x77,0x99,0xc8,0xf4}, {1,0x62,0xb0,0xb3,0xc0}, {1,0x60,0xc0,0xdd},
        {0,0x32,0x66,0xdd,0xf1}, {1,0x30,0x98,0xe0,0xec}, {1,0x30,0x77,0x90},
        {1,0x55,0xb3,0xec,0xf0,0xfa}, {1,0x71,0xa0,0xd4,0xfa,0xff}, {0,0x71,0xb3,0xd4,0xec}
    };
    for (int j = 0; j < 9; ++j)
    {
        int cubes[5], n = 0;
        for (int i = 1; i < 6 && covers[j][i]; ++i)
        {
            int cube = covers[j][i], terms[4], size = 0;
            for (int k = 0; k < 4; ++k)
                if ((cube >> (k + 4)) & 1)
                    terms[size++] = norm[k] ^ 1 ^ ((cube >> k) & 1);
            cubes[n++] = sn_blast2_reduce(p, terms, size, false) ^ 1;
        }
        v[j] = sn_blast2_reduce(p, cubes, n, false) ^ 1 ^ covers[j][0];
    }

    // Multiply the conjugate (b,a) by the inverse norm and combine
    // the product columns with the final linear map.
    for (int i = 0; i < 18; ++i)
    {
        products[i] = sn_blast2_and(p, v[i % 9], x[i < 9 ? i + 9 : i - 9]);
        columns[i] = leave[column[i % 9] << (4 * (i / 9))];
    }
    int* result = sn_blast_alloc_bits(8);
    if (!sn_blast2_linear8(p, products, columns, 18, result, true))
    {
        free(result);
        return NULL;
    }
    for (int i = 0; i < 8; ++i) result[i] ^= (after >> i) & 1;
    return result;
}

/**Function*************************************************************

  Synopsis    [Builds one binary mux or constant ROM candidate.]

***********************************************************************/
static inline int* sn_blast2_bmux(sn_blast2_t* p, sn_blast_ctx_t* ctx, sn_obj_id_t object, unsigned choice)
{
    const sn_module_t* m = ctx->module;
    sn_obj_id_t selector = sn_obj_fanin(m, object, 0), table = sn_obj_fanin(m, object, 1);
    const int* select = sn_blast_eval(ctx, selector);
    const int* data = sn_blast2_const_table(m, table) ? NULL : sn_blast_eval(ctx, table);
    uint32_t n = sn_obj_width(m, selector), width = sn_obj_width(m, object);
    assert(n < 31);
    uint32_t order[32], count = 1u << n;
    // A wide 4:1 mux omits the decode trial. Its two factoring trials
    // have indices 3,4 instead of 4,5. Constant ROMs keep their own order.
    bool factor = data && (choice >= 4 || (choice == 3 && n == 2 && width > 4));
    bool reverse = choice == 2 || (factor && choice == (n == 2 && width > 4 ? 4u : 5u));
    int address[4];
    int* folded = NULL;
    if (choice == 3 && !factor && data && n >= 3 && n <= 4 && width >= 2)
    {
        folded = sn_blast2_fold_address(p, select, data, n, width, address);
        if (folded) { data = folded; select = address; }
    }
    if (!data && choice == 4 && n == 8 && width == 8)
    {
        uint8_t bytes[256] = {0};
        for (uint32_t i = 0; i < 2048; ++i)
            bytes[i / 8] |= (uint8_t)(sn_const_bit(m, table, i) << (i % 8));
        int* result = sn_blast2_field(p, select, bytes);
        if (result) return result;
    }
    sn_blast2_stages(p, select, n, reverse, order);
    // A small six-input table admits 15 ways to choose two high
    // decoder inputs. Try each of the other four inputs at the root of
    // the low mux trees. The first trial retains the full arrival order.
    if (choice > 3 && !data && n == 6)
    {
        unsigned pair = (choice - 3) % 15;
        unsigned hi = 5;
        while (pair >= hi) { pair -= hi; --hi; }
        unsigned lo = hi - 1 - pair;
        uint32_t a = order[lo], b = order[hi];
        unsigned j = 0;
        for (unsigned i = 0; i < 6; ++i)
            if (i != lo && i != hi) order[j++] = order[i];
        order[4] = a;
        order[5] = b;
        unsigned root = 3 - (choice - 3) / 15;
        uint32_t tmp = order[root];
        order[root] = order[3];
        order[3] = tmp;
    }
    // Permute the leaves consistently with the new selector order.
    int* index = sn_blast_alloc_bits(count);
    index[0] = 0;
    for (uint32_t i = 0; i < n; ++i)
        for (uint32_t j = 0; j < (1u << i); ++j)
            index[j + (1u << i)] = index[j] | (1 << order[i]);
    // A shared decoder can replace many repeated binary decisions. For
    // constant tables form 16-entry cofactors in parallel with the high
    // decoder. For small tables a binary tree on the low bits is cheaper.
    bool decode = choice >= 3 && !factor;
    uint32_t low = !decode ? n : data ? 0 : 4;
    // A narrow 8:1 mux with logic on every data bit can benefit from
    // one binary stage below a shared 2-to-4 decoder. Keep the full
    // decode for banks wide enough to amortize all eight minterms.
    if (decode && data && width <= 4 && n == 3)
    {
        uint32_t i = 0;
        while (i < count * width && sn_blast2_level(p, data[i]) > 0) ++i;
        if (i == count * width) low = 1;
    }
    uint32_t groups = count >> low;
    bool split = decode && !data && n >= 7;
    int low_decode[16];
    int* high_decode = decode ? sn_blast_alloc_bits(groups) : NULL;
    if (decode) sn_blast2_decode(p, select, order + low, n - low, high_decode);
    if (split) sn_blast2_decode(p, select, order, low, low_decode);
    int* values = sn_blast_alloc_bits(count);
    int* result = sn_blast_alloc_bits(width);
    for (uint32_t bit = 0; bit < width; ++bit)
    {
        for (uint32_t i = 0; i < count; ++i)
        {
            uint32_t offset = index[i] * width + bit;
            values[i] = data ? data[offset] : (int)sn_const_bit(m, table, offset);
        }
        if (split)
            for (uint32_t i = 0; i < groups; ++i)
                values[i] = sn_blast2_cofactor(p, values + 16 * i, low_decode);
        else
            for (uint32_t i = 0; i < low; ++i)
                for (uint32_t j = 0; j < (count >> (i + 1)); ++j)
                {
                    int a = values[2 * j + 1], b = values[2 * j];
                    int phase = decode ? a & 1 : 0;
                    int s = select[order[i]];
                    values[j] = factor ? sn_blast2_factor_mux(p, s, a, b, 4)
                                       : sn_blast2_mux(p, s, a ^ phase, b ^ phase) ^ phase;
                }
        if (decode)
        {
            for (uint32_t i = 0; i < groups; ++i)
                values[i] = sn_blast2_and(p, high_decode[i], values[i]) ^ 1;
            result[bit] = sn_blast2_reduce(p, values, groups, false) ^ 1;
        }
        else result[bit] = values[0];
    }
    free(folded);
    free(high_decode);
    free(index);
    free(values);
    return result;
}

// A selected data bit only needs its value under the corresponding
// select condition. Collect a small set of literals known to be true.
// Only positive ANDs imply both children. Never assume one-hot selects.
typedef struct sn_blast2_facts_t
{
    uint64_t mask[4];
    int lits[255];
    unsigned size;
    int least;
} sn_blast2_facts_t;

/**Function*************************************************************

  Synopsis    [Collects literals implied by a true select condition.]

***********************************************************************/
static inline void sn_blast2_facts(const sn_blast2_t* p, int select, sn_blast2_facts_t* facts)
{
    facts->lits[0] = select;
    memset(facts->mask, 0, sizeof(facts->mask));
    facts->size = 1;
    facts->least = select >> 1;
    for (unsigned i = 0; i < facts->size && facts->size + 2 <= sizeof(facts->lits) / sizeof(int); ++i)
    {
        int lit = facts->lits[i];
        if ((lit & 1) || !sn_blast2_is_and(p, lit >> 1)) continue;
        facts->lits[facts->size++] = sn_blast2_fanin(p, lit >> 1, 0);
        facts->lits[facts->size++] = sn_blast2_fanin(p, lit >> 1, 1);
    }
    // The mask is only a prefilter. Check the full literal on a hit.
    for (unsigned i = 0; i < facts->size; ++i)
    {
        int v = facts->lits[i] >> 1;
        if (v < facts->least) facts->least = v;
        facts->mask[(v >> 6) & 3] |= UINT64_C(1) << (v & 63);
    }
}

static inline int sn_blast2_under(const sn_blast2_t* p, const sn_blast2_facts_t* facts, int lit, unsigned* budget);

/**Function*************************************************************

  Synopsis    [Simplifies a positive variable under a bounded set of assumptions.]

  Description [Simplify a positive variable only under the facts. Return a constant
               or an existing literal. Neither the input graph nor its memoized SN
               outputs change. A failed simplification always keeps the original bit.]

***********************************************************************/
static inline int sn_blast2_under_var(const sn_blast2_t* p, const sn_blast2_facts_t* facts, int v, unsigned* budget)
{
    if (facts->mask[(v >> 6) & 3] & (UINT64_C(1) << (v & 63)))
        for (unsigned i = 0; i < facts->size; ++i)
            if (v == (facts->lits[i] >> 1)) return 2 * v == facts->lits[i];
    if (!sn_blast2_is_and(p, v)) return 2 * v;
    --*budget;
    int a = sn_blast2_fanin(p, v, 0), b = sn_blast2_fanin(p, v, 1);
    int x = sn_blast2_under(p, facts, a, budget);
    if (!x) return 0;
    int y = sn_blast2_under(p, facts, b, budget);
    if (!y || x == (y ^ 1)) return 0;
    if (x == 1 || x == y) return y;
    if (y == 1) return x;
    if (x == a && y == b) return 2 * v;
    int result = x < y ? sn_blast2_find(p, x, y) : sn_blast2_find(p, y, x);
    return result ? result : 2 * v;
}

/**Function*************************************************************

  Synopsis    [Applies a select condition to a literal within the traversal budget.]

***********************************************************************/
static inline int sn_blast2_under(const sn_blast2_t* p, const sn_blast2_facts_t* facts, int lit, unsigned* budget)
{
    int v = lit >> 1, c = facts->lits[0];
    // An earlier node cannot depend on any of the known variables.
    if (!v || v < facts->least || !*budget) return lit;
    uint32_t key = (uint32_t)c * 12582917u ^ (uint32_t)v * 4256249u;
    sn_blast2_alias_t* entry = p->aliases ? p->aliases + (key >> (32 - SN_BLAST2_ALIAS_BITS)) : NULL;
    if (entry && entry->condition == c && entry->variable == v)
        return entry->result ^ (lit & 1);
    int r = sn_blast2_under_var(p, facts, v, budget);
    int first = p->first_trial_node;
    if (entry && *budget && (c >> 1) < first && v < first && (r >> 1) < first)
    {
        entry->condition = c;
        entry->variable = v;
        entry->result = r;
    }
    return r ^ (lit & 1);
}

/**Function*************************************************************

  Synopsis    [Tests whether a gating term already exists.]

***********************************************************************/
static inline int sn_blast2_reused(const sn_blast2_t* p, int a, int b)
{
    if ((a >> 1) == (b >> 1)) return 1;
    return (a < b ? sn_blast2_find(p, a, b) : sn_blast2_find(p, b, a)) != 0;
}

/**Function*************************************************************

  Synopsis    [Chooses a mux phase using arrival levels and existing ANDs.]

  Description [A mux and the complement of a mux with both data phases reversed
               have the same truth table. Count the existing gating terms in both
               phases. On a tie put the later data literal in positive phase.]

***********************************************************************/
static inline int sn_blast2_select(sn_blast2_t* p, int c, int a, int b, uint32_t width, bool conditioned)
{
    int left = sn_blast2_level(p, a), right = sn_blast2_level(p, b);
    int data = sn_blast_mul_max(left, right), control = sn_blast2_level(p, c);
    // Try both phases on late data buses. On narrow muxes require
    // a clear timing gap. Also try both on a late control in the
    // unconditioned candidate, leaving the other candidate a fallback.
    bool late_data = data > 8 && (width > 8 || (control && data > control + 6));
    bool late_control = !conditioned && width >= 4 && control >= p->stats.reference_depth / 3;
    int phase = 0;
    if (late_data || late_control)
    {
        if (c < 2 || a < 2 || b < 2 || (a >> 1) == (b >> 1))
            return sn_blast2_mux(p, c, a, b);
        int pos = sn_blast2_reused(p, c, a) + sn_blast2_reused(p, c ^ 1, b);
        int neg = sn_blast2_reused(p, c, a ^ 1) + sn_blast2_reused(p, c ^ 1, b ^ 1);
        phase = pos == neg ? ((left > right ? a : b) & 1) : neg > pos;
    }
    else if (!conditioned && width >= 4 && width <= 32 && a > 1 && b > 1 && !left)
        phase = b & 1;
    return sn_blast2_mux(p, c, a ^ phase, b ^ phase) ^ phase;
}

/**Function*************************************************************

  Synopsis    [Recovers a mux control and data literals from an AIG cone.]

  Description [Recognize a literal equivalent to (s & a) | (~s & b). Both phases
               are allowed. The data phases absorb the polarity of the root.]

***********************************************************************/
static inline int sn_blast2_read_mux(const sn_blast2_t* p, int lit, int* a, int* b)
{
    if (lit < 2 || !sn_blast2_is_and(p, lit >> 1)) return 0;
    int x = sn_blast2_fanin(p, lit >> 1, 0), y = sn_blast2_fanin(p, lit >> 1, 1);
    if (!(x & y & 1) || !sn_blast2_is_and(p, x >> 1) || !sn_blast2_is_and(p, y >> 1))
        return 0;
    int phase = (lit ^ 1) & 1;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
        {
            int s = sn_blast2_fanin(p, x >> 1, i);
            if (s < 2 || (s ^ 1) != sn_blast2_fanin(p, y >> 1, j)) continue;
            *a = sn_blast2_fanin(p, x >> 1, 1 - i) ^ phase;
            *b = sn_blast2_fanin(p, y >> 1, 1 - j) ^ phase;
            return s;
        }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Extracts a shared branch from nested muxes.]

  Description [Pull a repeated data branch outside the select. A missing inner mux
               is equivalent to the corresponding choice of a constant inner select.
               For example, M(c, M(s, x, y), M(t, z, y)) = M(M(c,s,t), M(c,x,z), y).
               This uses only the actual input AIG. The original literals stay intact.]

***********************************************************************/
static inline int sn_blast2_common_branch(sn_blast2_t* p, int c, int a, int b, unsigned depth)
{
    if (!depth || c < 2 || (a >> 1) == (b >> 1)) return sn_blast2_mux(p, c, a, b);
    int x, y, z, w;
    int u = sn_blast2_read_mux(p, a, &x, &y);
    int v = sn_blast2_read_mux(p, b, &z, &w);
    if (u && v && ((x == z && y == w) || (x == w && y == z)))
    {
        p->bypassed += 6;
        return sn_blast2_mux(p, sn_blast2_mux(p, c, u, v ^ (x == w)), x, y);
    }
    if (u && (x == b || y == b))
    {
        p->bypassed += 3;
        int s = sn_blast2_and(p, c, u ^ (x == b));
        return sn_blast2_common_branch(p, s, x == b ? y : x, b, depth - 1);
    }
    if (v && (z == a || w == a))
    {
        p->bypassed += 3;
        int s = sn_blast2_and(p, c ^ 1, v ^ (z == a));
        return sn_blast2_common_branch(p, s, z == a ? w : z, a, depth - 1);
    }
    if (u && v && (x == z || x == w || y == z || y == w))
    {
        if (x == z || x == w) { int tmp = x; x = y; y = tmp; u ^= 1; }
        if (z == y) { int tmp = z; z = w; w = tmp; v ^= 1; }
        assert(y == w);
        if ((x >> 1) == (y >> 1) || (z >> 1) == (w >> 1)) return sn_blast2_mux(p, c, a, b);
        p->bypassed += 6;
        int s = sn_blast2_mux(p, c, u, v);
        int high = sn_blast2_common_branch(p, c, x, z, depth - 1);
        return sn_blast2_mux(p, s, high, y);
    }
    return sn_blast2_factor_mux(p, c, a, b, 4);
}

/**Function*************************************************************

  Synopsis    [Rebalances a small parity cone and cancels repeated inputs.]

  Description [A bitwise XOR may have a late parity input. Read a cut of at most
               four literals, cancelling duplicate variables in the reduction.
               An XOR is a mux with complementary inputs, s ? ~b : b = s ^ b.]

***********************************************************************/
static inline int sn_blast2_parity(sn_blast2_t* p, int a, int b)
{
    int bits[4] = {a, b};
    unsigned n = 2;
    if (sn_blast_mul_max(sn_blast2_level(p, a), sn_blast2_level(p, b)) >= 4)
        while (n < 4)
        {
            int peak = 0, left = 0, right = 0;
            unsigned pos = 0;
            for (unsigned i = 0; i < n; ++i)
            {
                int level = sn_blast2_level(p, bits[i]);
                if (level <= peak) continue;
                int x, y;
                int s = sn_blast2_read_mux(p, bits[i], &x, &y);
                if (!s || x != (y ^ 1)) continue;
                peak = level;
                pos = i;
                left = s;
                right = y;
            }
            if (!peak) break;
            bits[pos] = left;
            bits[n++] = right;
        }
    return n > 2 ? sn_blast2_reduce(p, bits, n, true) : sn_blast2_xor(p, a ^ 1, b) ^ 1;
}

/**Function*************************************************************

  Synopsis    [Combines a guard with an input mux using shared controls.]

  Description [For one branch of a wide mux, guard & (s ? a : b) can use two
               shared controls guard & s and guard & ~s. A single consumer of
               the data bit suggests that the three gates may become unused.]

***********************************************************************/
static inline int sn_blast2_branch(sn_blast2_t* p, int guard, int data, bool single)
{
    if (single && guard > 1)
    {
        int a, b;
        int s = sn_blast2_read_mux(p, data, &a, &b);
        if (s && (s >> 1) != (guard >> 1) && (a >> 1) != (b >> 1))
        {
            int yes = sn_blast2_and(p, guard, s);
            int no = sn_blast2_and(p, guard, s ^ 1);
            int x = sn_blast2_and(p, yes, a);
            int y = sn_blast2_and(p, no, b);
            p->bypassed += 3;
            return sn_blast2_or(p, x, y);
        }
    }
    return sn_blast2_and(p, guard, data);
}

/**Function*************************************************************

  Synopsis    [Builds a wide mux with separate guarded branches.]

***********************************************************************/
static inline void sn_blast2_split_mux(sn_blast2_t* p, int c, const int* a, const int* b,
                                       int* out, uint32_t width, int phase)
{
    for (uint32_t i = 0; i < width; ++i)
        out[i] = sn_blast2_branch(p, c, a[i] ^ phase, p->single_use[i]);
    int* other = sn_blast_alloc_bits(width);
    for (uint32_t i = 0; i < width; ++i)
        other[i] = sn_blast2_branch(p, c ^ 1, b[i] ^ phase, p->single_use[width + i]);
    for (uint32_t i = 0; i < width; ++i)
        out[i] = a[i] == b[i] ? a[i] : sn_blast2_or(p, out[i], other[i]) ^ phase;
    free(other);
}

/**Function*************************************************************

  Synopsis    [Simplifies mux data under the two control polarities.]

***********************************************************************/
static inline void sn_blast2_condition(sn_blast2_t* p, int c, const int* a, const int* b, int* out, uint32_t width)
{
    sn_blast2_facts_t one, zero;
    sn_blast2_facts(p, c, &one);
    sn_blast2_facts(p, c ^ 1, &zero);
    for (uint32_t i = 0; i < width; ++i)
    {
        if (a[i] == b[i] || c < 2)
        {
            out[i] = c ? a[i] : b[i];
            continue;
        }
        unsigned left = SN_BLAST2_VISITS, right = SN_BLAST2_VISITS;
        int x = sn_blast2_under(p, &one, a[i], &left);
        int y = sn_blast2_under(p, &zero, b[i], &right);
        int u = sn_blast2_under(p, &one, b[i], &left);
        int v = sn_blast2_under(p, &zero, a[i], &right);
        // If the branches agree when c is true, b alone implements
        // the mux. The dual rule applies when c is false.
        if (x == b[i] || x == u) out[i] = b[i];
        else if (y == a[i] || y == v) out[i] = a[i];
        else if (x == y) out[i] = x;
        // Wide banks often have data that is already zero or one when
        // unselected. In the zero phase use that input as an ungated
        // OR term. In the one phase use the dual AND. On short buses
        // preserve the original mux shape for subsequent synthesis.
        else if (width > 16 && u < 2 && u == v)
            out[i] = sn_blast2_or(p, a[i] ^ u, b[i] ^ u) ^ u;
        else if (width > 16 && u < 2)
            out[i] = sn_blast2_or(p, sn_blast2_and(p, c, x ^ u), b[i] ^ u) ^ u;
        else if (width > 16 && v < 2)
            out[i] = sn_blast2_or(p, sn_blast2_and(p, c ^ 1, y ^ v), a[i] ^ v) ^ v;
        else out[i] = sn_blast2_select(p, c, x, y, width, true);
    }
}

typedef struct sn_blast2_term_t
{
    int data, select;
} sn_blast2_term_t;

/**Function*************************************************************

  Synopsis    [Orders parallel mux terms by data literal.]

***********************************************************************/
static inline int sn_blast2_compare_term(const void* a, const void* b)
{
    return ((const sn_blast2_term_t*)a)->data - ((const sn_blast2_term_t*)b)->data;
}

/**Function*************************************************************

  Synopsis    [Groups equal data terms or declines the trial if scratch space is unavailable.]

  Description [Group repeated data literals inside a single output bit. Each term is
               data AND (OR of its selects). Include the default under the zero-select
               condition so the equation holds for multi-hot patterns as well.]

***********************************************************************/
static inline bool sn_blast2_pmux(sn_blast2_t* p, const int* select, uint32_t n, const int* data,
                                  const int* fallback, int* out, uint32_t width)
{
    uint64_t count = (uint64_t)n + 1;
    if (count > UINT32_MAX || count > SIZE_MAX / sizeof(sn_blast2_term_t)) return false;
    sn_blast2_term_t* terms = (sn_blast2_term_t*)malloc((size_t)count * sizeof(*terms));
    if (!terms) return false;
    int none = sn_blast2_reduce_word(p, select, n, true, false) ^ 1;
    int* tmp = sn_blast_alloc_bits(n + 1);
    for (uint32_t bit = 0; bit < width; ++bit)
    {
        uint32_t live = 0, groups = 0;
        for (uint32_t i = 0; i <= n; ++i)
        {
            int x = i < n ? data[i * width + bit] : fallback[bit];
            int s = i < n ? select[i] : none;
            if (!x || !s) continue;
            if (x > 1 && s > 1)
            {
                sn_blast2_facts_t facts;
                unsigned budget = SN_BLAST2_VISITS;
                sn_blast2_facts(p, s, &facts);
                x = sn_blast2_under(p, &facts, x, &budget);
                if (!x) continue;
            }
            terms[live].data = x;
            terms[live++].select = s;
        }
        qsort(terms, live, sizeof(*terms), sn_blast2_compare_term);
        for (uint32_t i = 0; i < live;)
        {
            uint32_t begin = i;
            int x = terms[i].data;
            do {
                tmp[groups + i - begin] = terms[i].select ^ 1;
                ++i;
            } while (i < live && terms[i].data == x);
            int s = sn_blast2_reduce(p, tmp + groups, i - begin, false) ^ 1;
            // Apply the dual implication to small muxes. The group's
            // combined select matters only when its data bit is one.
            if (n <= 16 && x > 1 && s > 1)
            {
                sn_blast2_facts_t facts;
                unsigned budget = SN_BLAST2_VISITS;
                sn_blast2_facts(p, x, &facts);
                s = sn_blast2_under(p, &facts, s, &budget);
            }
            tmp[groups++] = sn_blast2_and(p, s, x) ^ 1;
        }
        out[bit] = sn_blast2_reduce(p, tmp, groups, false) ^ 1;
    }
    free(tmp);
    free(terms);
    return true;
}

/**Function*************************************************************

  Synopsis    [Recognizes a two-bit addition that can use a single full adder.]

  Description [A two-bit add can receive {a & b, a ^ b} on one input and {0,c}
               on the other. Verify the exact literals, then put the latest of the
               three input bits on the short path of a single full adder.]

***********************************************************************/
static inline bool sn_blast2_add_pair(sn_blast2_t* p, int* x, const int* y)
{
    if (x[1] && y[1]) return false;
    int lo = y[1] ? y[0] : x[0], hi = y[1] ? y[1] : x[1];
    if (hi < 2 || (hi & 1) || !sn_blast2_is_and(p, hi >> 1)) return false;
    int a = sn_blast2_fanin(p, hi >> 1, 0), b = sn_blast2_fanin(p, hi >> 1, 1);
    if (sn_blast2_xor(p, a, b) != lo) return false;
    sn_blast2_full_adder(p, a, b, y[1] ? x[0] : y[0], &x[1], &x[0]);
    return true;
}

/**Function*************************************************************

  Synopsis    [Shortens the path from a late input through a bounded AND cone.]

  Description [For scalar AND/OR with one late input, take a bounded cut along
               the latest path. Push complemented edges down by De Morgan's law.
               The resulting function of the last leaf t is G | (P & t), where
               G is the result for t = 0 and P contains every side input to an AND.
               This gives the late leaf a path of at most two new gates.]

***********************************************************************/
static inline int sn_blast2_late_and(sn_blast2_t* p, int a, int b)
{
    if (sn_blast2_level(p, a) < sn_blast2_level(p, b)) { int tmp = a; a = b; b = tmp; }
    if (a < 2 || b < 2 || sn_blast2_level(p, a) - sn_blast2_level(p, b) < 8)
        return sn_blast2_and(p, a, b);
    int side[10] = {b}, phase[10] = {0};
    unsigned count = 1;
    while (count < 10 && sn_blast2_is_and(p, a >> 1))
    {
        int x = sn_blast2_fanin(p, a >> 1, 0), y = sn_blast2_fanin(p, a >> 1, 1);
        if (sn_blast2_level(p, x) < sn_blast2_level(p, y)) { int tmp = x; x = y; y = tmp; }
        if (sn_blast2_level(p, x) - sn_blast2_level(p, y) < 8) break;
        phase[count] = phase[count - 1] ^ (a & 1);
        side[count] = y ^ phase[count];
        ++count;
        a = x;
    }
    int gen = 0, prop = 1;
    for (unsigned i = count; i-- > 0;)
        if (phase[i])
            gen = sn_blast2_or(p, side[i], gen);
        else
        {
            gen = sn_blast2_and(p, gen, side[i]);
            prop = sn_blast2_and(p, prop, side[i]);
        }
    return sn_blast2_or(p, gen, sn_blast2_and(p, prop, a ^ phase[count - 1]));
}

/**Function*************************************************************

  Synopsis    [Finds the source bus of a one-bit mux control.]

  Description [A case item can wrap a bit test in two comparisons with a
               constant. The bus is a hint about the shape of the logic.
               No one-hot or exclusivity assumption is made.]

***********************************************************************/
static inline sn_obj_id_t sn_blast2_select_bus(const sn_module_t* m, sn_obj_id_t id)
{
    for (int i = 0; i < 2; ++i)
    {
        sn_obj_type_t type = sn_obj_type(m, id);
        if (type != SN_EQ && type != SN_CASE_EQ) break;
        sn_obj_id_t a = sn_obj_fanin(m, id, 0), b = sn_obj_fanin(m, id, 1);
        if (sn_obj_width(m, a) != 1 || sn_obj_width(m, b) != 1) break;
        if (sn_blast2_const_table(m, a)) id = b;
        else if (sn_blast2_const_table(m, b)) id = a;
        else break;
    }
    return sn_obj_type(m, id) == SN_SLICE ? sn_obj_fanin(m, id, 0) : SN_INVALID_ID;
}

/**Function*************************************************************

  Synopsis    [Recognizes a priority chain controlled by bits of one bus.]

  Description [Preserve the regular mux shape for downstream balancing.
               Inspect a bounded suffix so the two passes agree without
               examining trial nodes or traversing an entire long chain.]

***********************************************************************/
static inline bool sn_blast2_select_chain(const sn_module_t* m, sn_obj_id_t id)
{
    sn_obj_id_t bus = SN_INVALID_ID;
    for (int i = 0; i < 4; ++i)
    {
        if (sn_obj_type(m, id) != SN_MUX) return false;
        sn_obj_id_t next = sn_blast2_select_bus(m, sn_obj_fanin(m, id, SN_MUX_SELECT));
        if (next == SN_INVALID_ID || (i && bus != next)) return false;
        bus = next;
        id = sn_obj_fanin(m, id, SN_MUX_DEFAULT);
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Counts eligible implementations including the reference candidate.]

  Description [The reference implementation always has index zero. Avoid speculative
               copies of large constant ROMs. Other operators use the reference recipe
               with immediate hashing, or pass their existing literals through unchanged.]

***********************************************************************/
static inline unsigned sn_blast2_choices(const sn_module_t* m, sn_obj_id_t object, bool field_rom)
{
    switch (sn_obj_type(m, object))
    {
    case SN_ADD: case SN_SUB: case SN_NEG:
        if (sn_obj_width(m, object) < 5) return 3;
        return sn_obj_width(m, object) <= SN_BLAST2_PLAN_WIDTH ? 5 : 4;
    case SN_LT: case SN_LE: case SN_GT: case SN_GE:
        return sn_obj_width(m, sn_obj_fanin(m, object, 0)) <= SN_BLAST2_PLAN_WIDTH &&
               sn_obj_width(m, sn_obj_fanin(m, object, 1)) <= SN_BLAST2_PLAN_WIDTH ? 4 : 3;
    case SN_MUX:
        if (sn_obj_width(m, object) == 1) return 4;
        if (sn_blast2_select_chain(m, object)) return 1;
        if (sn_obj_width(m, object) >= 4 && sn_obj_width(m, object) <= 16) return 4;
        return sn_obj_width(m, object) > 16 ? 5 : 3;
    case SN_SHL: case SN_SHR: case SN_ASHL: case SN_ASHR:
        return sn_obj_width(m, sn_obj_fanin(m, object, 1)) < 2 ? 3 : 5;
    case SN_MUL:
        if (sn_obj_width(m, object) < 4) return 2;
        return sn_obj_width(m, object) < 8 ? 5 : 7;
    case SN_BMUX:
    {
        uint32_t n = sn_obj_width(m, sn_obj_fanin(m, object, 0));
        bool table = sn_blast2_const_table(m, sn_obj_fanin(m, object, 1));
        if (field_rom && table && n == 8 && sn_obj_width(m, object) == 8) return 5;
        if (table && n == 6 && sn_obj_width(m, object) <= 16) return 3 + 15 * 4;
        if (!table && n >= 2 && n <= 4 && sn_obj_width(m, object) >= 2)
            return n == 2 && sn_obj_width(m, object) > 4 ? 5 : 6;
        if (!table && n == 2 && sn_obj_width(m, object) <= 4) return 4;
        if (n >= (table ? 6u : 3u) && n <= 9) return 4;
        return n > 14 ? 1 : 3;
    }
    case SN_EQ: case SN_NE: case SN_CASE_EQ: case SN_CASE_NE:
    case SN_WILDCARD_EQ: case SN_WILDCARD_NE:
    case SN_LOG_NOT: case SN_LOG_AND: case SN_LOG_OR:
    case SN_REDUCE_AND: case SN_REDUCE_NAND: case SN_REDUCE_OR:
    case SN_REDUCE_NOR: case SN_REDUCE_XOR: case SN_REDUCE_XNOR:
        return 2;
    case SN_DIV: case SN_MOD:
        return sn_obj_width(m, object) >= 8 && sn_obj_width(m, object) <= SN_BLAST2_PLAN_WIDTH ? 3 : 2;
    case SN_FA: case SN_PMUX:
    case SN_BIT_AND: case SN_BIT_OR:
        return 2;
    case SN_BIT_XOR: case SN_BIT_XNOR:
        return sn_obj_width(m, object) <= 8 ? 2 : 1;
    case SN_POW: case SN_LUT:
        return 1;
    default:
        return 0;
    }
}

/**Function*************************************************************

  Synopsis    [Builds one candidate with the current input literals.]

***********************************************************************/
static inline int* sn_blast2_candidate(sn_blast2_t* p, sn_blast_ctx_t* ctx, sn_obj_id_t object,
                                        uint32_t width, unsigned choice)
{
    // Choice zero sets timing budgets. UINT_MAX requests the additional
    // constant implementation without renumbering existing trials.
    if (!choice || choice == UINT_MAX)
    {
        if (p->gia && sn_obj_type(ctx->module, object) == SN_POW)
        {
            p->power_first = (int)p->nodes.size;
            p->map.size = 0;
        }
        int* out = sn_blast_lower_common(ctx, object, choice == UINT_MAX);
        if (p->power_first)
        {
            for (uint32_t i = 0; i < width; ++i)
                out[i] = sn_blast_remap(sn_vec_data(int, &p->map), p->power_first, out[i]);
            p->power_first = 0;
        }
        sn_blast2_import(p, out, width);
        return out;
    }
    const sn_module_t* m = ctx->module;
    sn_obj_type_t type = sn_obj_type(m, object);
    sn_obj_id_t a_id = sn_obj_fanin(m, object, 0);
    uint32_t wa = sn_obj_width(m, a_id);
    const int* a = ctx->bits[a_id];
    if (type == SN_NEG)
    {
        int* x = sn_blast_alloc_bits(width);
        memset(x, 0, width * sizeof(int));
        int* y = sn_blast_extend(ctx, a_id, width, sn_obj_is_signed(m, a_id));
        if (choice == 4) sn_blast2_plan(p, x, y, width, true, true);
        else if (choice == 3) sn_blast2_parallel_add(p, x, y, width, true);
        else sn_blast2_add(p, x, y, width, true, choice == 2);
        free(y);
        return x;
    }
    if (type == SN_LOG_NOT || (type >= SN_REDUCE_AND && type <= SN_REDUCE_XNOR))
    {
        int* out = sn_blast_alloc_bits(width);
        bool invert = type == SN_LOG_NOT || type == SN_REDUCE_OR || type == SN_REDUCE_NOR;
        bool parity = type == SN_REDUCE_XOR || type == SN_REDUCE_XNOR;
        bool negate = type == SN_LOG_NOT || type == SN_REDUCE_NAND || type == SN_REDUCE_NOR || type == SN_REDUCE_XNOR;
        memset(out, 0, width * sizeof(int));
        out[0] = sn_blast2_reduce_word(p, a, wa, invert, parity) ^ (int)negate;
        return out;
    }
    if (type == SN_BMUX)
        return sn_blast2_bmux(p, ctx, object, choice);
    if (type == SN_SHL || type == SN_SHR || type == SN_ASHL || type == SN_ASHR)
        return sn_blast2_shift(p, ctx, object, type == SN_SHL || type == SN_ASHL, type == SN_ASHR, choice);

    sn_obj_id_t b_id = sn_obj_fanin(m, object, 1);
    uint32_t wb = sn_obj_width(m, b_id);
    const int* b = ctx->bits[b_id];
    bool sign = sn_obj_is_signed(m, a_id) && sn_obj_is_signed(m, b_id);
    if (type == SN_DIV || type == SN_MOD)
    {
        uint32_t n = wa > wb ? wa : wb;
        if (width > n) n = width;
        int* x = sn_blast_extend(ctx, a_id, n, sign);
        int* y = sn_blast_extend(ctx, b_id, n, sign);
        sn_blast2_divide(p, x, y, n, sign, type == SN_MOD, choice == 2);
        free(y);
        return x;
    }
    if (type == SN_MUL)
    {
        if (choice == 1) return sn_blast2_mul_baugh_wooley(p, a, sign, wa, b, sign, wb, width, false);
        if (choice == 2) return sn_blast2_mul_booth(p, a, sign, wa, b, sign, wb, width, false);
        if (choice == 3) return sn_blast2_mul_booth(p, b, sign, wb, a, sign, wa, width, false);
        if (choice == 5) return sn_blast2_mul_radix4(p, a, wa, b, wb, width, sign);
        if (choice == 6) return sn_blast2_mul_radix4(p, b, wb, a, wa, width, sign);
        assert(choice == 4);
        int* product = sn_blast_mul_booth(ctx, a, sign, wa, b, sign, wb, width, false);
        sn_blast2_import(p, product, width);
        return product;
    }
    if (type == SN_ADD || type == SN_SUB)
    {
        int* x = sn_blast_extend(ctx, a_id, width, sign);
        int* y = sn_blast_extend(ctx, b_id, width, sign);
        if (choice == 2 && type == SN_ADD && width == 2 && sn_blast2_add_pair(p, x, y))
            p->bypassed = 1;
        else if (choice == 4) sn_blast2_plan(p, x, y, width, type == SN_SUB, true);
        else if (choice == 3) sn_blast2_parallel_add(p, x, y, width, type == SN_SUB);
        else sn_blast2_add(p, x, y, width, type == SN_SUB, choice == 2);
        free(y);
        return x;
    }

    int* out = sn_blast_alloc_bits(width);
    memset(out, 0, width * sizeof(int));
    if (type == SN_BIT_XOR || type == SN_BIT_XNOR)
        for (uint32_t i = 0; i < width; ++i)
            out[i] = sn_blast2_parity(p, sn_blast_fill_bit(ctx, a_id, i, sign), sn_blast_fill_bit(ctx, b_id, i, sign))
                   ^ (int)(type == SN_BIT_XNOR);
    else if (type == SN_BIT_AND || type == SN_BIT_OR)
    {
        int phase = type == SN_BIT_OR;
        if (width == 1)
            out[0] = sn_blast2_late_and(p, a[0] ^ phase, b[0] ^ phase) ^ phase;
        else
            for (uint32_t i = 0; i < width; ++i)
            {
                int x = sn_blast_fill_bit(ctx, a_id, i, sign) ^ phase;
                int y = sn_blast_fill_bit(ctx, b_id, i, sign) ^ phase;
                if (sn_blast2_level(p, x) > sn_blast2_level(p, y)) { int tmp = x; x = y; y = tmp; }
                // x & y only observes y under the assumption x = 1.
                if (x > 1 && y > 1 && (x >> 1) != (y >> 1))
                {
                    sn_blast2_facts_t facts;
                    sn_blast2_facts(p, x, &facts);
                    unsigned budget = SN_BLAST2_VISITS;
                    y = sn_blast2_under(p, &facts, y, &budget);
                }
                out[i] = sn_blast2_and(p, x, y) ^ phase;
            }
    }
    else if (type == SN_LOG_AND || type == SN_LOG_OR)
    {
        int x = sn_blast2_reduce_word(p, a, wa, true, false);
        int y = sn_blast2_reduce_word(p, b, wb, true, false);
        int phase = type == SN_LOG_OR;
        out[0] = sn_blast2_late_and(p, x ^ phase, y ^ phase) ^ phase;
    }
    else if (type >= SN_EQ && type <= SN_GE)
    {
        uint32_t n = wa > wb ? wa : wb;
        int* x = sn_blast_extend(ctx, a_id, n, sign);
        int* y = sn_blast_extend(ctx, b_id, n, sign);
        if (type >= SN_LT)
        {
            bool swap = type == SN_LT || type == SN_GE;
            if (choice == 3)
            {
                // a > b iff b - a borrows. Invert both sign bits to
                // convert a signed comparison to unsigned ordering.
                x[n - 1] ^= (int)sign;
                y[n - 1] ^= (int)sign;
                out[0] = sn_blast2_plan(p, swap ? x : y, swap ? y : x, n, true, false);
            }
            else out[0] = sn_blast2_gt(p, swap ? y : x, swap ? x : y, n, sign, choice == 2);
            out[0] ^= (int)(type == SN_LE || type == SN_GE);
        }
        else
        {
            for (uint32_t i = 0; i < n; ++i) x[i] = sn_blast2_xor(p, x[i], y[i]) ^ 1;
            out[0] = sn_blast2_reduce(p, x, n, false)
                   ^ (int)(type == SN_NE || type == SN_CASE_NE || type == SN_WILDCARD_NE);
        }
        free(x);
        free(y);
    }
    else
    {
        const int* c = ctx->bits[sn_obj_fanin(m, object, 2)];
        if (type == SN_FA)
            for (uint32_t i = 0; i < wa; ++i)
                sn_blast2_full_adder(p, a[i], b[i], c[i], &out[wa + i], &out[i]);
        else if (type == SN_MUX && choice == 3 && width == 1)
        {
            // A constant branch turns a scalar mux into a single gating term.
            if (b[0] < 2) out[0] = sn_blast2_late_and(p, a[0] ^ 1, c[0] ^ b[0]) ^ b[0];
            else if (c[0] < 2) out[0] = sn_blast2_late_and(p, a[0], b[0] ^ c[0]) ^ c[0];
            else out[0] = sn_blast2_mux(p, a[0], b[0], c[0]);
        }
        else if (type == SN_MUX && choice == 3 && width <= 16)
            for (uint32_t i = 0; i < width; ++i)
                out[i] = sn_blast2_common_branch(p, a[0], b[i], c[i], 4);
        else if (type == SN_MUX && choice >= 3)
            sn_blast2_split_mux(p, a[0], b, c, out, width, choice == 4);
        else if (type == SN_MUX && choice == 2)
            sn_blast2_condition(p, a[0], b, c, out, width);
        else if (type == SN_MUX)
            for (uint32_t i = 0; i < width; ++i)
                out[i] = sn_blast2_select(p, a[0], b[i], c[i], width, false);
        else
        {
            assert(type == SN_PMUX);
            if (!sn_blast2_pmux(p, a, wa, b, c, out, width))
            {
                free(out);
                return sn_blast2_candidate(p, ctx, object, width, 0);
            }
        }
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Measures an operator or selects and commits its best implementation.]

***********************************************************************/
// Keep the trial scorer's local arrays off the recursive fanin walk.
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#elif defined(_MSC_VER)
__declspec(noinline)
#endif
static int* sn_blast2_choose(sn_blast_ctx_t* ctx, sn_obj_id_t object, unsigned count, uint32_t width)
{
    sn_blast2_t* p = (sn_blast2_t*)ctx->options.lower_context;
    const sn_module_t* m = ctx->module;
    sn_obj_type_t type = sn_obj_type(m, object);
    p->failed = ctx->failed;
    sn_blast2_sync(p, ctx->aig, ctx->hash ? ctx->hash->target : NULL);
    if (count == 1) return sn_blast2_candidate(p, ctx, object, width, 0);
    if (p->measure)
    {
        int begin = (int)p->nodes.size;
        int* out = sn_blast2_candidate(p, ctx, object, width, 0);
        // Muxes reading a[i], a[i+1], ... share most subtrees as long as
        // all of them keep the reference shape. Record the marginal area.
        if (type == SN_BMUX)
            *sn_vec_push(int, &p->mux_areas) = sn_blast2_live(p, begin, out, width, false);
        if (type == SN_MUL && width >= 8)
            for (uint32_t i = 0; i < 2; ++i)
            {
                sn_obj_id_t id = sn_obj_fanin(m, object, i);
                const int* x = ctx->bits[id];
                for (uint32_t j = 0; j < sn_obj_width(m, id); ++j)
                    if (x[j] > 1) *sn_vec_push(int, &p->factors) = x[j] >> 1;
                *sn_vec_push(int, &p->factors) = 0;
            }
        size_t pos = p->targets.size;
        sn_vec_resize(int, &p->targets, pos + width);
        int* targets = sn_vec_data(int, &p->targets) + pos;
        sn_blast_copy(targets, out, width);
        // An identical-branch mux forwards its data. Do not charge
        // levels through its select or borrow the data's deadline
        // from another use. Its driver is still timed through out[i].
        if (type == SN_MUX)
        {
            const int* one = ctx->bits[sn_obj_fanin(m, object, SN_MUX_SELECTED)];
            const int* zero = ctx->bits[sn_obj_fanin(m, object, SN_MUX_DEFAULT)];
            if (width > 16)
            {
                size_t offset = p->mux_inputs.size;
                sn_vec_resize(int, &p->mux_inputs, offset + 2 * (size_t)width);
                int* data = sn_vec_data(int, &p->mux_inputs) + offset;
                sn_blast_copy(data, one, width);
                sn_blast_copy(data + width, zero, width);
            }
            for (uint32_t i = 0; i < width; ++i)
                if (one[i] == zero[i])
                {
                    out[i] = one[i];
                    targets[i] = -1;
                }
        }
        // A constant or CI already available at level zero cannot
        // benefit from a faster carry. Score the remaining sum bits.
        if (type == SN_ADD || type == SN_SUB)
            for (uint32_t i = 0; i < width; ++i)
                if (!sn_blast2_level(p, out[i])) targets[i] = -1;
        return out;
    }

    assert(p->cursor + width <= p->targets.size);
    const int* required = sn_vec_data(int, &p->targets) + p->cursor;
    p->cursor += width;
    // A shift with optional signed rounding needs no general divider trials.
    // Check after consuming the timing record as constants may differ by pass.
    if ((type == SN_DIV || type == SN_MOD) && !ctx->options.simple_aig)
    {
        sn_obj_id_t a = sn_obj_fanin(m, object, 0), b = sn_obj_fanin(m, object, 1);
        uint32_t wb = sn_obj_width(m, b);
        bool sign = sn_obj_is_signed(m, a) && sn_obj_is_signed(m, b);
        if (sn_blast_div_shift(ctx->bits[b], wb, sign) < wb)
            count = 1;
    }
    if (type == SN_MUX && width > 16)
    {
        assert(p->mux_cursor + 2 * (size_t)width <= p->mux_inputs.size);
        p->single_use = sn_vec_data(int, &p->mux_inputs) + p->mux_cursor;
        p->mux_cursor += 2 * (size_t)width;
        // With an early control require a wider bus to pay for decoding.
        int guard = ctx->bits[sn_obj_fanin(m, object, SN_MUX_SELECT)][0];
        if (!sn_blast2_level(p, guard) && width <= 32) count = 3;
        // Each single-use input can bypass at most three ANDs. Skip both
        // split phases if even the upper bound misses the eligibility test.
        if (count > 3)
        {
            uint32_t need = width / 3 + (width % 3 != 0);
            for (size_t i = 0; i < 2 * (size_t)width && need; ++i)
                if (p->single_use[i]) --need;
            if (need) count = 3;
        }
    }
    // Preserve the original reference area and deadlines of unrelated
    // operators. Only add a trial when an actual operand is constant.
    unsigned extra = count;
    if (sn_is_shift(type))
    {
        sn_obj_id_t a = sn_obj_fanin(m, object, 0), b = sn_obj_fanin(m, object, 1);
        uint32_t wa = sn_obj_width(m, a), work = width > wa ? width : wa;
        // Consume the timing record before checking evaluated literals.
        if (sn_blast_shift_distance(ctx->bits[b], sn_obj_width(m, b), work) != UINT32_MAX)
            count = 1;
        else if (width == work && sn_blast_known(ctx->bits[a], wa))
            ++count;
    }
    if (type == SN_ADD || type == SN_SUB || type == SN_MUL || (type >= SN_LT && type <= SN_GE))
        for (uint32_t i = 0; i < 2; ++i)
        {
            sn_obj_id_t id = sn_obj_fanin(m, object, i);
            uint32_t n = sn_obj_width(m, id);
            if ((type == SN_ADD || type == SN_SUB || type == SN_MUL) && width < n) n = width;
            if (sn_blast_known(ctx->bits[id], n)) { ++count; break; }
        }
    int first = (int)p->nodes.size;
    p->first_trial_node = first;
    unsigned best = 0;
    sn_blast2_cost_t best_cost = {0, 0, 0, 0};
    bool critical_product = false;
    int local_limit = 0, reference_area = 0;
    // Only the optional field trial gives a constant ROM five choices.
    bool field_trial = type == SN_BMUX && count == 5 &&
                       sn_blast2_const_table(m, sn_obj_fanin(m, object, 1));
    // Synthesis also shortens the reference AIG. Usually reserve a
    // third of its depth for the 20% post-synthesis goal. Products
    // can trade several levels for a much smaller matrix.
    int reserve = type == SN_MUL ? p->stats.reference_depth / 5 : (p->stats.reference_depth + 2) / 3;
    if (type == SN_MUL && width >= 8)
    {
        assert(p->product < p->factors.size);
        bool shared = sn_vec_at(int, &p->factors, p->product++) != 0;
        if (!shared) reserve = p->stats.reference_depth / 10;
        // A wide truncated product omits the upper triangle of the
        // partial products. Allow one level of slack on the global
        // deadline, still subject to the local limit.
        if (width >= 16 && sn_obj_width(m, sn_obj_fanin(m, object, 0)) >= width &&
            sn_obj_width(m, sn_obj_fanin(m, object, 1)) >= width)
            reserve = -1;
    }
    int* out = NULL;
    for (unsigned k = 0; k < count; ++k)
    {
        p->bypassed = 0;
        out = sn_blast2_candidate(p, ctx, object, width, k == extra ? UINT_MAX : k);
        if (ctx->failed && *ctx->failed) return out;
        if (!k)
        {
            for (uint32_t i = 0; i < width; ++i)
                if (required[i] >= 0)
                {
                    int level = sn_blast2_level(p, out[i]);
                    local_limit = sn_blast_mul_max(local_limit, level);
                    if (type == SN_MUL && level >= required[i]) critical_product = true;
                }
            ++local_limit;
            if (type == SN_MUL)
                local_limit = sn_blast_mul_max(local_limit, p->stats.reference_depth / 2);
        }
        sn_blast2_cost_t cost = sn_blast2_cost(p, first, out, required, width, local_limit, reserve);
        // An earlier mux may have switched shape and lost this sharing.
        // Use the marginal reference area for both the area comparison
        // and the price of a saved level. Otherwise a fast decoder can
        // still spend the cost of an entire tree at every read port.
        if (!k && type == SN_BMUX)
        {
            assert(p->mux_area_cursor < p->mux_areas.size);
            int area = sn_vec_at(int, &p->mux_areas, p->mux_area_cursor++);
            if (cost.area > area) cost.area = area;
        }
        if (!k) reference_area = cost.area;
        // A half-adder input may lose its generate term. Allow one
        // extra AND to break a tie in favor of the faster full adder.
        if (type == SN_ADD && p->bypassed && cost.area > reference_area) --cost.area;
        // Long single-bit paths can outlive the path that set the
        // global deadline. Favor early arrival on those paths.
        if ((type == SN_BIT_AND || type == SN_BIT_OR || type == SN_LOG_AND || type == SN_LOG_OR) &&
            width == 1 && local_limit >= p->stats.reference_depth / 4)
            cost.late = (int)cost.total;
        // A critical product may already have been shortened by a matrix
        // trial. Preserve that gain even if both products beat the deadline.
        bool eligible = !(critical_product && k == extra && cost.depth > best_cost.depth);
        // Splitting pays when the controls can be amortized across
        // many data bits. Keep the original shapes for sparse matches.
        if ((type == SN_MUX && width > 1 && k >= 3) ||
            (type == SN_BMUX && !field_trial && (count == 5 || count == 6) && k >= count - 2))
        {
            int64_t credit = p->bypassed;
            eligible = credit >= width;
            cost.area -= (int)(credit > INT_MAX ? INT_MAX : credit);
        }
        // Pricing each level as a fraction of a large ROM tree would
        // exclude a much smaller arithmetic implementation. Cap this
        // penalty at 15 ANDs per level for byte permutations.
        int scale = field_trial && reference_area > 25 ? 25 : reference_area;
        if (!k || (eligible && sn_blast2_better(cost, best_cost, scale, type == SN_MUX && k == 1)))
        {
            best = k;
            best_cost = cost;
        }
        if (!k && !cost.area && !cost.total) count = 1;
        if (k + 1 == count && best == k) break;
        free(out);
        out = NULL;
        sn_blast2_rewind(p, first);
    }
    if (!out) out = sn_blast2_candidate(p, ctx, object, width, best == extra ? UINT_MAX : best);
    sn_blast2_live(p, first, out, width, true);
    ++p->stats.operators;
    p->stats.trials += count;
    p->stats.changes += best != 0;
    return out;
}

static inline int* sn_blast2_lower(sn_blast_ctx_t* ctx, sn_obj_id_t object)
{
    const sn_module_t* m = ctx->module;
    unsigned count = sn_blast2_choices(m, object, ctx->options.field_rom);
    if (!count) return NULL;
    sn_obj_type_t type = sn_obj_type(m, object);
    uint32_t width = type == SN_FA ? 2 * sn_obj_width(m, object + 1) : sn_obj_width(m, object);
    // Finish all recursion before taking the checkpoint. Neither a trial
    // nor its rollback can reach into a different occurrence's cache.
    for (uint32_t i = 0; i < sn_obj_fanin_count(m, object); ++i)
    {
        sn_obj_id_t id = sn_obj_fanin(m, object, i);
        if (type == SN_BMUX && i == 1 && sn_blast2_const_table(m, id)) continue;
        sn_blast_eval(ctx, id);
    }
    // The reference candidate already builds the demanded mux cones. A
    // full-word trial would reconstruct discarded bits on both passes.
    if (!(ctx->failed && *ctx->failed) && (sn_is_shift(type) || type == SN_MUX))
    {
        const sn_shift_use_t* use = sn_blast_shift_use(ctx,object);
        uint32_t work = sn_is_shift(type) ? sn_obj_width(m,sn_obj_fanin(m,object,0)) : width;
        if (use && (use->count < width || use->count < work)) count = 1;
    }
    if (ctx->failed && *ctx->failed)
    {
        int* out = sn_blast_alloc_bits(width);
        memset(out, 0, width * sizeof(int));
        return out;
    }
    return sn_blast2_choose(ctx, object, count, width);
}

/**Function*************************************************************

  Synopsis    [Measures required levels and then blasts the hierarchy in the same order.]

***********************************************************************/
static inline bool sn_design_blast2_hier_into(const sn_design_t* design, sn_module_id_t top,
                                             sn_blast_options_t options, sn_blast_hier_stats_t* stats,
                                             sn_blast_boundary_t* boundary, sn_blast2_stats_t* report,
                                             Mini_Aig_t* aig, sn_blast_target_t* target)
{
    sn_blast2_t state;
    memset(&state, 0, sizeof(state));
    options.lower_operator = sn_blast2_lower;
    options.lower_context = &state;
    if (options.observe_object) options.narrow_shifts = false;
    sn_blast_options_t probe = options;
    probe.observe_object = NULL;
    probe.observe_context = NULL;
    // Only the selection pass contributes operators and nodes to the result.
    probe.profile = NULL;
#ifdef SN_BLAST2_USE_GIA
    abctime start = options.profile ? Abc_ClockHr() : 0;
#endif
    sn_blast_boundary_t scratch;
    sn_blast_boundary_init(&scratch);
    state.measure = true;
    sn_vec_resize(int, &state.buckets, 256);
    Mini_Aig_t* reference = target ? NULL : Mini_AigStart();
    bool ok = sn_design_blast_hier_into(design, top, probe, NULL, &scratch, reference, target);
    if (ok)
    {
        sn_blast2_sync(&state, reference, target);
        sn_blast2_required(&state, (int)scratch.cos.size);
    }
    sn_blast_boundary_destroy(&scratch);
    if (reference) Mini_AigStop(reference);
    if (ok)
    {
#ifdef SN_BLAST2_USE_GIA
        if (target)
        {
            Gia_ManStop(state.gia);
            state.gia = NULL;
            target->data = NULL;
            if (options.profile) state.stats.reference_ns = Abc_ClockHr() - start;
        }
#endif
        state.aliases = (sn_blast2_alias_t*)calloc(1u << SN_BLAST2_ALIAS_BITS, sizeof(*state.aliases));
        state.measure = false;
        state.nodes.size = state.buckets.size = 0;
        sn_vec_resize(int, &state.buckets, 256);
        ok = sn_design_blast_hier_into(design, top, options, stats, boundary, aig, target);
        if (ok)
        {
            assert(state.cursor == state.targets.size);
            assert(state.mux_area_cursor == state.mux_areas.size);
            assert(state.product == state.factors.size);
            assert(state.mux_cursor == state.mux_inputs.size);
            sn_blast2_sync(&state, aig, target);
            state.stats.final_depth = sn_blast2_depth(&state, boundary ? (int)boundary->cos.size : Mini_AigPoNum(aig));
        }
    }
    free(state.aliases);
    if (report) *report = state.stats;
    sn_vec_destroy(&state.nodes);
    sn_vec_destroy(&state.buckets);
    sn_vec_destroy(&state.map);
    sn_vec_destroy(&state.targets);
    sn_vec_destroy(&state.mux_areas);
    sn_vec_destroy(&state.factors);
    sn_vec_destroy(&state.mux_inputs);
    return ok;
}

static inline Mini_Aig_t* sn_design_blast2_hier_boundary_options(const sn_design_t* design, sn_module_id_t top,
                                                                 sn_blast_options_t options,
                                                                 sn_blast_hier_stats_t* stats,
                                                                 sn_blast_boundary_t* boundary,
                                                                 sn_blast2_stats_t* report)
{
    Mini_Aig_t* aig = Mini_AigStart();
    if (sn_design_blast2_hier_into(design, top, options, stats, boundary, report, aig, NULL))
        return aig;
    Mini_AigStop(aig);
    return NULL;
}

ABC_NAMESPACE_HEADER_END

#endif
