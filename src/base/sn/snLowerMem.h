/**CFile****************************************************************

  FileName    [snLowerMem.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Selected native memory lowering to registers and read muxes.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snLowerMem.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/
#ifndef ABC__base__sn__snLowerMem_h
#define ABC__base__sn__snLowerMem_h
#include "sn.h"
#include "snProfile.h"

ABC_NAMESPACE_HEADER_START

// Selection paths are relative to the chosen root (or prefixed by its module
// name). A path names a memory or an instance subtree, never a glob. Size is
// width * declared depth in bits. Only expansion and its preview trim the tail.
typedef struct sn_lower_mem_t
{
    sn_design_t* design;
    const char* root_name;
    const char** paths;
    size_t path_count;
    unsigned char* matched;
    uint64_t max_bits, memories, storage_bits, read_reg_bits, mux_bits, excluded;
    bool all, preview, valid, multi_writers;
    FILE* out;
    sn_module_id_t* cache;
    sn_profile_t* profile;
    uint64_t visits, rebuilt, expanded, skipped, multi;
} sn_lower_mem_t;

static inline char* sn_lower_mem_path(const char* prefix, const sn_module_t* module, sn_obj_id_t obj)
{
    char fallback[32];
    snprintf(fallback, sizeof(fallback), "@%u", obj);
    const char* name = sn_obj_name_id(module, obj) == SN_INVALID_ID ? fallback : sn_obj_name(module, obj);
    size_t size = strlen(prefix) + strlen(name) + 2;
    char* path = (char*)malloc(size);
    assert(path);
    snprintf(path, size, "%s%s%s", prefix, *prefix ? "/" : "", name);
    return path;
}

static inline bool sn_lower_mem_selected(sn_lower_mem_t* ctx, const char* path, uint64_t bits)
{
    bool select = ctx->all || ctx->path_count == 0;
    for (size_t i = 0; i < ctx->path_count; i++)
    {
        const char* p = ctx->paths[i];
        size_t root_length = strlen(ctx->root_name);
        if (!strncmp(p, ctx->root_name, root_length) && (p[root_length] == '/' || !p[root_length]))
            p += root_length + (p[root_length] == '/');
        size_t length = strlen(p);
        if (!length || (!strncmp(path, p, length) && (!path[length] || path[length] == '/')))
        {
            ctx->matched[i] = 1;
            select = true;
        }
    }
    if (select && ctx->max_bits && bits > ctx->max_bits)
    {
        if (ctx->preview && ++ctx->excluded <= 10 && !(ctx->profile && ctx->profile->compact))
            fprintf(ctx->out, "  %s: excluded by -S (%llu bits > %llu).\n", path,
                    (unsigned long long)bits, (unsigned long long)ctx->max_bits);
        return false;
    }
    return select;
}

// Without writes a fully initialized array is a constant table, not state.
static inline bool sn_lower_mem_constant_rom(const sn_module_t* m, sn_obj_id_t mem)
{
    if (sn_obj_mem_write_count(m, mem) || sn_obj_mem_init_data(m, mem) == SN_INVALID_ID) return false;
    sn_obj_id_t mask = sn_obj_mem_init_mask(m, mem);
    if (mask == SN_INVALID_ID) return true;
    uint64_t bits = (uint64_t)sn_obj_width(m, mem) * sn_obj_mem_depth(m, mem);
    if (bits > UINT32_MAX) return false;
    for (uint32_t b = 0; b < bits; b++)
        if (!sn_const_bit(m, mask, b)) return false;
    return true;
}

typedef struct sn_lower_mem_index_t
{
    size_t count;
    size_t* reads;
    size_t* attributes;
} sn_lower_mem_index_t;

/**Function*************************************************************

  Synopsis    [Groups read ports and original attributes by memory.]

  Description [Store one head per original object and one link per entry.
  Links are one-based. Reverse insertion preserves port and record order,
  even as expansion appends registers and their annotations.]

***********************************************************************/
static inline bool sn_lower_mem_index(sn_lower_mem_index_t* index, const sn_module_t* m, bool attributes)
{
    size_t count = index->count = m->obj_types.size;
    size_t reads = m->type_objects[SN_MEM_READ].size;
    size_t attrs = attributes ? m->attribute_records.size : 0;
    if (!m->type_objects[SN_MEM_OUT].size) return true;
    if (reads > SIZE_MAX - count || attrs > SIZE_MAX - count) return false;
    if (reads)
    {
        index->reads = (size_t*)calloc(count + reads, sizeof(size_t));
        if (!index->reads) return false;
        for (size_t i = reads; i-- > 0;)
        {
            sn_obj_id_t read = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_READ], i);
            sn_obj_id_t mem = sn_obj_fanin(m, read, SN_MEM_READ_MEMORY);
            if (mem >= count) continue;
            index->reads[count + i] = index->reads[mem];
            index->reads[mem] = i + 1;
        }
    }
    if (attrs)
    {
        index->attributes = (size_t*)calloc(count + attrs, sizeof(size_t));
        if (!index->attributes) return false;
        for (size_t i = attrs; i-- > 0;)
        {
            sn_obj_id_t mem = sn_vec_at(sn_attribute_record_t, &m->attribute_records, i).object;
            if (mem >= count || sn_obj_type(m, mem) != SN_MEM_OUT) continue;
            index->attributes[count + i] = index->attributes[mem];
            index->attributes[mem] = i + 1;
        }
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Removes retyped objects from their old lists in one stable pass.]

***********************************************************************/
static inline void sn_lower_mem_compact(sn_module_t* m)
{
    const sn_obj_type_t types[] = {SN_MEM_OUT, SN_MEM_IN, SN_MEM_READ, SN_MEM_WRITE};
    for (size_t t = 0; t < sizeof(types) / sizeof(types[0]); t++)
    {
        sn_vec_t* list = &m->type_objects[types[t]];
        size_t kept = 0;
        for (size_t i = 0; i < list->size; i++)
        {
            sn_obj_id_t obj = sn_vec_at(sn_obj_id_t, list, i);
            if (sn_obj_type(m, obj) != types[t]) continue;
            if (sn_obj_type_has_dense_index(types[t]))
                sn_vec_at(uint32_t, &m->obj_data, obj) = (uint32_t)kept;
            sn_vec_at(sn_obj_id_t, list, kept++) = obj;
        }
        list->size = kept;
    }
}

// Preserve all existing object IDs until the final topo rebuild. Ports and
// untouched states retain their type ordering; removed memory boundaries are
// harmless unused constants, and memory reads become buffers of the new logic.
static inline void sn_lower_mem_retype(sn_module_t* m, sn_obj_id_t obj, sn_obj_type_t type,
                                        sn_obj_id_t fanin)
{
    // Defer removal until all reads have used their original list indices.
    sn_vec_at(sn_obj_type_t, &m->obj_types, obj) = type;
    sn_vec_at(uint32_t, &m->obj_data, obj) = (uint32_t)m->type_objects[type].size;
    if (type == SN_CONST0)
    {
        uint32_t zero = 0;
        sn_vec_at(uint32_t, &m->obj_data, obj) = sn_design_intern_const(m->design, 1, &zero);
    }
    *sn_vec_push(sn_obj_id_t, &m->type_objects[type]) = obj;
    sn_vec_at(uint16_t, &m->fanin_counts, obj) = fanin == SN_INVALID_ID ? 0 : 1;
    if (fanin != SN_INVALID_ID) sn_obj_connect(m, obj, 0, fanin);
}

static inline sn_obj_id_t sn_lower_mem_const_slice(sn_module_t* m, sn_obj_id_t constant,
                                                   uint32_t start, uint32_t width)
{
    if (constant == SN_INVALID_ID) return SN_INVALID_ID;
    uint32_t* words = (uint32_t*)calloc(((size_t)width + 31) / 32, sizeof(uint32_t));
    assert(words);
    for (uint32_t b = 0; b < width; b++)
        if (sn_const_bit(m, constant, start + b)) words[b / 32] |= UINT32_C(1) << (b % 32);
    sn_obj_id_t result = sn_module_add_const(m, width, false, words, NULL);
    free(words);
    return result;
}

static inline sn_obj_id_t sn_lower_mem_op2(sn_module_t* m, sn_obj_type_t type, uint32_t width,
                                           sn_obj_id_t a, sn_obj_id_t b)
{
    sn_obj_id_t inputs[2] = {a, b};
    return sn_module_add_operator(m, type, width, false, 2, inputs, NULL);
}

static inline bool sn_lower_mem_const_addr(const sn_module_t* m, sn_obj_id_t addr)
{
    sn_obj_type_t type = sn_obj_type(m, addr);
    return type == SN_CONST || type == SN_CONST0 || type == SN_CONST1;
}

static inline sn_obj_id_t sn_lower_mem_decode(sn_module_t* m, sn_obj_id_t addr, uint32_t word)
{
    uint32_t width = sn_obj_width(m, addr);
    if (width < 32 && word >= (UINT32_C(1) << width))
        return sn_module_add_named_obj(m, SN_CONST0, 1, false, 0, NULL);
    if (sn_obj_is_signed(m, addr) && width <= 32 && word >= (UINT32_C(1) << (width - 1)))
        return sn_module_add_named_obj(m, SN_CONST0, 1, false, 0, NULL);
    uint32_t* bits = (uint32_t*)calloc(((size_t)width + 31) / 32, sizeof(uint32_t));
    assert(bits);
    bits[0] = word;
    sn_obj_id_t index = sn_module_add_const(m, width, false, bits, NULL);
    free(bits);
    return sn_lower_mem_op2(m, SN_EQ, 1, addr, index);
}

/**Function*************************************************************

  Synopsis    [Checks that all write ports share one clock before decoding.]

***********************************************************************/
static inline bool sn_lower_mem_same_clock(const sn_module_t* m, sn_obj_id_t mem)
{
    sn_obj_id_t clock = sn_obj_fanin(m, sn_obj_mem_write(m, mem, 0), SN_MEM_WRITE_CLOCK);
    for (uint32_t i = 1; i < sn_obj_mem_write_count(m, mem); i++)
        if (sn_obj_fanin(m, sn_obj_mem_write(m, mem, i), SN_MEM_WRITE_CLOCK) != clock)
            return false;
    return true;
}

/**Function*************************************************************

  Synopsis    [Returns one past the last word this address can select, or zero.]

  Description [An address of w unsigned bits reaches words 0..2^w-1, a signed
               one only the non-negative half, and a constant one only its
               value. Words at or above the largest reach over all read and
               write ports are never written or read, so they need no storage.]

***********************************************************************/
static inline uint32_t sn_lower_mem_reach_of(const sn_module_t* m, sn_obj_id_t addr, uint32_t depth)
{
    uint32_t width = sn_obj_width(m, addr);
    bool is_signed = sn_obj_is_signed(m, addr);
    if (sn_lower_mem_const_addr(m, addr))
    {
        if (is_signed && sn_const_bit(m, addr, width - 1)) return 0;
        for (uint32_t j = 1; j < sn_const_word_count(width); j++)
            if (sn_const_word(m, addr, j)) return 0;
        uint32_t index = sn_const_word(m, addr, 0);
        return index >= depth ? 0 : index + 1;
    }
    uint32_t bits = width - (is_signed ? 1 : 0);
    if (bits >= 32) return depth;
    uint32_t limit = UINT32_C(1) << bits;
    return limit < depth ? limit : depth;
}

/**Function*************************************************************

  Synopsis    [Finds the shortest prefix containing every addressable word.]

***********************************************************************/
static inline uint32_t sn_lower_mem_reachable_depth(const sn_module_t* m, sn_obj_id_t mem,
                                                     const sn_lower_mem_index_t* index)
{
    uint32_t depth = sn_obj_mem_depth(m, mem), reach = 0, writes = sn_obj_mem_write_count(m, mem);
    bool has_port = writes != 0;
    for (uint32_t i = 0; i < writes && reach < depth; i++)
    {
        sn_obj_id_t write = sn_obj_mem_write(m, mem, i);
        uint32_t r = sn_lower_mem_reach_of(m, sn_obj_fanin(m, write, SN_MEM_WRITE_ADDRESS), depth);
        if (r > reach) reach = r;
    }
    for (size_t k = index->reads ? index->reads[mem] : 0; k && reach < depth; k = index->reads[index->count + k - 1])
    {
        sn_obj_id_t read = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_READ], k - 1);
        has_port = true;
        uint32_t r = sn_lower_mem_reach_of(m, sn_obj_fanin(m, read, SN_MEM_READ_ADDRESS), depth);
        if (r > reach) reach = r;
    }
    // Without any port the array is unobservable; keep it untouched in shape.
    return has_port ? reach : depth;
}

/**Function*************************************************************

  Synopsis    [Indexes disjoint writers by word when possible.]

  Description [The direct map takes time linear in depth plus port count.
               NULL without an error selects per-word priority decoding
               for dynamic or overlapping ports.]

***********************************************************************/
static inline sn_obj_id_t* sn_lower_mem_writer_map_depth(const sn_module_t* m, sn_obj_id_t mem, uint32_t depth,
                                                        const char** error)
{
    uint32_t count = sn_obj_mem_write_count(m, mem);
    size_t bytes = (size_t)depth * sizeof(sn_obj_id_t);
    sn_obj_id_t* writers;
    assert(count > 1 && depth <= sn_obj_mem_depth(m, mem));
    *error = "different write clocks";
    if (!sn_lower_mem_same_clock(m, mem)) return NULL;
    *error = NULL;
    if (!depth) return NULL;
    *error = "writer-map allocation failed";
    if (bytes / sizeof(sn_obj_id_t) != depth) return NULL;
    writers = (sn_obj_id_t*)malloc(bytes);
    if (!writers) return NULL;
    for (uint32_t i = 0; i < depth; i++) writers[i] = SN_INVALID_ID;
    *error = NULL;
    for (uint32_t i = 0; i < count; i++)
    {
        sn_obj_id_t write = sn_obj_mem_write(m, mem, i);
        sn_obj_id_t address = sn_obj_fanin(m, write, SN_MEM_WRITE_ADDRESS);
        if (!sn_lower_mem_const_addr(m, address)) goto priority;
        uint32_t end = sn_lower_mem_reach_of(m, address, depth);
        if (!end) continue;
        if (writers[end - 1] != SN_INVALID_ID) goto priority;
        writers[end - 1] = write;
    }
    return writers;
priority:
    free(writers);
    return NULL;
}

// Direct callers index the map over the full declared array.
static inline sn_obj_id_t* sn_lower_mem_writer_map(const sn_module_t* m, sn_obj_id_t mem, const char** error)
{
    return sn_lower_mem_writer_map_depth(m, mem, sn_obj_mem_depth(m, mem), error);
}

/**Function*************************************************************

  Synopsis    [Lowers one memory to word registers or constants.]

  Description [The highest-numbered enabled SN port writing a word wins. This
               policy assigns no source-level ordering to independent processes.
               Clocked reads use a separate enabled register and see pre-write
               data. Out-of-range writes do nothing and out-of-range reads return
               zero. X addresses are outside this two-state model. A fully
               known read-only array becomes constants. A read-only array
               with unknown bits uses disabled registers on a constant clock.]

***********************************************************************/
static inline bool sn_lower_mem_expand(sn_module_t* m, sn_obj_id_t mem,
                                       const sn_lower_mem_index_t* index, const char** error)
{
    uint32_t width = sn_obj_width(m, mem), depth = sn_obj_mem_depth(m, mem);
    uint32_t reach = sn_lower_mem_reachable_depth(m, mem, index);
    uint32_t write_count = sn_obj_mem_write_count(m, mem);
    sn_obj_id_t* writers = NULL;
    *error = NULL;
    if (write_count > 1)
    {
        writers = sn_lower_mem_writer_map_depth(m, mem, reach, error);
        if (*error) return false;
    }
    // Reuse the read-mux scratch array. All-invalid addresses still need one zero term.
    size_t count_words = reach ? reach : 1;
    size_t bytes = count_words * sizeof(sn_obj_id_t);
    sn_obj_id_t* words = bytes / sizeof(sn_obj_id_t) == count_words ? (sn_obj_id_t*)malloc(bytes) : NULL;
    sn_obj_id_t* terms = words ? (sn_obj_id_t*)malloc(bytes) : NULL;
    if (!terms)
    {
        free(writers);
        free(words);
        *error = "word-array allocation failed";
        return false;
    }
    sn_obj_id_t in = sn_mem_in(m, mem), data = sn_obj_mem_init_data(m, mem);
    sn_obj_id_t mask = sn_obj_mem_init_mask(m, mem);
    sn_obj_id_t write = sn_obj_mem_write_count(m, mem) ? sn_obj_mem_write(m, mem, 0) : SN_INVALID_ID;
    bool constant_rom = sn_lower_mem_constant_rom(m, mem);
    sn_obj_id_t zero = constant_rom ? SN_INVALID_ID : sn_module_add_named_obj(m, SN_CONST0, 1, false, 0, NULL);
    sn_obj_id_t clock = write == SN_INVALID_ID ? zero : sn_obj_fanin(m, write, SN_MEM_WRITE_CLOCK);
    char* base = sn_lower_mem_path("", m, mem);
    char* name = (char*)malloc(strlen(base) + 32);
    char* sec_source = NULL;
    size_t sec_path_length = 0;
    long long sec_first = 0;
    long long word_base = 0;
    sn_name_id_t word_range = SN_INVALID_ID;
    unsigned sec_depth = 0, sec_width = 0;
    int sec_left = 0, sec_right = 0;
    for (size_t j = index->attributes ? index->attributes[mem] : 0; j; j = index->attributes[index->count + j - 1])
    {
        const sn_attribute_record_t* attr = &sn_vec_at(sn_attribute_record_t, &m->attribute_records, j - 1);
        const char* key = sn_name_get(&m->design->names, attr->name);
        const char* value = sn_name_get(&m->design->names, attr->value);
        if (!strcmp(key, "sn_register_range")) word_range = attr->value;
        if (!strcmp(key, "sn_memory_base"))
        {
            char* end;
            long long first = strtoll(value, &end, 10);
            if (!*end && first >= INT32_MIN && first <= INT32_MAX) word_base = first;
        }
        if (strcmp(key, "sn_sec_memory")) continue;
        const char* separator = strrchr(value, '|');
        char extra;
        if (sec_source || !separator || separator == value ||
            sscanf(separator + 1, "%lld:%u:%d:%d:%u%c", &sec_first, &sec_depth,
                   &sec_left, &sec_right, &sec_width, &extra) != 5 ||
            sec_depth != depth || sec_width != width ||
            (sec_left >= sec_right ? (int64_t)sec_left - sec_right + 1 :
                                      (int64_t)sec_right - sec_left + 1) != width)
        {
            free(sec_source);
            sec_source = NULL;
            break;
        }
        sec_path_length = (size_t)(separator - value);
        sec_source = (char*)malloc(sec_path_length + 1);
        assert(sec_source);
        memcpy(sec_source, value, sec_path_length);
        sec_source[sec_path_length] = 0;
    }
    assert(name);
    for (uint32_t i = 0; i < reach; i++)
    {
        if (constant_rom)
        {
            words[i] = sn_lower_mem_const_slice(m, data, i * width, width);
            continue;
        }
        snprintf(name, strlen(base) + 32, "%s[%lld]", base, word_base + i);
        sn_obj_pair_t reg = sn_module_add_reg_pair(m, width, sn_obj_is_signed(m, mem), name, NULL, clock);
        words[i] = reg.out;
        if (word_range != SN_INVALID_ID)
            sn_module_add_attribute_record(m, reg.out, "sn_register_range", sn_name_get(&m->design->names, word_range));
        if (sec_source)
        {
            size_t identity_size = sec_path_length + 96;
            char* identity = (char*)malloc(identity_size);
            assert(identity);
            int written = snprintf(identity, identity_size, "%.*s[%lld]|%d:%d:%u",
                (int)sec_path_length, sec_source, sec_first + i, sec_left, sec_right, width);
            assert(written > 0 && (size_t)written < identity_size);
            (void)written;
            sn_module_add_attribute_record(m, reg.out, "sn_sec_identity", identity);
            free(identity);
        }
        sn_obj_id_t enable = zero, next = reg.out;
        uint32_t count = writers ? (writers[i] != SN_INVALID_ID) : write_count;
        for (uint32_t port = 0; port < count; port++)
        {
            sn_obj_id_t w = writers ? writers[i] : sn_obj_mem_write(m, mem, port);
            sn_obj_id_t sel = sn_lower_mem_decode(m, sn_obj_fanin(m, w, SN_MEM_WRITE_ADDRESS), i);
            sn_obj_id_t we = sn_obj_fanin(m, w, SN_MEM_WRITE_ENABLE);
            sn_obj_id_t value = sn_obj_fanin(m, w, SN_MEM_WRITE_DATA);
            if (we != SN_INVALID_ID) sel = sn_lower_mem_op2(m, SN_BIT_AND, 1, sel, we);
            enable = port ? sn_lower_mem_op2(m, SN_BIT_OR, 1, enable, sel) : sel;
            next = port ? sn_module_add_mux(m, sel, value, next, NULL) : value;
        }
        sn_reg_set_fanin(m, reg.out, SN_REG_ENABLE, enable);
        sn_reg_set_fanin(m, reg.out, SN_REG_DATA, next);
        sn_obj_id_t initial = sn_lower_mem_const_slice(m, data, i * width, width);
        sn_obj_id_t valid = sn_lower_mem_const_slice(m, mask, i * width, width);
        sn_reg_set_init(m, reg.out, initial, valid);
    }
    free(sec_source);
    unsigned registered_reads = 0;
    // Decode once per word/read port. A balanced OR tree combines disjoint
    // selected words without padding large, non-power-of-two memories.
    for (size_t k = index->reads ? index->reads[mem] : 0; k; k = index->reads[index->count + k - 1])
    {
        sn_obj_id_t read = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_READ], k - 1);
        sn_obj_id_t addr = sn_obj_fanin(m, read, SN_MEM_READ_ADDRESS);
        sn_obj_id_t rc = sn_obj_fanin(m, read, SN_MEM_READ_CLOCK);
        sn_obj_id_t re = sn_obj_fanin(m, read, SN_MEM_READ_ENABLE);
        sn_obj_id_t empty = sn_module_add_named_obj(m, SN_CONST0, width, false, 0, NULL);
        // A wider port may require more storage than this read can address.
        uint32_t count = sn_lower_mem_reach_of(m, addr, reach);
        if (!count || sn_lower_mem_const_addr(m, addr))
        {
            terms[0] = count ? words[count - 1] : empty;
            count = 1;
        }
        else
            for (uint32_t i = 0; i < count; i++)
                terms[i] = sn_module_add_mux(m, sn_lower_mem_decode(m, addr, i), words[i], empty, NULL);
        while (count > 1)
        {
            uint32_t next = 0;
            for (uint32_t i = 0; i + 1 < count; i += 2)
                terms[next++] = sn_lower_mem_op2(m, SN_BIT_OR, width, terms[i], terms[i + 1]);
            if (count & 1) terms[next++] = terms[count - 1];
            count = next;
        }
        sn_obj_id_t value = terms[0];
        if (rc != SN_INVALID_ID)
        {
            // Move an existing read name to its state, or identify an
            // implicit pipeline stage by the memory and read-port order.
            snprintf(name, strlen(base) + 32, "%s_read%u", base, registered_reads++);
            sn_name_id_t port_name = sn_obj_name_id(m, read);
            sn_obj_pair_t reg = sn_module_add_reg_pair(m, width, sn_obj_is_signed(m, mem),
                port_name == SN_INVALID_ID ? name : sn_obj_name(m, read), NULL, rc);
            sn_vec_at(sn_name_id_t, &m->name_ids, read) = SN_INVALID_ID;
            sn_reg_set_fanin(m, reg.out, SN_REG_ENABLE, re);
            sn_reg_set_fanin(m, reg.out, SN_REG_DATA, value);
            value = reg.out;
        }
        sn_lower_mem_retype(m, read, SN_BUF, value);
    }
    free(name);
    free(base);
    free(terms);
    free(words);
    free(writers);
    for (uint32_t i = 0; i < write_count; i++)
        sn_lower_mem_retype(m, sn_obj_mem_write(m, mem, i), SN_CONST0, SN_INVALID_ID);
    sn_lower_mem_retype(m, in, SN_CONST0, SN_INVALID_ID);
    sn_lower_mem_retype(m, mem, SN_CONST0, SN_INVALID_ID);
    return true;
}

// Copy-on-change hierarchy traversal: an occurrence selected by path receives
// its own specialized definition. Unselected siblings continue using the old
// definition. With no paths, or with explicit all-selection, memoization reuses
// each rewritten definition. Preview still counts all physical occurrences.
static inline sn_module_id_t sn_lower_mem_visit(sn_lower_mem_t* ctx, sn_module_id_t id, const char* path)
{
    if (ctx->profile)
        sn_profile_progress(ctx->profile, ctx->preview ? "preview" : "lower", "visits", ctx->visits++, 0);
    bool memoize = ctx->all || !ctx->path_count;
    if (!ctx->preview && memoize && ctx->cache[id] != SN_INVALID_ID) return ctx->cache[id];
    sn_module_t* m = sn_design_get_module(ctx->design, id);
    if (sn_module_is_technology_primitive(m)) return id;
    size_t nmem = m->type_objects[SN_MEM_OUT].size, ninst = m->type_objects[SN_INST].size;
    unsigned char* chosen = (unsigned char*)calloc(nmem + 1, 1);
    sn_module_id_t* children = (sn_module_id_t*)malloc((ninst + 1) * sizeof(sn_module_id_t));
    assert(chosen && children);
    bool changed = false;
    sn_lower_mem_index_t index = {0, NULL, NULL};
    for (size_t i = 0; i < nmem; i++)
    {
        sn_obj_id_t mem = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_OUT], i);
        uint32_t width = sn_obj_width(m, mem), depth = sn_obj_mem_depth(m, mem);
        char* full = sn_lower_mem_path(path, m, mem);
        if (sn_lower_mem_selected(ctx, full, (uint64_t)width * depth))
        {
            // Expansion computes its own bound. Only scan here for preview or a possible overflow.
            if (ctx->preview || (uint64_t)width * depth > UINT32_MAX)
            {
                if (!index.count && !sn_lower_mem_index(&index, m, false))
                {
                    fprintf(ctx->out, "Cannot index memory read ports.\n");
                    ctx->valid = false;
                    free(full);
                    break;
                }
                depth = sn_lower_mem_reachable_depth(m, mem, &index);
            }
            uint64_t bits = (uint64_t)width * depth;
            bool multi = sn_obj_mem_write_count(m, mem) > 1;
            const char* error = NULL;
            if (bits > UINT32_MAX)
                error = "storage width exceeds supported limit";
            else if (multi && !ctx->multi_writers)
                error = "multiple write ports; use -c for same-clock priority";
            else if (multi && !sn_lower_mem_same_clock(m, mem))
                error = "different write clocks";
            if (error)
            {
                bool skip = ctx->all && ctx->multi_writers;
                if (ctx->preview)
                {
                    if (skip) ++ctx->skipped;
                    fprintf(ctx->out, "%s %s: %s.\n", skip ? "Skipping" : "Cannot lower", full, error);
                }
                if (!skip) ctx->valid = false;
                free(full);
                continue;
            }
            chosen[i] = 1;
            changed = true;
            if (ctx->preview)
            {
                ctx->memories++;
                if (multi) ++ctx->multi;
                if (!sn_lower_mem_constant_rom(m, mem)) ctx->storage_bits += bits;
                if (ctx->memories <= 32 && !(ctx->profile && ctx->profile->compact)) fprintf(ctx->out, "  %s: %u x %u = %llu storage bits%s\n",
                    full, depth, width, (unsigned long long)bits, multi ? " (highest enabled port wins on collision)" : "");
                for (size_t r = index.reads ? index.reads[mem] : 0; r; r = index.reads[index.count + r - 1])
                {
                    sn_obj_id_t read = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_READ], r - 1);
                    sn_obj_id_t addr = sn_obj_fanin(m, read, SN_MEM_READ_ADDRESS);
                    if (!sn_lower_mem_const_addr(m, addr))
                        ctx->mux_bits += (uint64_t)width * sn_lower_mem_reach_of(m, addr, depth);
                    if (sn_obj_fanin(m, read, SN_MEM_READ_CLOCK) != SN_INVALID_ID) ctx->read_reg_bits += width;
                }
            }
        }
        free(full);
    }
    free(index.reads);
    bool expand = changed;
    for (size_t i = 0; i < ninst; i++)
    {
        sn_obj_id_t inst = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], i);
        char* full = sn_lower_mem_path(path, m, inst);
        sn_module_id_t child = sn_inst_module_id(m, inst);
        children[i] = sn_lower_mem_visit(ctx, child, full);
        changed |= children[i] != child;
        free(full);
    }
    sn_module_id_t result = id;
    if (!ctx->preview && changed && ctx->valid)
    {
        sn_profile_phase(ctx->profile, "rebuild");
        const char* source_name = sn_name_get(&ctx->design->names, m->name);
        size_t name_size = strlen(source_name) + 48;
        char* name = (char*)malloc(name_size);
        assert(name);
        uint32_t suffix = 0;
        do
            snprintf(name, name_size, "%s_lower_mem_%u", source_name, suffix++);
        while (sn_design_find_module(ctx->design, name) != SN_INVALID_ID);
        result = sn_design_dup_module_topo(ctx->design, id, name);
        free(name);
        sn_module_t* target = sn_design_get_module(ctx->design, result);
        for (size_t i = 0; i < ninst; i++)
        {
            sn_obj_id_t old = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_INST], i);
            sn_obj_set_data(target, sn_vec_at(sn_obj_id_t, &m->copy_ids, old), children[i]);
        }
        sn_profile_phase(ctx->profile, "expand");
        sn_lower_mem_index_t ports = {0, NULL, NULL};
        if (expand && !sn_lower_mem_index(&ports, target, true))
        {
            fprintf(ctx->out, "Cannot index memory ports and attributes.\n");
            ctx->valid = false;
        }
        for (size_t i = 0; ctx->valid && i < nmem; i++)
            if (chosen[i])
            {
                sn_obj_id_t old = sn_vec_at(sn_obj_id_t, &m->type_objects[SN_MEM_OUT], i);
                const char* error;
                if (!sn_lower_mem_expand(target, sn_vec_at(sn_obj_id_t, &m->copy_ids, old), &ports, &error))
                {
                    fprintf(ctx->out, "Cannot lower memory: %s.\n", error);
                    ctx->valid = false;
                    break;
                }
                if (ctx->profile) ++ctx->expanded;
            }
        free(ports.reads);
        free(ports.attributes);
        if (expand) sn_lower_mem_compact(target);
        sn_profile_phase(ctx->profile, "reorder");
        if (ctx->valid) sn_design_reorder_module_topo(ctx->design, result);
        if (ctx->profile) ++ctx->rebuilt;
        sn_profile_phase(ctx->profile, "traversal");
    }
    if (!ctx->preview && memoize) ctx->cache[id] = result;
    free(chosen);
    free(children);
    return result;
}
/**Function*************************************************************

  Synopsis    [Applies the same checked memory normalization to SN and its CEC reference.]

***********************************************************************/
static inline bool sn_lower_mem_commit(sn_lower_mem_t* ctx, sn_module_id_t root, sn_module_id_t* top)
{
    sn_module_id_t mapped;
    ctx->preview = false;
    ctx->visits = 0;
    sn_profile_phase(ctx->profile,"traversal");
    ctx->cache = ABC_ALLOC(sn_module_id_t, ctx->design->modules.size);
    for (size_t i = 0; i < ctx->design->modules.size; i++) ctx->cache[i] = SN_INVALID_ID;
    mapped = sn_lower_mem_visit(ctx, root, "");
    if (!ctx->valid) return false;
    sn_profile_phase(ctx->profile,"replace");
    // Replace the selected definition, preserving its public name and all
    // callers. The old body is discarded in both top and non-top modes.
    if (mapped != root)
    {
        sn_module_t * old = sn_design_get_module(ctx->design, root);
        sn_design_replace_appended_module(ctx->design, root, old->name, mapped);
        // Binary SN defaults to the last definition. Keep the actual top
        // last even when specialization appended definitions below it.
        sn_module_id_t last = (sn_module_id_t)ctx->design->modules.size - 1;
        sn_module_id_t previous = *top;
        if (previous != last)
        {
            sn_design_swap_modules(ctx->design, previous, last);
            *top = last;
        }
    }
    return true;
}

ABC_NAMESPACE_HEADER_END
#endif
