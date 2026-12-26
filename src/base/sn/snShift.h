/**CFile****************************************************************

  FileName    [snShift.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Bit usage of shifts feeding static wiring and dynamic selections.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snShift.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snShift_h
#define ABC__base__sn__snShift_h

#include "sn.h"

ABC_NAMESPACE_HEADER_START

typedef struct sn_shift_use_t
{
    uint32_t* bits;
    uint32_t count;
    bool tracked;
} sn_shift_use_t;

static inline bool sn_is_shift(sn_obj_type_t type)
{
    return type == SN_SHL || type == SN_SHR || type == SN_ASHL || type == SN_ASHR;
}

static inline bool sn_shift_wiring(sn_obj_type_t type)
{
    return type == SN_MUX || type == SN_SLICE || type == SN_BUF || type == SN_POS ||
           type == SN_CAST || type == SN_CONCAT || type == SN_REPLICATE || type == SN_BIT_NOT;
}

static inline bool sn_shift_bit_used(const sn_shift_use_t* use, uint32_t width, uint32_t bit)
{
    return use->count == width || (use->bits && ((use->bits[bit / 32] >> (bit % 32)) & 1));
}

static inline bool sn_shift_mark(sn_shift_use_t* use, uint32_t width, uint32_t bit)
{
    if (sn_shift_bit_used(use, width, bit)) return true;
    if (!use->bits)
        use->bits = (uint32_t*)calloc(sn_const_word_count(width), sizeof(uint32_t));
    if (!use->bits) return false;
    use->bits[bit / 32] |= UINT32_C(1) << (bit % 32);
    ++use->count;
    return true;
}

static inline void sn_shift_uses_free(sn_shift_use_t* uses, size_t count)
{
    if (!uses) return;
    for (size_t i = 0; i < count; ++i) free(uses[i].bits);
    free(uses);
}

/**Function*************************************************************

  Synopsis    [Finds shift result bits read by slices, muxes and transparent wiring.]

  Description [A forward pass identifies the fanout of shifts. A reverse
               pass unions bit uses through that wiring. Every other consumer,
               including child and state boundaries, can read its entire input.
               This depends on the definition, not its current PI values.]

***********************************************************************/
static inline sn_shift_use_t* sn_shift_uses(const sn_module_t* m)
{
    size_t n = m->obj_types.size;
    sn_shift_use_t* uses = (sn_shift_use_t*)calloc(n, sizeof(*uses));
    if (!uses) return NULL;
    for (sn_obj_id_t id = 0; id < n; ++id)
    {
        sn_obj_type_t type = sn_obj_type(m,id);
        uses[id].tracked = sn_is_shift(type);
        if (!sn_shift_wiring(type)) continue;
        for (uint32_t pin = 0; pin < sn_obj_fanin_count(m,id); ++pin)
            uses[id].tracked |= uses[sn_obj_fanin(m,id,pin)].tracked;
    }
    // Controls of a state-pair output may refer forward in SN order. Seed
    // every external use before propagating through topological wiring.
    for (sn_obj_id_t id = 0; id < n; ++id)
    {
        if (sn_shift_wiring(sn_obj_type(m,id))) continue;
        for (uint32_t pin = 0; pin < sn_obj_fanin_count(m,id); ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(m,id,pin);
            if (input != SN_INVALID_ID && uses[input].tracked) uses[input].count = sn_obj_width(m,input);
        }
    }
    for (size_t j = n; j-- > 0;)
    {
        sn_obj_id_t id = (sn_obj_id_t)j;
        sn_obj_type_t type = sn_obj_type(m,id);
        if (!sn_shift_wiring(type) || !uses[id].count) continue;
        uint32_t width = sn_obj_width(m,id), offset = 0;
        for (uint32_t pin = 0; pin < sn_obj_fanin_count(m,id); ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(m,id,pin);
            if (input == SN_INVALID_ID) continue;
            uint32_t iw = sn_obj_width(m,input);
            uint32_t begin = type == SN_CONCAT ? offset : 0;
            if (type == SN_CONCAT) offset += iw;
            if (!uses[input].tracked || uses[input].count == iw) continue;
            if ((type == SN_MUX && pin == SN_MUX_SELECT) ||
                (type != SN_SLICE && uses[id].count == width && width >= iw))
            {
                uses[input].count = iw;
                continue;
            }
            uint32_t end = type == SN_CONCAT ? offset : width;
            for (uint32_t bit = begin; bit < end; ++bit)
            {
                if (!sn_shift_bit_used(&uses[id],width,bit)) continue;
                uint32_t source = bit - begin;
                if (type == SN_SLICE)
                {
                    sn_slice_info_t s = sn_obj_slice_info(m,id);
                    source = s.left_index >= s.right_index ? (uint32_t)s.right_index + bit :
                                                            (uint32_t)s.right_index - bit;
                }
                else if (type == SN_REPLICATE) source %= iw;
                else if (source >= iw)
                {
                    if (!sn_obj_is_signed(m, type == SN_CAST ? id : input)) continue;
                    source = iw - 1;
                }
                if (!sn_shift_mark(&uses[input],iw,source))
                {
                    sn_shift_uses_free(uses,n);
                    return NULL;
                }
            }
        }
    }
    return uses;
}

ABC_NAMESPACE_HEADER_END
#endif
