/**CFile****************************************************************

  FileName    [snWireConst.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Constant proofs through transparent wiring and loop boundaries.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snWireConst.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snWireConst_h
#define ABC__base__sn__snWireConst_h

#include "sn.h"
ABC_NAMESPACE_HEADER_START

/**Function*************************************************************

  Synopsis    [Follows one wiring bit; returns 0/1, 2 to continue, or -1 if unknown.]

***********************************************************************/
static inline int sn_wire_constant_step(const sn_module_t* module, sn_obj_id_t* object, uint32_t* bit)
{
    sn_obj_type_t type;
    sn_obj_id_t input;
    uint32_t width, count, i;
    if (*object >= module->obj_types.size || *bit >= sn_obj_width(module, *object)) return -1;
    type = sn_obj_type(module, *object);
    if (type == SN_CONST0 || type == SN_CONST1 || type == SN_CONST)
        return sn_const_bit(module, *object, *bit) ? 1 : 0;
    count = sn_obj_fanin_count(module, *object);
    if (type == SN_CONCAT)
    {
        for (i = 0; i < count; ++i)
        {
            input = sn_obj_fanin(module, *object, i);
            if (input >= module->obj_types.size) return -1;
            width = sn_obj_width(module, input);
            if (*bit < width) { *object = input; return 2; }
            *bit -= width;
        }
        return -1;
    }
    if (type != SN_PO && type != SN_LOOP_OUT && type != SN_LOOP_IN && type != SN_BUF &&
        type != SN_POS && type != SN_CAST && type != SN_REPLICATE && type != SN_SLICE) return -1;
    if (count != 1) return -1;
    input = sn_obj_fanin(module, *object, 0);
    if (input >= module->obj_types.size) return -1;
    width = sn_obj_width(module, input);
    if (!width) return -1;
    if (type == SN_SLICE)
    {
        sn_slice_info_t info = sn_obj_slice_info(module, *object);
        int64_t index = info.left_index >= info.right_index ? (int64_t)info.right_index + *bit
                                                           : (int64_t)info.right_index - *bit;
        if (index < 0 || (uint64_t)index >= width) return -1;
        *bit = (uint32_t)index;
    }
    else if (type == SN_REPLICATE) *bit %= width;
    else if (type == SN_BUF || type == SN_POS || type == SN_CAST)
    {
        if (*bit >= width)
        {
            if (!sn_obj_is_signed(module, type == SN_CAST ? *object : input)) return 0;
            *bit = width - 1;
        }
    }
    else if (*bit >= width) return -1;
    *object = input;
    return 2;
}

/**Function*************************************************************

  Synopsis    [Proves a constant through wiring only, detecting cycles in constant space.]

***********************************************************************/
static inline int sn_wire_driver(const sn_module_t* module, sn_obj_id_t* object, uint32_t* bit)
{
    sn_obj_id_t anchor = *object;
    uint32_t anchor_bit = *bit;
    uint64_t period = 1, length = 0;
    int value;
    // Brent's cycle check follows (object, bit), not object alone: a wire loop
    // may revisit an object at another bit before reaching a constant.
    while ((value = sn_wire_constant_step(module, object, bit)) == 2)
    {
        if (*object == anchor && *bit == anchor_bit) { *object = SN_INVALID_ID; return -1; }
        if (++length == period)
        {
            anchor = *object;
            anchor_bit = *bit;
            if (period > UINT64_MAX / 2) { *object = SN_INVALID_ID; return -1; }
            period *= 2;
            length = 0;
        }
    }
    return value;
}

static inline int sn_wire_constant(const sn_module_t* module, sn_obj_id_t object, uint32_t bit)
{
    return sn_wire_driver(module, &object, &bit);
}

ABC_NAMESPACE_HEADER_END
#endif
