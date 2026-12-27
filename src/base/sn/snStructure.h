/**CFile****************************************************************

  FileName    [snStructure.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Exact module structure before bit blasting.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snStructure.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snStructure_h
#define ABC__base__sn__snStructure_h

#include "sn.h"
#include "misc/st/st.h"

ABC_NAMESPACE_HEADER_START

// Keys borrow immutable arrays within one design and one set of blast options.
// A hit preserves local object numbers as well as boundary order. Names, source
// records, placement and copy maps always belong to the original definition.
typedef struct Sn_StructKey_t_
{
    const sn_module_t * pModule;
    const uint8_t * pValues;
    size_t nValues;
    unsigned Hash;
} Sn_StructKey_t;

/**Function*************************************************************

  Synopsis    [Checks every structural field after a hash match.]

  Description [Object data includes global constant, gate and child IDs.
               Identical child IDs imply identical child output facts. The
               optional values cover the actual constant bindings on PIs.]

***********************************************************************/
static inline int Sn_StructCompare( const char * a, const char * b )
{
    const Sn_StructKey_t * x = (const Sn_StructKey_t *)a;
    const Sn_StructKey_t * y = (const Sn_StructKey_t *)b;
    const sn_module_t * m = x->pModule, * n = y->pModule;
    if ( x->Hash != y->Hash || m->flags != n->flags || x->nValues != y->nValues ||
         (x->nValues && memcmp(x->pValues, y->pValues, x->nValues)) ) return 1;
#define SN_STRUCT_DIFFER(field, type) (m->field.size != n->field.size || \
    (m->field.size && memcmp(m->field.data, n->field.data, sizeof(type) * m->field.size)))
    if ( SN_STRUCT_DIFFER(obj_types, sn_obj_type_t) || SN_STRUCT_DIFFER(width_signed, uint32_t) ||
         SN_STRUCT_DIFFER(fanin_counts, sn_fanin_count_t) || SN_STRUCT_DIFFER(fanin_offsets, uint32_t) ||
         SN_STRUCT_DIFFER(obj_data, uint32_t) || SN_STRUCT_DIFFER(fanins, sn_obj_id_t) ) return 1;
    // Reordering can preserve the original natural order separately.
    for ( int i = 0; i < SN_OBJ_TYPE_COUNT; ++i )
        if ( SN_STRUCT_DIFFER(type_objects[i], sn_obj_id_t) ) return 1;
#undef SN_STRUCT_DIFFER
    return 0;
}

static inline int Sn_StructHash( const char * a, int Bins )
{
    return (int)(((const Sn_StructKey_t *)a)->Hash % (unsigned)Bins);
}

/**Function*************************************************************

  Synopsis    [Finds the first identical small definition in this pass.]

  Description [Limit hashing work on large masters. A miss or lack of cache
               space simply sends this definition through normal extraction.]

***********************************************************************/
static inline sn_module_id_t Sn_StructFind( st__table * pTable, const sn_module_t * m,
    const uint8_t * pValues, size_t nValues )
{
    Sn_StructKey_t Key, * pKey;
    char * pRecord = NULL;
    if ( !pTable || m->obj_types.size > 512 || m->fanins.size > 2048 || nValues > 4096 ||
         sn_module_is_technology_primitive(m) ) return m->id;
    Key.pModule = m;
    Key.pValues = pValues;
    Key.nValues = nValues;
    Key.Hash = (unsigned)(sn_liberty_hash_bytes(m->obj_types.data, m->obj_types.size * sizeof(sn_obj_type_t)) ^
                          sn_liberty_hash_bytes(m->width_signed.data, m->width_signed.size * sizeof(uint32_t)) ^
                          sn_liberty_hash_bytes(m->obj_data.data, m->obj_data.size * sizeof(uint32_t)) ^
                          sn_liberty_hash_bytes(m->fanins.data, m->fanins.size * sizeof(sn_obj_id_t)) ^
                          sn_liberty_hash_bytes(pValues, nValues));
    if ( st__lookup(pTable, (char *)&Key, &pRecord) )
        return ((Sn_StructKey_t *)pRecord)->pModule->id;
    pKey = (Sn_StructKey_t *)malloc(sizeof(Key));
    if ( pKey )
    {
        *pKey = Key;
        if ( st__insert(pTable, (char *)pKey, (char *)pKey) == st__OUT_OF_MEM ) free(pKey);
    }
    return m->id;
}

static inline enum st__retval Sn_StructFreeKey( char * a, char * record, char * arg )
{
    (void)record; (void)arg;
    free(a);
    return st__CONTINUE;
}

static inline void Sn_StructFree( st__table * pTable )
{
    if ( !pTable ) return;
    st__foreach(pTable, Sn_StructFreeKey, NULL);
    st__free_table(pTable);
}

ABC_NAMESPACE_HEADER_END
#endif
