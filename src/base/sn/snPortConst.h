/**CFile****************************************************************

  FileName    [snPortConst.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Compositional constant propagation on hierarchy ports.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snPortConst.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snPortConst_h
#define ABC__base__sn__snPortConst_h

#include "snWireConst.h"

ABC_NAMESPACE_HEADER_START

typedef struct sn_port_facts_t
{
    uint32_t** ports; // PI base indices followed by PO base indices for each definition
    uint8_t* values;  // 0 is unknown, 1 and 2 denote Boolean zero and one
    size_t modules;
    uint64_t inputs, outputs;
} sn_port_facts_t;

typedef struct sn_port_vote_t
{
    uint32_t pending, first;
    uint8_t seen, value; // union of proposed port values, and the proved Boolean value
    uint8_t type, pins[3]; // type zero denotes agreement among all callers
} sn_port_vote_t;

typedef struct sn_port_edge_t { uint32_t dst, next; uint8_t pin; } sn_port_edge_t;

static inline void sn_port_facts_free(sn_port_facts_t* facts)
{
    if (facts->ports)
        for (size_t i = 0; i < facts->modules; ++i) free(facts->ports[i]);
    free(facts->ports);
    free(facts->values);
}

// A child output corresponds to its positional PO even for a multi-output instance.
// State, opaque technology and every other unproved source remain unconstrained.
static inline uint32_t sn_port_index(const sn_port_facts_t* facts, const sn_module_t* m,
                                     sn_obj_id_t id, uint32_t bit)
{
    if (id == SN_INVALID_ID) return SN_INVALID_ID;
    sn_obj_type_t type = sn_obj_type(m,id);
    if (type == SN_PI && facts->ports[m->id])
        return facts->ports[m->id][sn_obj_data(m,id)] + bit;
    if (type != SN_INST && type != SN_FAN) return SN_INVALID_ID;
    sn_obj_id_t inst = type == SN_FAN ? sn_fan_owner(m,id) : id;
    if (sn_obj_type(m,inst) != SN_INST) return SN_INVALID_ID;
    sn_module_id_t child = sn_inst_module_id(m,inst);
    if (!facts->ports[child]) return SN_INVALID_ID;
    size_t nPis = sn_design_get_module_const(m->design,child)->type_objects[SN_PI].size;
    return facts->ports[child][nPis + (type == SN_FAN ? sn_fan_output_index(m,id) : 0)] + bit;
}

static inline int sn_port_constant(void* context, const sn_module_t* m, sn_obj_id_t id, uint32_t bit)
{
    const sn_port_facts_t* facts = (const sn_port_facts_t*)context;
    uint32_t index = sn_port_index(facts,m,id,bit);
    return index == SN_INVALID_ID ? -1 : (int)facts->values[index] - 1;
}

typedef struct sn_port_trace_t
{
    const sn_module_t* module;
    sn_port_facts_t* facts;
    sn_vec_t *nodes, *edges;
    uint32_t** local; // sparse per-bit indices of gates reached from port drivers
    sn_vec_t pending; // (object, bit, node) triples, processed without recursion
} sn_port_trace_t;

static inline bool sn_port_logic(sn_obj_type_t t)
{
    return t == SN_BIT_NOT || t == SN_BIT_AND || t == SN_BIT_OR || t == SN_BIT_XOR ||
           t == SN_BIT_XNOR || t == SN_MUX;
}

static inline void sn_port_supply(sn_port_vote_t* dst, unsigned pin, uint8_t value)
{
    if (dst->type) dst->pins[pin] = value;
    else dst->seen |= value ? value : 3;
}

static inline uint8_t sn_port_resolve(const sn_port_vote_t* n)
{
    uint8_t a = n->pins[0], b = n->pins[1];
    switch (n->type)
    {
    case 0: return !n->pending && n->seen < 3 ? n->seen : 0;
    case SN_BIT_NOT: return a ? 3 - a : 0;
    case SN_BIT_AND: return a == 1 || b == 1 ? 1 : (a == 2 && b == 2 ? 2 : 0);
    case SN_BIT_OR:  return a == 2 || b == 2 ? 2 : (a == 1 && b == 1 ? 1 : 0);
    case SN_BIT_XOR: case SN_BIT_XNOR:
        return a && b ? 1 + ((a != b) ^ (n->type == SN_BIT_XNOR)) : 0;
    case SN_MUX:
        return a ? n->pins[a == 2 ? SN_MUX_SELECTED : SN_MUX_DEFAULT] :
                   (b == n->pins[SN_MUX_DEFAULT] ? b : 0);
    default: assert(0); return 0;
    }
}

// Connect one source bit. Only Boolean gates reached from boundary drivers
// enter the proof graph. Each (object, bit) is visited once in this definition.
static inline bool sn_port_driver(sn_port_trace_t* t, uint32_t dst, unsigned pin,
                                  sn_obj_id_t obj, uint32_t bit)
{
    const sn_module_t* m = t->module;
    int value = sn_wire_driver(m,&obj,&bit);
    uint32_t src = value < 0 ? sn_port_index(t->facts,m,obj,bit) : SN_INVALID_ID;
    if (value < 0 && src == SN_INVALID_ID && obj != SN_INVALID_ID && sn_port_logic(sn_obj_type(m,obj)))
    {
        if (!t->local) t->local = (uint32_t**)calloc(m->obj_types.size,sizeof(*t->local));
        if (!t->local) return false;
        if (!t->local[obj]) t->local[obj] = (uint32_t*)calloc(sn_obj_width(m,obj),sizeof(uint32_t));
        if (!t->local[obj]) return false;
        if (!t->local[obj][bit])
        {
            if (t->nodes->size >= SN_INVALID_ID - 1u || t->pending.size > SIZE_MAX - 3 ||
                !sn_vec_try_reserve_raw(t->nodes,sizeof(sn_port_vote_t),t->nodes->size + 1) ||
                !sn_vec_try_reserve_raw(&t->pending,sizeof(uint32_t),t->pending.size + 3)) return false;
            src = (uint32_t)t->nodes->size;
            sn_vec_push(sn_port_vote_t,t->nodes)->type = (uint8_t)sn_obj_type(m,obj);
            t->local[obj][bit] = src + 1;
            *sn_vec_push(uint32_t,&t->pending) = obj;
            *sn_vec_push(uint32_t,&t->pending) = bit;
            *sn_vec_push(uint32_t,&t->pending) = src;
        }
        else src = t->local[obj][bit] - 1;
    }
    sn_port_vote_t* dest = &sn_vec_at(sn_port_vote_t,t->nodes,dst);
    if (src == SN_INVALID_ID) sn_port_supply(dest,pin,(uint8_t)(value + 1));
    else
    {
        if (t->edges->size >= SN_INVALID_ID - 1u ||
            !sn_vec_try_reserve_raw(t->edges,sizeof(sn_port_edge_t),t->edges->size + 1)) return false;
        sn_port_edge_t* edge = sn_vec_push(sn_port_edge_t,t->edges);
        sn_port_vote_t* source = &sn_vec_at(sn_port_vote_t,t->nodes,src);
        edge->dst = dst; edge->pin = (uint8_t)pin; edge->next = source->first;
        source->first = (uint32_t)t->edges->size;
        if (!dest->type) ++dest->pending;
    }
    return true;
}

static inline bool sn_port_module(sn_port_trace_t* t, sn_module_id_t root)
{
    const sn_module_t* m = t->module;
    size_t nPi = m->type_objects[SN_PI].size;
    uint32_t* ports = t->facts->ports[m->id];
    if (ports)
    {
        if (m->id == root)
            for (uint32_t b = ports[0]; b < ports[nPi]; ++b) sn_vec_at(sn_port_vote_t,t->nodes,b).seen = 3;
        for (size_t i = 0; i < m->type_objects[SN_PO].size; ++i)
        {
            sn_obj_id_t po = sn_vec_at(sn_obj_id_t,&m->type_objects[SN_PO],i);
            for (uint32_t b = 0; b < sn_obj_width(m,po); ++b)
                if (!sn_port_driver(t,ports[nPi+i]+b,0,po,b)) return false;
        }
    }
    for (size_t i = 0; i < m->type_objects[SN_INST].size; ++i)
    {
        sn_obj_id_t inst = sn_vec_at(sn_obj_id_t,&m->type_objects[SN_INST],i);
        uint32_t* child = t->facts->ports[sn_inst_module_id(m,inst)];
        if (!child) continue;
        for (uint32_t pin = 0; pin < sn_obj_fanin_count(m,inst); ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(m,inst,pin);
            for (uint32_t b = child[pin]; b < child[pin+1]; ++b)
            {
                if (!ports) sn_vec_at(sn_port_vote_t,t->nodes,b).seen = 3;
                else if (!sn_port_driver(t,b,0,input,b-child[pin])) return false;
            }
        }
    }
    for (size_t i = 0; i < t->pending.size; i += 3)
    {
        sn_obj_id_t obj = sn_vec_at(uint32_t,&t->pending,i);
        uint32_t bit = sn_vec_at(uint32_t,&t->pending,i+1), dst = sn_vec_at(uint32_t,&t->pending,i+2);
        sn_obj_type_t type = sn_obj_type(m,obj);
        bool sign = sn_obj_is_signed(m,sn_obj_fanin(m,obj,0));
        if (type != SN_BIT_NOT && type != SN_MUX) sign &= sn_obj_is_signed(m,sn_obj_fanin(m,obj,1));
        for (uint32_t pin = 0; pin < sn_obj_fanin_count(m,obj); ++pin)
        {
            sn_obj_id_t input = sn_obj_fanin(m,obj,pin);
            uint32_t width = sn_obj_width(m,input), b = type == SN_MUX && pin == SN_MUX_SELECT ? 0 : bit;
            if (b >= width && !sign) sn_port_supply(&sn_vec_at(sn_port_vote_t,t->nodes,dst),pin,1);
            else if (!sn_port_driver(t,dst,pin,input,b < width ? b : width-1)) return false;
        }
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Proves per-bit constants across every caller of a definition.]

  Description [A port is constant once all its drivers have supplied the
               same known value. Follow wiring, bitwise gates and muxes in both directions
               across boundaries. Cyclic dependencies have no starting value.
               Outside callers and the selected top supply unconstrained
               inputs. State and primitive outputs are never guessed.]

***********************************************************************/
static inline bool sn_port_facts_build(sn_port_facts_t* facts, const sn_design_t* design,
                                       sn_module_id_t root, const uint8_t* reachable)
{
    size_t count = 0;
    bool ok = false;
    sn_vec_t edges, queue, nodes;
    sn_vec_init(&edges); sn_vec_init(&queue); sn_vec_init(&nodes);
    facts->modules = design->modules.size;
    facts->ports = (uint32_t**)calloc(facts->modules, sizeof(*facts->ports));
    if (!facts->ports) goto done;
    for (sn_module_id_t id = 0; id < facts->modules; ++id)
    {
        const sn_module_t* m = sn_design_get_module_const(design,id);
        if (!reachable[id] || sn_module_is_technology_primitive(m)) continue;
        size_t nPi = m->type_objects[SN_PI].size, nPorts = nPi + m->type_objects[SN_PO].size;
        facts->ports[id] = (uint32_t*)calloc(nPorts + 1, sizeof(uint32_t));
        if (!facts->ports[id]) goto done;
        for (size_t i = 0; i < nPorts; ++i)
        {
            sn_obj_id_t port = i < nPi ? sn_vec_at(sn_obj_id_t,&m->type_objects[SN_PI],i) :
                                         sn_vec_at(sn_obj_id_t,&m->type_objects[SN_PO],i - nPi);
            uint32_t width = sn_obj_width(m,port);
            if (count > SN_INVALID_ID - width) goto done;
            facts->ports[id][i] = (uint32_t)count;
            count += width;
        }
        facts->ports[id][nPorts] = (uint32_t)count;
    }
    if (!sn_vec_try_reserve_raw(&nodes,sizeof(sn_port_vote_t),count)) goto done;
    sn_vec_resize(sn_port_vote_t,&nodes,count);
    facts->values = (uint8_t*)calloc(count ? count : 1,1);
    if (!facts->values) goto done;
    for (sn_module_id_t id = 0; id < facts->modules; ++id)
    {
        const sn_module_t* m = sn_design_get_module_const(design,id);
        sn_port_trace_t t;
        memset(&t,0,sizeof(t));
        t.module = m; t.facts = facts; t.nodes = &nodes; t.edges = &edges;
        bool traced = sn_port_module(&t,root);
        if (t.local) for (size_t j = 0; j < m->obj_types.size; ++j) free(t.local[j]);
        free(t.local); sn_vec_destroy(&t.pending);
        if (!traced) goto done;
    }
    // Each node acquires a value at most once.
    if (!sn_vec_try_reserve_raw(&queue,sizeof(uint32_t),nodes.size)) goto done;
    for (uint32_t i = 0; i < nodes.size; ++i)
    {
        sn_port_vote_t* node = &sn_vec_at(sn_port_vote_t,&nodes,i);
        node->value = sn_port_resolve(node);
        if (node->value) *sn_vec_push(uint32_t,&queue) = i;
    }
    while (queue.size)
    {
        uint32_t src = sn_vec_at(uint32_t,&queue,--queue.size);
        const sn_port_vote_t* source = &sn_vec_at(sn_port_vote_t,&nodes,src);
        if (src < count) facts->values[src] = source->value;
        for (uint32_t link = source->first; link;)
        {
            sn_port_edge_t edge = sn_vec_at(sn_port_edge_t,&edges,link-1);
            sn_port_vote_t* dest = &sn_vec_at(sn_port_vote_t,&nodes,edge.dst);
            if (!dest->value)
            {
                sn_port_supply(dest,edge.pin,source->value);
                if (!dest->type) --dest->pending;
                dest->value = sn_port_resolve(dest);
                if (dest->value) *sn_vec_push(uint32_t,&queue) = edge.dst;
            }
            link = edge.next;
        }
    }
    for (sn_module_id_t id = 0; id < facts->modules; ++id)
    {
        uint32_t* ports = facts->ports[id];
        if (!ports) continue;
        const sn_module_t* m = sn_design_get_module_const(design,id);
        size_t nPi = m->type_objects[SN_PI].size;
        for (uint32_t b = ports[0]; b < ports[nPi]; ++b) facts->inputs += facts->values[b] != 0;
        for (uint32_t b = ports[nPi]; b < ports[nPi+m->type_objects[SN_PO].size]; ++b)
            facts->outputs += facts->values[b] != 0;
    }
    ok = true;
done:
    sn_vec_destroy(&nodes);
    sn_vec_destroy(&edges); sn_vec_destroy(&queue);
    return ok;
}

ABC_NAMESPACE_HEADER_END
#endif
