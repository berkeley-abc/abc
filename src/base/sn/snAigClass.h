/**CFile****************************************************************

  FileName    [snAigClass.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Exact structural classes of combinational AIG partitions with ordered ports.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snAigClass.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__base__sn__snAigClass_h
#define ABC__base__sn__snAigClass_h

#include "aig/gia/gia.h"
#include "misc/st/st.h"

ABC_NAMESPACE_HEADER_START

typedef struct Sn_AigKey_t_
{
    size_t Size;
    unsigned Hash, Representative;
    uint64_t Ands;
    unsigned * pWords;
} Sn_AigKey_t;

typedef struct Sn_AigPair_t_ { unsigned Lit0, Lit1, Object; } Sn_AigPair_t;

static inline int Sn_AigPairCompare( const void * a, const void * b )
{
    const Sn_AigPair_t * x = (const Sn_AigPair_t *)a, * y = (const Sn_AigPair_t *)b;
    if ( x->Lit0 != y->Lit0 ) return x->Lit0 < y->Lit0 ? -1 : 1;
    return (x->Lit1 > y->Lit1) - (x->Lit1 < y->Lit1);
}

static inline int Sn_AigKeyCompare( const char * a, const char * b )
{
    const Sn_AigKey_t * x = (const Sn_AigKey_t *)a, * y = (const Sn_AigKey_t *)b;
    return x->Size != y->Size || memcmp(x->pWords, y->pWords, x->Size * sizeof(unsigned));
}

static inline int Sn_AigKeyHash( const char * a, int Bins )
{
    return (int)(((const Sn_AigKey_t *)a)->Hash % (unsigned)Bins);
}

static inline enum st__retval Sn_AigKeyFree( char * a, char * record, char * arg )
{
    (void)record; (void)arg;
    free(((Sn_AigKey_t *)a)->pWords);
    free(a);
    return st__CONTINUE;
}

static inline void Sn_AigClassesFree( st__table * p )
{
    if ( !p ) return;
    st__foreach(p, Sn_AigKeyFree, NULL);
    st__free_table(p);
}

/**Function*************************************************************

  Synopsis    [Interns a cleaned AIG by structure with fixed CI and CO order.]

  Description [Number each level in sorted fanin order, including edge phases.
               Comparing the entire encoding handles hash collisions and is
               independent of gate creation order and commutative pin order.
               The key covers the combinational cut. Reconstruction retains
               the state and child declarations of each original boundary.]

***********************************************************************/
static inline Sn_AigKey_t * Sn_AigClassAdd( st__table * pClasses, Gia_Man_t * pGia, unsigned Module )
{
    int nLevels = Gia_ManLevelNum(pGia), nAnds = Gia_ManAndNum(pGia), i, k;
    size_t Size = 2 + (size_t)nAnds * 2 + Gia_ManCoNum(pGia), pos = 0;
    Sn_AigKey_t * pKey = (Sn_AigKey_t *)calloc(1, sizeof(Sn_AigKey_t));
    unsigned * pIds = (unsigned *)calloc((size_t)Gia_ManObjNum(pGia), sizeof(unsigned));
    int * pEnds = (int *)calloc((size_t)nLevels + 1, sizeof(int));
    Sn_AigPair_t * pPairs = (Sn_AigPair_t *)calloc(nAnds ? (size_t)nAnds : 1, sizeof(Sn_AigPair_t));
    Sn_AigKey_t * pResult = NULL;
    Gia_Obj_t * pObj;
    unsigned next = 1;
    char * pRecord = NULL;
    if ( !pKey || !pIds || !pEnds || !pPairs || Size > SIZE_MAX/sizeof(unsigned) ) goto done;
    pKey->pWords = (unsigned *)malloc(Size * sizeof(unsigned));
    if ( !pKey->pWords ) goto done;
    pKey->Size = Size;
    pKey->Ands = nAnds;
    pKey->Representative = Module;
    pKey->pWords[pos++] = Gia_ManCiNum(pGia);
    pKey->pWords[pos++] = Gia_ManCoNum(pGia);
    Gia_ManForEachCi(pGia, pObj, i) pIds[Gia_ObjId(pGia,pObj)] = next++;
    Gia_ManForEachAnd(pGia, pObj, i) ++pEnds[Gia_ObjLevelId(pGia,i)];
    for ( k = 1; k <= nLevels; ++k ) pEnds[k] += pEnds[k-1];
    Gia_ManForEachAnd(pGia, pObj, i) pPairs[--pEnds[Gia_ObjLevelId(pGia,i)]].Object = i;
    for ( k = 1; k <= nLevels; ++k )
    {
        int begin = pEnds[k], end = k == nLevels ? nAnds : pEnds[k+1];
        for ( i = begin; i < end; ++i )
        {
            pObj = Gia_ManObj(pGia,pPairs[i].Object);
            unsigned a = 2*pIds[Gia_ObjFaninId0p(pGia,pObj)] + Gia_ObjFaninC0(pObj);
            unsigned b = 2*pIds[Gia_ObjFaninId1p(pGia,pObj)] + Gia_ObjFaninC1(pObj);
            pPairs[i].Lit0 = a < b ? a : b;
            pPairs[i].Lit1 = a < b ? b : a;
        }
        if ( end - begin > 1 ) qsort(pPairs + begin, end-begin, sizeof(*pPairs), Sn_AigPairCompare);
        for ( i = begin; i < end; ++i )
        {
            pIds[pPairs[i].Object] = next++;
            pKey->pWords[pos++] = pPairs[i].Lit0;
            pKey->pWords[pos++] = pPairs[i].Lit1;
        }
    }
    Gia_ManForEachCo(pGia, pObj, i)
        pKey->pWords[pos++] = 2*pIds[Gia_ObjFaninId0p(pGia,pObj)] + Gia_ObjFaninC0(pObj);
    assert(pos == Size);
    for ( pos = 0; pos < Size; ++pos ) pKey->Hash = (pKey->Hash ^ pKey->pWords[pos]) * 16777619u;
    if ( st__lookup(pClasses, (char *)pKey, &pRecord) )
        pResult = (Sn_AigKey_t *)pRecord;
    else if ( st__insert(pClasses, (char *)pKey, (char *)pKey) != st__OUT_OF_MEM )
    {
        pResult = pKey;
        pKey = NULL;
    }
done:
    if ( pKey ) Sn_AigKeyFree((char *)pKey,NULL,NULL);
    free(pIds); free(pEnds); free(pPairs);
    return pResult;
}

ABC_NAMESPACE_HEADER_END
#endif
