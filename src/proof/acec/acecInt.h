/**CFile****************************************************************

  FileName    [acecInt.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [CEC for arithmetic circuits.]

  Synopsis    [Internal declarations.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: acecInt.h,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__proof__acec__acec__int_h
#define ABC__proof__acec__acec__int_h


////////////////////////////////////////////////////////////////////////
///                          INCLUDES                                ///
////////////////////////////////////////////////////////////////////////

#include "aig/gia/gia.h"
#include "acec.h"

////////////////////////////////////////////////////////////////////////
///                         PARAMETERS                               ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_HEADER_START
 

typedef struct Acec_Box_t_ Acec_Box_t;
struct Acec_Box_t_
{
    Gia_Man_t *    pGia;      // AIG manager
    Vec_Wec_t *    vAdds;     // adders by rank
    Vec_Wec_t *    vLeafLits; // leaf literals by rank
    Vec_Wec_t *    vRootLits; // root literals by rank
    Vec_Wec_t *    vShared;   // shared leaves
    Vec_Wec_t *    vUnique;   // unique leaves
};

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                      MACRO DEFINITIONS                           ///
////////////////////////////////////////////////////////////////////////

static inline void Acec_BitWrite( Vec_Bit_t * p, int i, int Value )
{
    unsigned * pWords = (unsigned *)p->pArray;
    assert( i >= 0 && i < p->nSize && (Value == 0 || Value == 1) );
    if ( Value ) Abc_InfoSetBit(pWords, i);
    else pWords[i >> 5] &= ~(1u << (i & 31));
}

static inline int Acec_SignBit( Vec_Int_t * vAdds, int iBox, int b )  { return (Vec_IntEntry(vAdds, 6*iBox+5) >> b)      & 1; }
static inline int Acec_SignBit2( Vec_Int_t * vAdds, int iBox, int b ) { return (Vec_IntEntry(vAdds, 6*iBox+5) >> (16+b)) & 1; }

static inline void Acec_SignSetBit( Vec_Int_t * vAdds, int iBox, int b, int v )  { if ( v ) *Vec_IntEntryP(vAdds, 6*iBox+5) |= (1 << b);      }
static inline void Acec_SignSetBit2( Vec_Int_t * vAdds, int iBox, int b, int v ) { if ( v ) *Vec_IntEntryP(vAdds, 6*iBox+5) |= (1 << (16+b)); }

////////////////////////////////////////////////////////////////////////
///                             ITERATORS                            ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

/*=== acecCo.c ========================================================*/
extern Vec_Int_t *   Gia_PolynCoreOrder( Gia_Man_t * pGia, Vec_Int_t * vAdds, Vec_Int_t * vAddCos, Vec_Int_t ** pvIns, Vec_Int_t ** pvOuts );
extern Vec_Wec_t *   Gia_PolynCoreOrderArray( Gia_Man_t * pGia, Vec_Int_t * vAdds, Vec_Int_t * vRootBoxes );
/*=== acecMult.c ========================================================*/
extern Vec_Int_t *   Acec_MultDetectInputs( Gia_Man_t * p, Vec_Wec_t * vLeafLits, Vec_Wec_t * vRootLits );
extern Vec_Bit_t *   Acec_BoothFindPPG( Gia_Man_t * p );
extern Vec_Bit_t *   Acec_MultMarkPPs( Gia_Man_t * p );
/*=== acecNorm.c ========================================================*/
extern void          Acec_InsertFadd( Gia_Man_t * pNew, int In[3], int Out[2] );
extern Gia_Man_t *   Acec_InsertBox( Acec_Box_t * pBox, int fAll );
/*=== acecTree.c ========================================================*/
extern void          Acec_TreeVerifyPhases( Gia_Man_t * p, Vec_Int_t * vAdds, Vec_Wec_t * vBoxes );
extern void          Acec_TreeVerifyPhases2( Gia_Man_t * p, Vec_Int_t * vAdds, Vec_Wec_t * vBoxes );
extern void          Acec_PrintAdders( Vec_Wec_t * vBoxes, Vec_Int_t * vAdds );
extern void          Acec_TreePrintBox( Acec_Box_t * pBox, Vec_Int_t * vAdds );
extern Acec_Box_t *  Acec_DeriveBox( Gia_Man_t * p, Vec_Bit_t * vIgnore, int fFilterIn, int fFilterOut, int fVerbose );
extern void          Acec_BoxFreeP( Acec_Box_t ** ppBox );
/*=== acecUtil.c ========================================================*/
extern void          Gia_PolynAnalyzeXors( Gia_Man_t * pGia, int fVerbose );
extern Vec_Int_t *   Gia_PolynCollectLastXor( Gia_Man_t * pGia, int fVerbose );
/*=== acecUtil.c ========================================================*/
extern Acec_Box_t *  Acec_ProduceBox( Gia_Man_t * p, int fVerbose );



/*=== acecMulCut.cpp ==================================================*/
// An unavailable strategy has a null reference. An inconsistency ends the invocation.
typedef struct Acec_MulAttempt_t_ { Gia_Man_t * pRef; int fFailed; } Acec_MulAttempt_t;
enum { ACEC_MUL_INCONSISTENT = -2, ACEC_MUL_UNDECIDED = -1, ACEC_MUL_DIFFERENT = 0, ACEC_MUL_EQUAL = 1 };
extern Gia_Man_t *   Acec_MulAlign( Gia_Man_t * pTarget, Gia_Man_t * pRef, int fVerbose, int fCarryRows, int fSimple );
extern int           Acec_MulSelect( Gia_Man_t * pTarget, Gia_Man_t * pCand, Vec_Wec_t * vRoots, Vec_Wec_t * vAlternates, int fVerbose );

typedef struct Acec_CellProof_t_ Acec_CellProof_t;
extern Acec_CellProof_t * Acec_MulCellStart( Gia_Man_t * pGraph );
extern void          Acec_MulCellStop( Acec_CellProof_t * p );
extern int           Acec_MulCellCheck( Acec_CellProof_t * p, int a, int b );
extern void          Acec_MulRarePatterns( Gia_Man_t * p, word * pInputs, int nWords );
extern Gia_Man_t *   Acec_MulPolishChoices( Gia_Man_t * pTarget, Gia_Man_t ** pRefs, int nRefs, int fVerbose, const int * pBounds, int nBounds );
extern Gia_Man_t *   Acec_MulPolish( Gia_Man_t * pTarget, Gia_Man_t * pRef, Gia_Man_t * pOther, int fVerbose );
extern int           Acec_MulProbe( Gia_Man_t * pTarget, Gia_Man_t * pRef, int nMillis, char * pKnown, const int * pBounds, int nBounds, Gia_Man_t ** pCertified );
extern int           Acec_MulCheckProduct( Gia_Man_t * pRef, int nBits );
extern int           Acec_MulQuick( Gia_Man_t * pTarget, Gia_Man_t * pRef, int nMillis );
extern int           Acec_MulCheckLocal( Gia_Man_t * p, const int * pPairs, int nLits, const char * pCut, int nCut, int nMillis );
extern Gia_Man_t *   Acec_MulRepair( Gia_Man_t * pGraph, Vec_Int_t * vChecks, Vec_Int_t * vBits, int nOriginal, int iFinal, const int * pFrontier, int nFrontier, word * pPatterns, int * pPending, int * pRefine, int fVerbose, const int * pTarget, int * pBounds );

/*=== acecMulWeight.cpp ================================================*/
extern Acec_MulAttempt_t Acec_MulWeighted( Gia_Man_t * pTarget, int Step, int Axis, int fVerbose );

ABC_NAMESPACE_HEADER_END



#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

