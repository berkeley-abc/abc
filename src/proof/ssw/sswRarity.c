/**CFile****************************************************************

  FileName    [sswRarity.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Inductive prover with constraints.]

  Synopsis    [Rarity-driven refinement of equivalence classes.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - September 1, 2008.]

  Revision    [$Id: sswRarity.c,v 1.00 2008/09/01 00:00:00 alanmi Exp $]

***********************************************************************/

#include "sswInt.h"
#include "aig/gia/giaAig.h"
#include "base/main/main.h"
#include "sat/bmc/bmc.h"
#include <limits.h>

ABC_NAMESPACE_IMPL_START


////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Ssw_RarMan_t_ Ssw_RarMan_t;
struct Ssw_RarMan_t_
{
    // parameters
    Ssw_RarPars_t* pPars;
    int            nGroups;      // the number of flop groups
    int            nBinShift;    // allocated counter entries per group
    int            nWordsReg;    // the number of words in the registers
    // internal data
    Aig_Man_t *    pAig;         // AIG with equivalence classes
    Ssw_Cla_t *    ppClasses;    // equivalence classes
    Vec_Int_t *    vInits;       // initial state
    // simulation data
    word *         pObjData;     // simulation info for each obj
    word *         pPatData;     // pattern data for each reg
    // candidates to update
    Vec_Ptr_t *    vUpdConst;    // constant 1 candidates
    Vec_Ptr_t *    vUpdClass;    // class representatives
    // rarity data
    int *          pRarity;      // occur counts for patterns in groups
    double *       pPatCosts;    // pattern costs
    // best patterns
    Vec_Int_t *    vPatBests;    // best patterns
    int            iFailPo;      // failed primary output
    int            iFailPat;     // failed pattern
    int            fPrivateRandom;
    unsigned       Random[2];
    // counter-examples
    Vec_Ptr_t *    vCexes;
};


static inline int  Ssw_RarGetBinPat( Ssw_RarMan_t * p, int iBin, int iPat )
{
    assert( iBin >= 0 && iBin < Aig_ManRegNum(p->pAig) / p->pPars->nBinSize );
    assert( iPat >= 0 && iPat < (1 << p->nBinShift) );
    return p->pRarity[iBin * (1 << p->nBinShift) + iPat];
}
static inline void Ssw_RarSetBinPat( Ssw_RarMan_t * p, int iBin, int iPat, int Value )
{
    assert( iBin >= 0 && iBin < Aig_ManRegNum(p->pAig) / p->pPars->nBinSize );
    assert( iPat >= 0 && iPat < (1 << p->nBinShift) );
    p->pRarity[iBin * (1 << p->nBinShift) + iPat] = Value;
}
static inline void Ssw_RarAddToBinPat( Ssw_RarMan_t * p, int iBin, int iPat )
{
    assert( iBin >= 0 && iBin < Aig_ManRegNum(p->pAig) / p->pPars->nBinSize );
    assert( iPat >= 0 && iPat < (1 << p->nBinShift) );
    if ( !p->fPrivateRandom || p->pRarity[iBin * (1 << p->nBinShift) + iPat] < INT_MAX )
        p->pRarity[iBin * (1 << p->nBinShift) + iPat]++;
}

static inline int    Ssw_RarBitWordNum( int nBits )             { return (nBits>>6) + ((nBits&63) > 0);  }

static inline word * Ssw_RarObjSim( Ssw_RarMan_t * p, int Id )  { assert( Id < Aig_ManObjNumMax(p->pAig) ); return p->pObjData + p->pPars->nWords * Id;    }
static inline word * Ssw_RarPatSim( Ssw_RarMan_t * p, int Id )  { assert( Id < 64 * p->pPars->nWords );     return p->pPatData + p->nWordsReg * Id;        }


////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    []

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarSetDefaultParams( Ssw_RarPars_t * p )
{
    memset( p, 0, sizeof(Ssw_RarPars_t) );
    p->nFrames       =  20;
    p->nWords        =  50;
    p->nBinSize      =   8;
    p->nRounds       =   0;
    p->nRestart      =   0;
    p->nRandSeed     =   0;
    p->TimeOut       =   0;
    p->TimeOutGap    =   0;
    p->fSolveAll     =   0;
    p->fDropSatOuts  =   0;
    p->fSetLastState =   0;
    p->fVerbose      =   0;
    p->fNotVerbose   =   0;
    p->pFuncProgress =   NULL;
    p->pProgress     =   NULL;
}

/**Function*************************************************************

  Synopsis    [Prepares random number generator.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarManPrepareRandom( int nRandSeed )
{
    int i;
    Aig_ManRandom( 1 );
    for ( i = 0; i < nRandSeed; i++ )
        Aig_ManRandom( 0 );
}

/**Function*************************************************************

  Synopsis    [Advances a manager's private rarity random stream.]

  Description []

  SideEffects [Updates two manager-owned state words.]

  SeeAlso     [Ssw_RarPrivateReset]

***********************************************************************/
static unsigned Ssw_RarPrivateRandom( Ssw_RarMan_t * p )
{
    p->Random[0] = 36969u * (p->Random[0] & 65535u) + (p->Random[0] >> 16);
    p->Random[1] = 18000u * (p->Random[1] & 65535u) + (p->Random[1] >> 16);
    return (p->Random[0] << 16) + p->Random[1];
}

/**Function*************************************************************

  Synopsis    [Restores the legacy stream for a given seed.]

  Description []

  SideEffects [Initializes only the manager's random state.]

  SeeAlso     [Ssw_RarManPrepareRandom]

***********************************************************************/
static void Ssw_RarPrivateReset( Ssw_RarMan_t * p, int Seed )
{
    int i;
    p->Random[0] = 3716960521u;
    p->Random[1] = 2174103536u;
    Ssw_RarPrivateRandom( p );
    for ( i = 0; i < Seed; i++ ) Ssw_RarPrivateRandom( p );
}

/**Function*************************************************************

  Synopsis    [Assigns the legacy input patterns using a private stream.]

  Description []

  SideEffects [Updates the input simulation words and manager random state.]

  SeeAlso     [Ssw_RarManAssingRandomPis]

***********************************************************************/
static void Ssw_RarPrivateAssign( Ssw_RarMan_t * p )
{
    Aig_Obj_t * pObj;
    word * pSim;
    int i, w;
    Saig_ManForEachPi( p->pAig, pObj, i )
    {
        pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
        for ( w = 0; w < p->pPars->nWords; w++ )
        {
            pSim[w] = Ssw_RarPrivateRandom( p );
            pSim[w] |= (word)Ssw_RarPrivateRandom(p) << 32;
        }
        pSim[0] = (pSim[0] << 4) | ((i & 1) ? 0xA : 0xC);
    }
}

/**Function*************************************************************

  Synopsis    [Initializes random primary inputs.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarManAssingRandomPis( Ssw_RarMan_t * p )
{
    word * pSim;
    Aig_Obj_t * pObj;
    int w, i;
    if ( p->fPrivateRandom ) { Ssw_RarPrivateAssign(p); return; }
    Saig_ManForEachPi( p->pAig, pObj, i )
    {
        pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
        for ( w = 0; w < p->pPars->nWords; w++ )
            pSim[w] = Aig_ManRandom64(0);
//        pSim[0] <<= 1;
//        pSim[0] = (pSim[0] << 2) | 2;
        pSim[0] = (pSim[0] << 4) | ((i & 1) ? 0xA : 0xC);
    }
}

/**Function*************************************************************

  Synopsis    [Derives the counter-example.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Cex_t * Ssw_RarDeriveCex( Ssw_RarMan_t * p, int iFrame, int iPo, int iPatFinal, int fVerbose )
{
    Abc_Cex_t * pCex;
    Aig_Obj_t * pObj;
    Vec_Int_t * vTrace;
    word * pSim;
    int i, r, f, iBit, iPatThis;
    // compute the pattern sequence
    iPatThis = iPatFinal;
    vTrace = Vec_IntStartFull( iFrame / p->pPars->nFrames + 1 );
    Vec_IntWriteEntry( vTrace, iFrame / p->pPars->nFrames, iPatThis );
    for ( r = iFrame / p->pPars->nFrames - 1; r >= 0; r-- )
    {
        iPatThis = Vec_IntEntry( p->vPatBests, r * p->pPars->nWords + iPatThis / 64 );
        Vec_IntWriteEntry( vTrace, r, iPatThis );
    }
    // create counter-example
    pCex = Abc_CexAlloc( Aig_ManRegNum(p->pAig), Saig_ManPiNum(p->pAig), iFrame+1 );
    pCex->iFrame = iFrame;
    pCex->iPo = iPo;
    // insert the bits
    iBit = Aig_ManRegNum(p->pAig);
    for ( f = 0; f <= iFrame; f++ )
    {
        Ssw_RarManAssingRandomPis( p );
        iPatThis = Vec_IntEntry( vTrace, f / p->pPars->nFrames );
        Saig_ManForEachPi( p->pAig, pObj, i )
        {
            pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
            if ( Abc_InfoHasBit( (unsigned *)pSim, iPatThis ) )
                Abc_InfoSetBit( pCex->pData, iBit );
            iBit++;
        }
    }
    Vec_IntFree( vTrace );
    assert( iBit == pCex->nBits );
    // The private search returns a candidate for its caller to replay.
    if ( !p->fPrivateRandom && !Saig_ManVerifyCex(p->pAig, pCex) )
    {
        Abc_Print( 1, "Ssw_RarDeriveCex(): Counter-example is invalid.\n" );
//        Abc_CexFree( pCex );
//        pCex = NULL;
    }
    else
    {
//      Abc_Print( 1, "Counter-example verification is successful.\n" );
    }
    return pCex;
}


/**Function*************************************************************

  Synopsis    [Transposing 32-bit matrix.]

  Description [Borrowed from "Hacker's Delight", by Henry Warren.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void transpose32( unsigned A[32] )
{
    int j, k;
    unsigned t, m = 0x0000FFFF;
    for ( j = 16; j != 0; j = j >> 1, m = m ^ (m << j) )
    {
        for ( k = 0; k < 32; k = (k + j + 1) & ~j )
        {
            t = (A[k] ^ (A[k+j] >> j)) & m;
            A[k] = A[k] ^ t;
            A[k+j] = A[k+j] ^ (t << j);
        }
    }
}

/**Function*************************************************************

  Synopsis    [Transposing 64-bit matrix.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void transpose64( word A[64] )
{
    int j, k;
    word t, m = 0x00000000FFFFFFFF;
    for ( j = 32; j != 0; j = j >> 1, m = m ^ (m << j) )
    {
        for ( k = 0; k < 64; k = (k + j + 1) & ~j )
        {
            t = (A[k] ^ (A[k+j] >> j)) & m;
            A[k] = A[k] ^ t;
            A[k+j] = A[k+j] ^ (t << j);
        }
    }
}

/**Function*************************************************************

  Synopsis    [Transposing 64-bit matrix.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void transpose64Simple( word A[64], word B[64] )
{
    int i, k;
    for ( i = 0; i < 64; i++ )
        B[i] = 0;
    for ( i = 0; i < 64; i++ )
    for ( k = 0; k < 64; k++ )
        if ( (A[i] >> k) & 1 )
            B[k] |= ((word)1 << (63-i));
}

/**Function*************************************************************

  Synopsis    [Testing the transposing code.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void TransposeTest()
{
    word M[64], N[64];
    int i;
    abctime clk;
    Aig_ManRandom64( 1 );
//    for ( i = 0; i < 64; i++ )
//        M[i] = Aig_ManRandom64( 0 );
    for ( i = 0; i < 64; i++ )
        M[i] = i? (word)0 : ~(word)0;
//    for ( i = 0; i < 64; i++ )
//        Extra_PrintBinary( stdout, (unsigned *)&M[i], 64 ), Abc_Print( 1, "\n" );

    clk = Abc_Clock();
    for ( i = 0; i < 100001; i++ )
        transpose64Simple( M, N );
    Abc_PrintTime( 1, "Time", Abc_Clock() - clk );

    clk = Abc_Clock();
    for ( i = 0; i < 100001; i++ )
        transpose64( M );
    Abc_PrintTime( 1, "Time", Abc_Clock() - clk );

    for ( i = 0; i < 64; i++ )
        if ( M[i] != N[i] )
            Abc_Print( 1, "Mismatch\n" );
/*
    Abc_Print( 1, "\n" );
    for ( i = 0; i < 64; i++ )
        Extra_PrintBinary( stdout, (unsigned *)&M[i], 64 ), Abc_Print( 1, "\n" );
    Abc_Print( 1, "\n" );
    for ( i = 0; i < 64; i++ )
        Extra_PrintBinary( stdout, (unsigned *)&N[i], 64 ), Abc_Print( 1, "\n" );
*/
}

/**Function*************************************************************

  Synopsis    [Transposing pObjData[ nRegs x nWords ] -> pPatData[ nWords x nRegs ].]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarTranspose( Ssw_RarMan_t * p )
{
    Aig_Obj_t * pObj;
    word M[64];
    int w, r, i;
    for ( w = 0; w < p->pPars->nWords; w++ )
    for ( r = 0; r < p->nWordsReg; r++ )
    {
        // save input
        for ( i = 0; i < 64; i++ )
        {
            if ( r*64 + 63-i < Aig_ManRegNum(p->pAig) )
            {
                pObj = Saig_ManLi( p->pAig, r*64 + 63-i );
                M[i] = Ssw_RarObjSim( p, Aig_ObjId(pObj) )[w];
            }
            else
                M[i] = 0;
        }
        // transpose
        transpose64( M );
        // save output
        for ( i = 0; i < 64; i++ )
            Ssw_RarPatSim( p, w*64 + 63-i )[r] = M[i];
    }
/*
    Saig_ManForEachLi( p->pAig, pObj, i )
    {
        word * pBitData = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
        Extra_PrintBinary( stdout, (unsigned *)pBitData, 64*p->pPars->nWords ); Abc_Print( 1, "\n" );
    }
    Abc_Print( 1, "\n" );
    for ( i = 0; i < p->pPars->nWords*64; i++ )
    {
        word * pBitData = Ssw_RarPatSim( p, i );
        Extra_PrintBinary( stdout, (unsigned *)pBitData, Aig_ManRegNum(p->pAig) ); Abc_Print( 1, "\n" );
    }
    Abc_Print( 1, "\n" );
*/
}




/**Function*************************************************************

  Synopsis    [Sets random inputs and specialied flop outputs.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarManInitialize( Ssw_RarMan_t * p, Vec_Int_t * vInit )
{
    Aig_Obj_t * pObj, * pObjLi;
    word * pSim, * pSimLi;
    int w, i;
    // constant
    pObj = Aig_ManConst1( p->pAig );
    pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
    for ( w = 0; w < p->pPars->nWords; w++ )
        pSim[w] = ~(word)0;
    // primary inputs
    Ssw_RarManAssingRandomPis( p );
    // flop outputs
    if ( vInit )
    {
        assert( Vec_IntSize(vInit) == Saig_ManRegNum(p->pAig) * p->pPars->nWords );
        Saig_ManForEachLo( p->pAig, pObj, i )
        {
            pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
            for ( w = 0; w < p->pPars->nWords; w++ )
                pSim[w] = Vec_IntEntry(vInit, w * Saig_ManRegNum(p->pAig) + i) ? ~(word)0 : (word)0;
        }
    }
    else
    {
        Saig_ManForEachLiLo( p->pAig, pObjLi, pObj, i )
        {
            pSimLi = Ssw_RarObjSim( p, Aig_ObjId(pObjLi) );
            pSim   = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
            for ( w = 0; w < p->pPars->nWords; w++ )
                pSim[w] = pSimLi[w];
        }
    }
}

/**Function*************************************************************

  Synopsis    [Returns 1 if simulation info is composed of all zeros.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarManPoIsConst0( void * pMan, Aig_Obj_t * pObj )
{
    Ssw_RarMan_t * p = (Ssw_RarMan_t *)pMan;
    word * pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
    int w;
    for ( w = 0; w < p->pPars->nWords; w++ )
        if ( pSim[w] )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Returns 1 if simulation info is composed of all zeros.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarManObjIsConst( void * pMan, Aig_Obj_t * pObj )
{
    Ssw_RarMan_t * p = (Ssw_RarMan_t *)pMan;
    word * pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
    word Flip = pObj->fPhase ? ~(word)0 : 0;
    int w;
    for ( w = 0; w < p->pPars->nWords; w++ )
        if ( pSim[w] ^ Flip )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Returns 1 if simulation infos are equal.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarManObjsAreEqual( void * pMan, Aig_Obj_t * pObj0, Aig_Obj_t * pObj1 )
{
    Ssw_RarMan_t * p = (Ssw_RarMan_t *)pMan;
    word * pSim0 = Ssw_RarObjSim( p, pObj0->Id );
    word * pSim1 = Ssw_RarObjSim( p, pObj1->Id );
    word Flip = (pObj0->fPhase != pObj1->fPhase) ? ~(word)0 : 0;
    int w;
    for ( w = 0; w < p->pPars->nWords; w++ )
        if ( pSim0[w] ^ pSim1[w] ^ Flip )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Computes hash value of the node using its simulation info.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
unsigned Ssw_RarManObjHashWord( void * pMan, Aig_Obj_t * pObj )
{
    Ssw_RarMan_t * p = (Ssw_RarMan_t *)pMan;
    static int s_SPrimes[128] = {
        1009, 1049, 1093, 1151, 1201, 1249, 1297, 1361, 1427, 1459,
        1499, 1559, 1607, 1657, 1709, 1759, 1823, 1877, 1933, 1997,
        2039, 2089, 2141, 2213, 2269, 2311, 2371, 2411, 2467, 2543,
        2609, 2663, 2699, 2741, 2797, 2851, 2909, 2969, 3037, 3089,
        3169, 3221, 3299, 3331, 3389, 3461, 3517, 3557, 3613, 3671,
        3719, 3779, 3847, 3907, 3943, 4013, 4073, 4129, 4201, 4243,
        4289, 4363, 4441, 4493, 4549, 4621, 4663, 4729, 4793, 4871,
        4933, 4973, 5021, 5087, 5153, 5227, 5281, 5351, 5417, 5471,
        5519, 5573, 5651, 5693, 5749, 5821, 5861, 5923, 6011, 6073,
        6131, 6199, 6257, 6301, 6353, 6397, 6481, 6563, 6619, 6689,
        6737, 6803, 6863, 6917, 6977, 7027, 7109, 7187, 7237, 7309,
        7393, 7477, 7523, 7561, 7607, 7681, 7727, 7817, 7877, 7933,
        8011, 8039, 8059, 8081, 8093, 8111, 8123, 8147
    };
    unsigned * pSims;
    unsigned uHash;
    int i;
    uHash = 0;
    pSims = (unsigned *)Ssw_RarObjSim( p, pObj->Id );
    for ( i = 0; i < 2 * p->pPars->nWords; i++ )
        uHash ^= pSims[i] * s_SPrimes[i & 0x7F];
    return uHash;
}

/**Function*************************************************************

  Synopsis    [Returns 1 if simulation info is composed of all zeros.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarManObjWhichOne( Ssw_RarMan_t * p, Aig_Obj_t * pObj )
{
    word * pSim = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
    word Flip = 0;//pObj->fPhase ? ~(word)0 : 0; // bug fix!
    int w, i;
    for ( w = 0; w < p->pPars->nWords; w++ )
        if ( pSim[w] ^ Flip )
        {
            for ( i = 0; i < 64; i++ )
                if ( ((pSim[w] ^ Flip) >> i) & 1 )
                    break;
            assert( i < 64 );
            return w * 64 + i;
        }
    return -1;
}

/**Function*************************************************************

  Synopsis    [Check if any of the POs becomes non-constant.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarManCheckNonConstOutputs( Ssw_RarMan_t * p, int iFrame, abctime Time )
{
    Aig_Obj_t * pObj;
    int i;
    p->iFailPo  = -1;
    p->iFailPat = -1;
    Saig_ManForEachPo( p->pAig, pObj, i )
    {
        if ( p->pAig->nConstrs && i >= Saig_ManPoNum(p->pAig) - p->pAig->nConstrs )
            break;
        if ( p->vCexes && Vec_PtrEntry(p->vCexes, i) )
            continue;
        if ( Ssw_RarManPoIsConst0(p, pObj) )
            continue;
        p->iFailPo  = i;
        p->iFailPat = Ssw_RarManObjWhichOne( p, pObj );
        if ( !p->pPars->fSolveAll )
            break;
        // remember the one solved
        p->pPars->nSolved++;
        if ( p->vCexes == NULL )
            p->vCexes = Vec_PtrStart( Saig_ManPoNum(p->pAig) );
        assert( Vec_PtrEntry(p->vCexes, i) == NULL );
        Vec_PtrWriteEntry( p->vCexes, i, (void *)(ABC_PTRINT_T)1 );
        if ( p->pPars->pFuncOnFail && p->pPars->pFuncOnFail(i, NULL) )
            return 2; // quitting due to callback
        // print final report
        if ( !p->pPars->fNotVerbose )
        {
            int nOutDigits = Abc_Base10Log( Saig_ManPoNum(p->pAig) );
            Abc_Print( 1, "Output %*d was asserted in frame %4d (solved %*d out of %*d outputs).  ", 
                nOutDigits, p->iFailPo, iFrame, 
                nOutDigits, p->pPars->nSolved, 
                nOutDigits, Saig_ManPoNum(p->pAig) );
            Abc_PrintTime( 1, "Time", Time );
        }
    }
    if ( p->iFailPo >= 0 ) // found CEX
        return 1;
    else
        return 0;
}

/**Function*************************************************************

  Synopsis    [Performs one round of simulation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Ssw_RarManSimulate( Ssw_RarMan_t * p, Vec_Int_t * vInit, int fUpdate, int fFirst )
{
    Aig_Obj_t * pObj, * pRepr;
    word * pSim, * pSim0, * pSim1;
    word Flip, Flip0, Flip1;
    int w, i;
    // initialize
    Ssw_RarManInitialize( p, vInit );
    Vec_PtrClear( p->vUpdConst );
    Vec_PtrClear( p->vUpdClass );
    Aig_ManIncrementTravId( p->pAig );
    // check comb inputs
    if ( fUpdate )
    Aig_ManForEachCi( p->pAig, pObj, i )
    {
        pRepr = Aig_ObjRepr(p->pAig, pObj);
        if ( pRepr == NULL || Aig_ObjIsTravIdCurrent( p->pAig, pRepr ) )
            continue;
        if ( Ssw_RarManObjsAreEqual( p, pObj, pRepr ) )
            continue;
        // save for update
        if ( pRepr == Aig_ManConst1(p->pAig) )
            Vec_PtrPush( p->vUpdConst, pObj );
        else
        {
            Vec_PtrPush( p->vUpdClass, pRepr );
            Aig_ObjSetTravIdCurrent( p->pAig, pRepr );
        }
    }
    // simulate
    Aig_ManForEachNode( p->pAig, pObj, i )
    {
        pSim  = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
        pSim0 = Ssw_RarObjSim( p, Aig_ObjFaninId0(pObj) );
        pSim1 = Ssw_RarObjSim( p, Aig_ObjFaninId1(pObj) );
        Flip0 = Aig_ObjFaninC0(pObj) ? ~(word)0 : 0;
        Flip1 = Aig_ObjFaninC1(pObj) ? ~(word)0 : 0;
        for ( w = 0; w < p->pPars->nWords; w++ )
            pSim[w] = (Flip0 ^ pSim0[w]) & (Flip1 ^ pSim1[w]);


        if ( !fUpdate )
            continue;
        // check classes
        pRepr = Aig_ObjRepr(p->pAig, pObj);
        if ( pRepr == NULL || Aig_ObjIsTravIdCurrent( p->pAig, pRepr ) )
            continue;
        if ( Ssw_RarManObjsAreEqual( p, pObj, pRepr ) )
            continue;
        // save for update
        if ( pRepr == Aig_ManConst1(p->pAig) )
            Vec_PtrPush( p->vUpdConst, pObj );
        else
        {
            Vec_PtrPush( p->vUpdClass, pRepr );
            Aig_ObjSetTravIdCurrent( p->pAig, pRepr );
        }
    }
    // transfer to POs
    Aig_ManForEachCo( p->pAig, pObj, i )
    {
        pSim  = Ssw_RarObjSim( p, Aig_ObjId(pObj) );
        pSim0 = Ssw_RarObjSim( p, Aig_ObjFaninId0(pObj) );
        Flip  = Aig_ObjFaninC0(pObj) ? ~(word)0 : 0;
        for ( w = 0; w < p->pPars->nWords; w++ )
            pSim[w] = Flip ^ pSim0[w];
    }
    // refine classes
    if ( fUpdate )
    {
        if ( fFirst )
        {
            Vec_Ptr_t * vCands = Vec_PtrAlloc( 1000 );
            Aig_ManForEachObj( p->pAig, pObj, i )
                if ( Ssw_ObjIsConst1Cand( p->pAig, pObj ) )
                    Vec_PtrPush( vCands, pObj );
            assert( Vec_PtrSize(vCands) == Ssw_ClassesCand1Num(p->ppClasses) );
            Ssw_ClassesPrepareRehash( p->ppClasses, vCands, 0 );
            Vec_PtrFree( vCands );
        }
        else
        {
            Ssw_ClassesRefineConst1Group( p->ppClasses, p->vUpdConst, 1 );
            Ssw_ClassesRefineGroup( p->ppClasses, p->vUpdClass, 1 );
        }
    }
}


/**Function*************************************************************

  Synopsis    []

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Ssw_RarMan_t * Ssw_RarManStart( Aig_Man_t * pAig, Ssw_RarPars_t * pPars, int fPrivate )
{
    Ssw_RarMan_t * p;
//    if ( Aig_ManRegNum(pAig) < nBinSize || nBinSize <= 0 )
//        return NULL;
    p = ABC_CALLOC( Ssw_RarMan_t, 1 );
    p->pAig      = pAig;
    p->pPars     = pPars;
    p->nGroups   = Aig_ManRegNum(pAig) / pPars->nBinSize;
    p->nBinShift = fPrivate ? 8 : pPars->nBinSize;
    p->fPrivateRandom = fPrivate;
    p->pRarity   = ABC_CALLOC( int, (1 << p->nBinShift) * p->nGroups );
    p->pPatCosts = ABC_CALLOC( double, p->pPars->nWords * 64 );
    p->nWordsReg = Ssw_RarBitWordNum( Aig_ManRegNum(pAig) );
    p->pObjData  = ABC_ALLOC( word, Aig_ManObjNumMax(pAig) * p->pPars->nWords );
    p->pPatData  = ABC_ALLOC( word, 64 * p->pPars->nWords * p->nWordsReg );
    p->vUpdConst = Vec_PtrAlloc( 100 );
    p->vUpdClass = Vec_PtrAlloc( 100 );
    p->vPatBests = Vec_IntAlloc( 100 );
    return p;
}

/**Function*************************************************************

  Synopsis    []

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Ssw_RarManStop( Ssw_RarMan_t * p )
{
//    Vec_PtrFreeP( &p->vCexes );
    if ( p->vCexes )
    {
        assert( p->pAig->vSeqModelVec == NULL );
        p->pAig->vSeqModelVec = p->vCexes;
        p->vCexes = NULL;
    }
    if ( p->ppClasses ) Ssw_ClassesStop( p->ppClasses );
    Vec_IntFreeP( &p->vInits );
    Vec_IntFreeP( &p->vPatBests );
    Vec_PtrFreeP( &p->vUpdConst );
    Vec_PtrFreeP( &p->vUpdClass );
    ABC_FREE( p->pObjData );
    ABC_FREE( p->pPatData );
    ABC_FREE( p->pPatCosts );
    ABC_FREE( p->pRarity );
    ABC_FREE( p );
}

/**Function*************************************************************

  Synopsis    [Select best patterns.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Ssw_RarTransferPatterns( Ssw_RarMan_t * p, Vec_Int_t * vInits )
{
//    Aig_Obj_t * pObj;
    unsigned char * pData;
    unsigned * pPattern;
    int i, k, Value;

    // more data from regs to pats
    Ssw_RarTranspose( p );

    // update counters
    for ( k = 0; k < p->pPars->nWords * 64; k++ )
    {
        pData = (unsigned char *)Ssw_RarPatSim( p, k );
        for ( i = 0; i < p->nGroups; i++ )
            Ssw_RarAddToBinPat( p, i, pData[i] );
    }

    // for each pattern
    for ( k = 0; k < p->pPars->nWords * 64; k++ )
    {
        pData = (unsigned char *)Ssw_RarPatSim( p, k );
        // find the cost of its values
        p->pPatCosts[k] = 0.0;
        for ( i = 0; i < p->nGroups; i++ )
        {
            Value = Ssw_RarGetBinPat( p, i, pData[i] );
            assert( Value > 0 );
            p->pPatCosts[k] += p->fPrivateRandom ? 1.0/((double)Value * Value) : 1.0/(Value*Value);
        }
        // print the result
//Abc_Print( 1, "%3d : %9.6f\n", k, p->pPatCosts[k] );
    }

    // choose as many as there are words
    Vec_IntClear( vInits );
    for ( i = 0; i < p->pPars->nWords; i++ )
    {
        // select the best
        int iPatBest = -1;
        double iCostBest = -ABC_INFINITY;
        for ( k = 0; k < p->pPars->nWords * 64; k++ )
            if ( iCostBest < p->pPatCosts[k] )
            {
                iCostBest = p->pPatCosts[k];
                iPatBest  = k;
            }
        // remove from costs
        assert( iPatBest >= 0 );
        p->pPatCosts[iPatBest] = -ABC_INFINITY;
        // set the flops
        pPattern = (unsigned *)Ssw_RarPatSim( p, iPatBest );
        for ( k = 0; k < Aig_ManRegNum(p->pAig); k++ )
            Vec_IntPush( vInits, Abc_InfoHasBit(pPattern, k) );
//Abc_Print( 1, "Best pattern %5d\n", iPatBest );
        Vec_IntPush( p->vPatBests, iPatBest );
    }
    assert( Vec_IntSize(vInits) == Aig_ManRegNum(p->pAig) * p->pPars->nWords );
}


/**Function*************************************************************

  Synopsis    [Performs fraiging for one node.]

  Description [Returns the fraiged node.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static Vec_Int_t * Ssw_RarFindStartingState( Aig_Man_t * pAig, Abc_Cex_t * pCex )
{
    Vec_Int_t * vInit;
    Aig_Obj_t * pObj, * pObjLi;
    int f, i, iBit;
    // assign register outputs
    Saig_ManForEachLi( pAig, pObj, i )
        pObj->fMarkB = Abc_InfoHasBit( pCex->pData, i );
    // simulate the timeframes
    iBit = pCex->nRegs;
    for ( f = 0; f <= pCex->iFrame; f++ )
    {
        // set the PI simulation information
        Aig_ManConst1(pAig)->fMarkB = 1;
        Saig_ManForEachPi( pAig, pObj, i )
            pObj->fMarkB = Abc_InfoHasBit( pCex->pData, iBit++ );
        Saig_ManForEachLiLo( pAig, pObjLi, pObj, i )
            pObj->fMarkB = pObjLi->fMarkB;
        // simulate internal nodes
        Aig_ManForEachNode( pAig, pObj, i )
            pObj->fMarkB = ( Aig_ObjFanin0(pObj)->fMarkB ^ Aig_ObjFaninC0(pObj) )
                         & ( Aig_ObjFanin1(pObj)->fMarkB ^ Aig_ObjFaninC1(pObj) );
        // assign the COs
        Aig_ManForEachCo( pAig, pObj, i )
            pObj->fMarkB = ( Aig_ObjFanin0(pObj)->fMarkB ^ Aig_ObjFaninC0(pObj) );
    }
    assert( iBit == pCex->nBits );
    // check that the output failed as expected -- cannot check because it is not an SRM!
//    pObj = Aig_ManCo( pAig, pCex->iPo );
//    if ( pObj->fMarkB != 1 )
//        Abc_Print( 1, "The counter-example does not refine the output.\n" );
    // record the new pattern
    vInit = Vec_IntAlloc( Saig_ManRegNum(pAig) );
    Saig_ManForEachLo( pAig, pObj, i )
    {
//Abc_Print( 1, "%d", pObj->fMarkB );
        Vec_IntPush( vInit, pObj->fMarkB );
    }
//Abc_Print( 1, "\n" );
    Aig_ManCleanMarkB( pAig );
    return vInit;
}


/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarCheckTrivial( Aig_Man_t * pAig, int fVerbose )
{
    Aig_Obj_t * pObj;
    int i;
    Saig_ManForEachPo( pAig, pObj, i )
    {
        if ( pAig->nConstrs && i >= Saig_ManPoNum(pAig) - pAig->nConstrs )
            return 0;
        if ( pObj->fPhase )
        {
            ABC_FREE( pAig->pSeqModel );
            pAig->pSeqModel = Abc_CexAlloc( Aig_ManRegNum(pAig), Saig_ManPiNum(pAig), 1 );
            pAig->pSeqModel->iPo = i;
            if ( fVerbose )
                Abc_Print( 1, "Output %d is trivally SAT in frame 0. \n", i );
            return 1;
        }
    }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Perform sequential simulation.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarSimulate( Aig_Man_t * pAig, Ssw_RarPars_t * pPars )
{
    int fTryBmc = 0;
    int fMiter = 1;
    Ssw_RarMan_t * p;
    int r, f = -1;
    abctime clkTotal = Abc_Clock();
    abctime nTimeToStop = pPars->TimeOut ? pPars->TimeOut * CLOCKS_PER_SEC + Abc_Clock(): 0;
    abctime timeLastSolved = 0;
    int nNumRestart = 0;
    int nSavedSeed = pPars->nRandSeed;
    int RetValue = -1;
    int iFrameFail = -1;
    assert( Aig_ManRegNum(pAig) > 0 );
    assert( Aig_ManConstrNum(pAig) == 0 );
    ABC_FREE( pAig->pSeqModel );
    // consider the case of empty AIG
//    if ( Aig_ManNodeNum(pAig) == 0 )
//        return -1;
    // check trivially SAT miters
//    if ( fMiter && Ssw_RarCheckTrivial( pAig, fVerbose ) )
//        return 0;
    if ( pPars->fVerbose )
        Abc_Print( 1, "Rarity simulation with %d words, %d frames, %d rounds, %d restart, %d seed, and %d sec timeout.\n",
            pPars->nWords, pPars->nFrames, pPars->nRounds, pPars->nRestart, pPars->nRandSeed, pPars->TimeOut );
    // reset random numbers
    Ssw_RarManPrepareRandom( nSavedSeed );

    // create manager
    p = Ssw_RarManStart( pAig, pPars, 0 );
    p->vInits = Vec_IntStart( Aig_ManRegNum(pAig) * pPars->nWords );

    // perform simulation rounds
    pPars->nSolved = 0;
    timeLastSolved = Abc_Clock();
    for ( r = 0; !pPars->nRounds || (nNumRestart * pPars->nRestart + r < pPars->nRounds); r++ )
    {
        if ( pPars->pFuncProgress && pPars->pFuncProgress( pPars->pProgress, 0, (unsigned)r ) )
            goto finish;
        if ( fTryBmc )
        {
            Aig_Man_t * pNewAig = Saig_ManDupWithPhase( pAig, p->vInits );
            Saig_BmcPerform( pNewAig, 0, 100, 2000, 3, 0, 0, 1 /*fVerbose*/, 0, &iFrameFail, 0, 0 );
//            if ( pNewAig->pSeqModel != NULL )
//                Abc_Print( 1, "BMC has found a counter-example in frame %d.\n", iFrameFail );
            Aig_ManStop( pNewAig );
        }
        // simulate
        for ( f = 0; f < pPars->nFrames; f++ )
        {
            if ( pPars->pFuncProgress && pPars->pFuncProgress( pPars->pProgress, 0, (unsigned)(r * pPars->nFrames + f) ) )
                goto finish;
            Ssw_RarManSimulate( p, f ? NULL : p->vInits, 0, 0 );
            if ( fMiter )
            {
                int Status = Ssw_RarManCheckNonConstOutputs(p, r * p->pPars->nFrames + f, Abc_Clock() - clkTotal);
                if ( Status == 2 )
                {
                    Abc_Print( 1, "Quitting due to callback on fail.\n" );
                    goto finish;
                }
                if ( Status == 1 ) // found CEX
                {
                    RetValue = 0;
                    if ( !pPars->fSolveAll )
                    {
                        if ( pPars->fVerbose ) Abc_Print( 1, "\n" );
        //                Abc_Print( 1, "Simulation asserted a PO in frame f: %d <= f < %d.\n", r * nFrames, (r+1) * nFrames );
                        Ssw_RarManPrepareRandom( nSavedSeed );
                        if ( pPars->fVerbose )
                            Abc_Print( 1, "Simulated %d frames for %d rounds with %d restarts.\n", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart );
                        pAig->pSeqModel = Ssw_RarDeriveCex( p, r * p->pPars->nFrames + f, p->iFailPo, p->iFailPat, pPars->fVerbose );
                        // print final report
                        if ( !pPars->fSilent ) {
                            Abc_Print( 1, "Output %d of miter \"%s\" was asserted in frame %d.  ", pAig->pSeqModel->iPo, pAig->pName, pAig->pSeqModel->iFrame );
                            Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
                        }
                        goto finish;
                    }
                    timeLastSolved = Abc_Clock();
                }
                // else - did not find a counter example
            }
            // check timeout
            if ( pPars->TimeOut && Abc_Clock() > nTimeToStop )
            {
                if ( !pPars->fSilent )
                {
                if ( pPars->fVerbose && !pPars->fSolveAll ) Abc_Print( 1, "\n" );
                Abc_Print( 1, "Simulated %d frames for %d rounds with %d restarts and solved %d outputs.  ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart, pPars->nSolved );
                Abc_Print( 1, "Reached timeout (%d sec).\n",  pPars->TimeOut );
                }
                goto finish;
            }
            if ( pPars->TimeOutGap && timeLastSolved && Abc_Clock() > timeLastSolved + pPars->TimeOutGap * CLOCKS_PER_SEC )
            {
                if ( !pPars->fSilent )
                {
                if ( pPars->fVerbose && !pPars->fSolveAll ) Abc_Print( 1, "\n" );
                Abc_Print( 1, "Simulated %d frames for %d rounds with %d restarts and solved %d outputs.  ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart, pPars->nSolved );
                Abc_Print( 1, "Reached gap timeout (%d sec).\n",  pPars->TimeOutGap );
                }
                goto finish;
            }
            // check if all outputs are solved by now
            if ( pPars->fSolveAll && p->vCexes && Vec_PtrCountZero(p->vCexes) == 0 )
                goto finish;
        }
        // get initialization patterns
        if ( pPars->nRestart && r == pPars->nRestart )
        {
            r = -1;
            nSavedSeed = (nSavedSeed + 1) % 1000;
            Ssw_RarManPrepareRandom( nSavedSeed );
            Vec_IntFill( p->vInits, Aig_ManRegNum(pAig) * pPars->nWords, 0 );
            nNumRestart++;
            Vec_IntClear( p->vPatBests );
            // clean rarity info
//            memset( p->pRarity, 0, sizeof(int) * (1 << nBinSize) * p->nGroups );
        }
        else
            Ssw_RarTransferPatterns( p, p->vInits );
        // printout
        if ( pPars->fVerbose )
        {
            if ( pPars->fSolveAll )
            {
                Abc_Print( 1, "Starts =%6d   ",  nNumRestart );
                Abc_Print( 1, "Rounds =%6d   ",  nNumRestart * pPars->nRestart + ((r==-1)?0:r) );
                Abc_Print( 1, "Frames =%6d   ", (nNumRestart * pPars->nRestart + r) * pPars->nFrames );
                Abc_Print( 1, "CEX =%6d (%6.2f %%)   ", pPars->nSolved, 100.0*pPars->nSolved/Saig_ManPoNum(p->pAig) );
                Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
            }
            else
                Abc_Print( 1, "." );
        }

    }
finish:
    if ( pPars->fSetLastState && p->vInits )
    {
        assert( Vec_IntSize(p->vInits) % Aig_ManRegNum(pAig) == 0 );
        Vec_IntShrink( p->vInits, Aig_ManRegNum(pAig) );
        pAig->pData = p->vInits;  p->vInits = NULL;
    }
    if ( pPars->nSolved )
    {
/*
        if ( !pPars->fSilent )
        {
        if ( pPars->fVerbose && !pPars->fSolveAll ) Abc_Print( 1, "\n" );
        Abc_Print( 1, "Simulation of %d frames for %d rounds with %d restarts asserted %d (out of %d) POs.    ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart, pPars->nSolved, Saig_ManPoNum(p->pAig) );
        Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
        }
*/
    }
    else if ( r == pPars->nRounds && f == pPars->nFrames )
    {
        if ( !pPars->fSilent )
        {
        if ( pPars->fVerbose ) Abc_Print( 1, "\n" );
        Abc_Print( 1, "Simulation of %d frames for %d rounds with %d restarts did not assert POs.    ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart );
        Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
        }
    }
    // cleanup
    Ssw_RarManStop( p );
    return RetValue;
}


/**Function*************************************************************

  Synopsis    [Derive random flop permutation.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Int_t * Ssw_RarRandomPermFlop( int nFlops, int nUnused )
{
    Vec_Int_t * vPerm;
    int i, k, * pArray;
    srand( 1 );
    printf( "Generating random permutation of %d flops.\n", nFlops );
    vPerm = Vec_IntStartNatural( nFlops );
    pArray = Vec_IntArray( vPerm );
    for ( i = 0; i < nFlops; i++ )
    {
        k = rand() % nFlops;
        ABC_SWAP( int, pArray[i], pArray[k] );
    }
    printf( "Randomly adding %d unused flops.\n", nUnused );
    for ( i = 0; i < nUnused; i++ )
    {
        k = rand() % Vec_IntSize(vPerm);
        Vec_IntPush( vPerm, -1 );
        pArray = Vec_IntArray( vPerm );
        ABC_SWAP( int, pArray[Vec_IntSize(vPerm)-1], pArray[k] );
    }
//    Vec_IntPrint(vPerm);
    return vPerm;
}

/**Function*************************************************************

  Synopsis    [Perform sequential simulation.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarSimulateGia( Gia_Man_t * p, Ssw_RarPars_t * pPars )
{
    Aig_Man_t * pAig;
    int RetValue;
    if ( pPars->fUseFfGrouping )
    {
        Vec_Int_t * vPerm = Ssw_RarRandomPermFlop( Gia_ManRegNum(p), 10 );
        Gia_Man_t * pTemp = Gia_ManDupPermFlopGap( p, vPerm );
        Vec_IntFree( vPerm );
        pAig = Gia_ManToAigSimple( pTemp );
        Gia_ManStop( pTemp );
    }
    else
        pAig = Gia_ManToAigSimple( p );
    RetValue = Ssw_RarSimulate( pAig, pPars );
    // save counter-example
    Abc_CexFree( p->pCexSeq );
    p->pCexSeq = pAig->pSeqModel; pAig->pSeqModel = NULL;
    Aig_ManStop( pAig );
    return RetValue;
}

/**Function*************************************************************

  Synopsis    [Prepares compact simulation instructions for a private search.]

  Description []

  SideEffects [Returns an owned vector of offsets and complemented fanins.]

  SeeAlso     [Ssw_RarSimulateFast]

***********************************************************************/
static Vec_Int_t * Ssw_RarPrepareFast( Ssw_RarMan_t * p, int * pnAndOps )
{
    Aig_Obj_t * pObj;
    Vec_Int_t * vOps = Vec_IntAlloc( 3 * Aig_ManNodeNum(p->pAig) + 2 * Aig_ManCoNum(p->pAig) );
    int i, Words = p->pPars->nWords;
    Aig_ManForEachNode( p->pAig, pObj, i )
    {
        Vec_IntPush( vOps, Aig_ObjId(pObj) * Words );
        Vec_IntPush( vOps, Abc_Var2Lit(Aig_ObjFaninId0(pObj) * Words, Aig_ObjFaninC0(pObj)) );
        Vec_IntPush( vOps, Abc_Var2Lit(Aig_ObjFaninId1(pObj) * Words, Aig_ObjFaninC1(pObj)) );
    }
    *pnAndOps = Vec_IntSize( vOps );
    Aig_ManForEachCo( p->pAig, pObj, i )
    {
        Vec_IntPush( vOps, Aig_ObjId(pObj) * Words );
        Vec_IntPush( vOps, Abc_Var2Lit(Aig_ObjFaninId0(pObj) * Words, Aig_ObjFaninC0(pObj)) );
    }
    return vOps;
}

/**Function*************************************************************

  Synopsis    [Simulates a frame using compact instructions.]

  Description [Retains initialization, random patterns and sequential state
  ordering. Private searches do not update correspondence classes.]

  SideEffects [Updates the manager's simulation words.]

  SeeAlso     [Ssw_RarManSimulate]

***********************************************************************/
static void Ssw_RarSimulateFast( Ssw_RarMan_t * p, Vec_Int_t * vInit, Vec_Int_t * vOps, int nAndOps )
{
    word * pData = p->pObjData;
    int * pOps = Vec_IntArray(vOps), * pEnd = pOps + nAndOps;
    int w, Words = p->pPars->nWords;
    Ssw_RarManInitialize( p, vInit );
    if ( Words == 1 )
    {
        for ( ; pOps < pEnd; pOps += 3 )
            pData[pOps[0]] = (pData[pOps[1] >> 1] ^ -(word)(pOps[1] & 1)) &
                            (pData[pOps[2] >> 1] ^ -(word)(pOps[2] & 1));
    }
    else
    {
        for ( ; pOps < pEnd; pOps += 3 )
        {
            word * pOut = pData + pOps[0];
            word * pIn0 = pData + (pOps[1] >> 1), * pIn1 = pData + (pOps[2] >> 1);
            word Mask0 = -(word)(pOps[1] & 1), Mask1 = -(word)(pOps[2] & 1);
            for ( w = 0; w < Words; w++ ) pOut[w] = (pIn0[w] ^ Mask0) & (pIn1[w] ^ Mask1);
        }
    }
    pEnd = Vec_IntLimit( vOps );
    for ( ; pOps < pEnd; pOps += 2 )
    {
        word * pOut = pData + pOps[0], * pIn = pData + (pOps[1] >> 1);
        word Mask = -(word)(pOps[1] & 1);
        for ( w = 0; w < Words; w++ ) pOut[w] = pIn[w] ^ Mask;
    }
}


/**Function*************************************************************

  Synopsis    [Assigns simulation slots using the last use of each gate.]

  Description [Retains the original slots for inputs and outputs.]

  SideEffects [Records the AND instruction boundary.]

  SeeAlso     [Ssw_RarSimulatePairs]

***********************************************************************/
static Vec_Int_t * Ssw_RarPrepareLive( Ssw_RarMan_t * p, int * andSize )
{
    Aig_Man_t * g=p->pAig;
    Aig_Obj_t * o;
    int id, i, a, b, n = Aig_ManObjNumMax(g), w = p->pPars->nWords;
    int * refs=ABC_CALLOC(int,n), * slots=ABC_ALLOC(int,n);
    Vec_Int_t * spare=Vec_IntAlloc(Aig_ManNodeNum(g)), * ops=Vec_IntAlloc(3*Aig_ManNodeNum(g)+2*Aig_ManCoNum(g));
    for ( i=0;i<n;i++ ) slots[i]=i;
    Aig_ManForEachNodeReverse(g,o,i)
    {
        Vec_IntPush(spare,Aig_ObjId(o)); refs[Aig_ObjFaninId0(o)]++;refs[Aig_ObjFaninId1(o)]++;
    }
    Aig_ManForEachCo(g,o,i) refs[Aig_ObjFaninId0(o)]++;
    Aig_ManForEachNode(g,o,i)
    {
        id=Aig_ObjId(o);a=Aig_ObjFaninId0(o);b=Aig_ObjFaninId1(o);
        assert(Vec_IntSize(spare)>0);
        slots[id] = Vec_IntPop(spare);
        Vec_IntPush(ops,slots[id]*w);
        Vec_IntPush(ops,Abc_Var2Lit(slots[a]*w,Aig_ObjFaninC0(o)));
        Vec_IntPush(ops,Abc_Var2Lit(slots[b]*w,Aig_ObjFaninC1(o)));
        if ( --refs[a]==0 && Aig_ObjIsNode(Aig_ManObj(g,a)) ) Vec_IntPush(spare,slots[a]);
        if ( --refs[b]==0 && Aig_ObjIsNode(Aig_ManObj(g,b)) ) Vec_IntPush(spare,slots[b]);
        if ( !refs[id] ) Vec_IntPush(spare,slots[id]);
    }
    *andSize=Vec_IntSize(ops);
    Aig_ManForEachCo(g,o,i)
    {
        Vec_IntPush(ops,w*Aig_ObjId(o));
        Vec_IntPush(ops,Abc_Var2Lit(slots[Aig_ObjFaninId0(o)]*w,Aig_ObjFaninC0(o)));
    }
    Vec_IntFree(spare);ABC_FREE(slots);ABC_FREE(refs);return ops;
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__SSE2__) || defined(__ARM_NEON))
typedef word Ssw_RarPair_t __attribute__((vector_size(16)));
#endif

/**Function*************************************************************

  Synopsis    [Simulates one frame using paired words when available.]

  Description []

  SideEffects [Writes gate and output values into the simulation buffer.]

  SeeAlso     [Ssw_RarPrepareLive]

***********************************************************************/
static void Ssw_RarSimulatePairs( Ssw_RarMan_t * p, Vec_Int_t * init, Vec_Int_t * ops, int andSize )
{
    int * ins=Vec_IntArray(ops), * end=ins+andSize, n=p->pPars->nWords, i;
    word * data=p->pObjData;
    if ( n==1 ) { Ssw_RarSimulateFast(p,init,ops,andSize);return; }
    Ssw_RarManInitialize(p,init);
    for ( ; ins<end;ins+=3 )
    {
        const word * x=data+(ins[1]>>1), * y=data+(ins[2]>>1);
        word * z=data+ins[0],ax=-(word)(ins[1]&1),by=-(word)(ins[2]&1);
        i=0;
#if (defined(__GNUC__) || defined(__clang__)) && (defined(__SSE2__) || defined(__ARM_NEON))
        {
            Ssw_RarPair_t sign0={ax,ax},sign1={by,by};
            for ( ; i+1<n;i+=2 )
            {
                Ssw_RarPair_t u,v;
                memcpy(&u,x+i,16);memcpy(&v,y+i,16);
                u=(u^sign0)&(v^sign1);memcpy(z+i,&u,16);
            }
        }
#endif
        for ( ;i<n;i++ ) z[i]=(x[i]^ax)&(y[i]^by);
    }
    end=Vec_IntLimit(ops);
    for ( ;ins<end;ins+=2 )
    {
        const word * x=data+(ins[1]>>1);
        word * z=data+ins[0],ax=-(word)(ins[1]&1);
        i=0;
#if (defined(__GNUC__) || defined(__clang__)) && (defined(__SSE2__) || defined(__ARM_NEON))
        {
            Ssw_RarPair_t sign={ax,ax};
            for ( ;i+1<n;i+=2 )
            {
                Ssw_RarPair_t u;
                memcpy(&u,x+i,16);u^=sign;memcpy(z+i,&u,16);
            }
        }
#endif
        for ( ;i<n;i++ ) z[i]=x[i]^ax;
    }
}

typedef struct Ssw_RarGate_t_ {
    int a, b, c;
} Ssw_RarGate_t;

/**Function*************************************************************

  Synopsis    [Builds instructions for AND, XOR and MUX simulation.]

  Description [Reuses gate slots after their last use.]

  SideEffects [Records the boundary between gates and output copies.]

  SeeAlso     [Ssw_RarFusedSimulate]

***********************************************************************/
static Vec_Int_t * Ssw_RarFusedPrepare( Ssw_RarMan_t * p, int * end )
{
    Aig_Man_t * g = p->pAig;
    Aig_Obj_t * o, * a, * b, * c;
    int i, j, source, n = Aig_ManObjNumMax(g), words = p->pPars->nWords;
    int * uses, * slots;
    Ssw_RarGate_t * gates;
    Vec_Int_t * spare, * ops;
    int useXor, useMux;
    uses=ABC_CALLOC(int,n); slots=ABC_ALLOC(int,n); gates=ABC_ALLOC(Ssw_RarGate_t,n);
    spare=Vec_IntAlloc(Aig_ManNodeNum(g));
    ops=Vec_IntAlloc(4*Aig_ManNodeNum(g)+2*Aig_ManCoNum(g));
    for ( i=0; i<n; i++ ) slots[i]=i;
    Aig_ManForEachCo(g,o,i) uses[Aig_ObjFaninId0(o)]++;
    Aig_ManForEachNodeReverse(g,o,i)
    {
        int id=Aig_ObjId(o);
        Vec_IntPush(spare,id);
        if ( !uses[id] ) continue;
        a=Aig_ObjChild0(o); b=Aig_ObjChild1(o); c=NULL;
        useXor=useMux=0;
        if ( Aig_ObjRefs(Aig_Regular(a))==1 || Aig_ObjRefs(Aig_Regular(b))==1 )
        {
            useXor=Aig_ObjRecognizeExor(o,&a,&b);
            if ( !useXor && Aig_ObjIsMuxType(o) )
            {
                c=Aig_ObjRecognizeMux(o,&a,&b);
                useMux=1;
            }
        }
        gates[id].a=Aig_ObjToLit(a);
        gates[id].b=Aig_ObjToLit(b);
        gates[id].c=useMux ? Aig_ObjToLit(c) : useXor ? -2 : -1;
        uses[Aig_ObjId(Aig_Regular(a))]++;
        uses[Aig_ObjId(Aig_Regular(b))]++;
        if ( c ) uses[Aig_ObjId(Aig_Regular(c))]++;
    }
    Aig_ManForEachNode(g,o,i)
    {
        int id=Aig_ObjId(o), lit[3], k;
        if ( !uses[id] ) continue;
        lit[0]=gates[id].a; lit[1]=gates[id].b; lit[2]=gates[id].c;
        slots[id]=Vec_IntPop(spare);
        Vec_IntPush(ops,slots[id]*words);
        for ( k=0; k<3; k++ )
        {
            j=lit[k];
            Vec_IntPush(ops,j<0 ? j : Abc_Var2Lit(slots[Abc_Lit2Var(j)]*words,Abc_LitIsCompl(j)));
        }
        for ( k=0; k<3 && lit[k]>=0; k++ )
        {
            source=Abc_Lit2Var(lit[k]);
            if ( --uses[source]==0 && Aig_ObjIsNode(Aig_ManObj(g,source)) ) Vec_IntPush(spare,slots[source]);
        }
    }
    *end=Vec_IntSize(ops);
    Aig_ManForEachCo(g,o,i)
    {
        Vec_IntPush(ops,words*Aig_ObjId(o));
        Vec_IntPush(ops,Abc_Var2Lit(slots[Aig_ObjFaninId0(o)]*words,Aig_ObjFaninC0(o)));
    }
    Vec_IntFree(spare); ABC_FREE(slots); ABC_FREE(uses); ABC_FREE(gates);
    return ops;
}

#if (defined(__GNUC__) || defined(__clang__)) && (defined(__SSE2__) || defined(__ARM_NEON))
/**Function*************************************************************

  Synopsis    [Loads two simulation words without requiring vector alignment.]

  Description []

  SideEffects []

  SeeAlso     [Ssw_RarStore]

***********************************************************************/
static inline Ssw_RarPair_t Ssw_RarLoad( const word * p )
{
    Ssw_RarPair_t data;
    memcpy(&data,p,sizeof(data));
    return data;
}

/**Function*************************************************************

  Synopsis    [Stores two simulation words without requiring vector alignment.]

  Description []

  SideEffects []

  SeeAlso     [Ssw_RarLoad]

***********************************************************************/
static inline void Ssw_RarStore( word * p, Ssw_RarPair_t data )
{
    memcpy(p,&data,sizeof(data));
}

/**Function*************************************************************

  Synopsis    [Simulates a frame of AND, XOR and MUX gates in word pairs.]

  Description [Handles a trailing single word when the width is odd.]

  SideEffects [Updates the simulation buffer.]

  SeeAlso     [Ssw_RarFusedPrepare]

***********************************************************************/
static void Ssw_RarFusedSimulate( Ssw_RarMan_t * p, Vec_Int_t * init, Vec_Int_t * ops, int end )
{
    int * ins=Vec_IntArray(ops), * stop=ins+end, n=p->pPars->nWords, k;
    word * data=p->pObjData;
    Ssw_RarManInitialize(p,init);
    for ( ; ins<stop; ins+=4 )
    {
        word * dst=data+ins[0];
        const word * a=data+(ins[1]>>1), * b=data+(ins[2]>>1);
        word x=-(word)(ins[1]&1), y=-(word)(ins[2]&1);
        Ssw_RarPair_t xx={x,x}, yy={y,y};
        if ( ins[3]==-1 )
        {
            for ( k=0; k+1<n; k+=2 )
                Ssw_RarStore(dst+k,(Ssw_RarLoad(a+k)^xx)&(Ssw_RarLoad(b+k)^yy));
            if ( k<n ) dst[k]=(a[k]^x)&(b[k]^y);
        }
        else if ( ins[3]==-2 )
        {
            xx^=yy;
            for ( k=0; k+1<n; k+=2 )
                Ssw_RarStore(dst+k,Ssw_RarLoad(a+k)^Ssw_RarLoad(b+k)^xx);
            if ( k<n ) dst[k]=a[k]^b[k]^x^y;
        }
        else
        {
            const word * s=data+(ins[3]>>1);
            for ( k=0; k+1<n; k+=2 )
            {
                Ssw_RarPair_t select=Ssw_RarLoad(s+k);
                Ssw_RarStore(dst+k,((Ssw_RarLoad(a+k)^xx)&select)|((Ssw_RarLoad(b+k)^yy)&~select));
            }
            if ( k<n ) dst[k]=((a[k]^x)&s[k])|((b[k]^y)&~s[k]);
        }
    }
    for ( stop=Vec_IntLimit(ops); ins<stop; ins+=2 )
    {
        word * dst=data+ins[0], sign=-(word)(ins[1]&1);
        const word * a=data+(ins[1]>>1);
        Ssw_RarPair_t signs={sign,sign};
        for ( k=0; k+1<n; k+=2 ) Ssw_RarStore(dst+k,Ssw_RarLoad(a+k)^signs);
        if ( k<n ) dst[k]=a[k]^sign;
    }
}
#else
/**Function*************************************************************

  Synopsis    [Simulates a frame of AND, XOR and MUX gates with scalar words.]

  Description []

  SideEffects [Updates the simulation buffer.]

  SeeAlso     [Ssw_RarFusedPrepare]

***********************************************************************/
static void Ssw_RarFusedSimulate( Ssw_RarMan_t * p, Vec_Int_t * init, Vec_Int_t * ops, int end )
{
    int * ins = Vec_IntArray(ops), * stop = ins+end, n = p->pPars->nWords;
    word * data = p->pObjData;
    int k;
    Ssw_RarManInitialize(p,init);
    for ( ; ins<stop; ins+=4 )
    {
        word * dst=data+ins[0];
        const word * a=data+(ins[1]>>1), * b=data+(ins[2]>>1);
        word x=-(word)(ins[1]&1), y=-(word)(ins[2]&1);
        if ( ins[3]==-1 )
            for ( k=0; k<n; k++ ) dst[k]=(a[k]^x)&(b[k]^y);
        else if ( ins[3]==-2 )
            for ( k=0; k<n; k++ ) dst[k]=a[k]^b[k]^x^y;
        else
        {
            const word * sel=data+(ins[3]>>1);
            assert(!(ins[3]&1));
            for ( k=0; k<n; k++ ) dst[k]=((a[k]^x)&sel[k])|((b[k]^y)&~sel[k]);
        }
    }
    for ( stop=Vec_IntLimit(ops); ins<stop; ins+=2 )
    {
        word * dst=data+ins[0], sign=-(word)(ins[1]&1);
        const word * a=data+(ins[1]>>1);
        for ( k=0; k<n; k++ ) dst[k]=a[k]^sign;
    }
}
#endif

/**Function*************************************************************

  Synopsis    [Selects the rarest patterns for the next simulation round.]

  Description [Scores patterns in groups of eight partitions.]

  SideEffects [Updates counts, selected pattern indices and input states.]

  SeeAlso     [Ssw_RarFindCexGiaInt]

***********************************************************************/
static void Ssw_RarTransfer( Ssw_RarMan_t * p, Vec_Int_t * init )
{
    enum { groupTile=8 };
    double weights[groupTile][256];
    int chosen[256], nChosen=0, ng=p->nGroups, nWords=p->pPars->nWords, np=nWords*64;
    int group, width, pat, i, k, j;
    size_t stride=(size_t)p->nWordsReg*sizeof(word);
    const unsigned char * data=(const unsigned char *)p->pPatData;
    assert(nWords>=8 && nWords<=256 && p->fPrivateRandom && p->nBinShift==8);
    Ssw_RarTranspose(p);
    for ( pat=0; pat<np; pat++ ) p->pPatCosts[pat]=0.;
    for ( group=0; group<ng; group+=groupTile )
    {
        width=Abc_MinInt(ng-group,groupTile);
        for ( pat=0; pat<np; pat++ )
        {
            const unsigned char * row=data+(size_t)pat*stride+group;
            for ( i=0; i<width; i++ )
            {
                int * counter=&p->pRarity[(group+i)*256+row[i]];
                if ( *counter<INT_MAX ) (*counter)++;
            }
        }
        for ( i=0; i<width; i++ )
        {
            const int * counts=p->pRarity+(group+i)*256;
            for ( j=0; j<256; j++ )
            {
                double n=counts[j];
                weights[i][j]=n ? 1./(n*n) : 0.;
            }
        }
        for ( pat=0; pat<np; pat++ )
        {
            const unsigned char * row=data+(size_t)pat*stride+group;
            double score=p->pPatCosts[pat];
            for ( i=0; i<width; i++ ) score+=weights[i][row[i]];
            p->pPatCosts[pat]=score;
        }
    }
    for ( pat=0; pat<np; pat++ )
    {
        double score=p->pPatCosts[pat];
        if ( nChosen==nWords && score<=p->pPatCosts[chosen[nChosen-1]] ) continue;
        if ( nChosen<nWords ) nChosen++;
        for ( i=nChosen-1; i>0 && score>p->pPatCosts[chosen[i-1]]; i-- )
            chosen[i]=chosen[i-1];
        chosen[i]=pat;
    }
    Vec_IntClear(init);
    for ( i=0; i<nChosen; i++ )
    {
        unsigned * bits=(unsigned *)Ssw_RarPatSim(p,chosen[i]);
        p->pPatCosts[chosen[i]]=-ABC_INFINITY;
        for ( k=0; k<Aig_ManRegNum(p->pAig); k++ ) Vec_IntPush(init,Abc_InfoHasBit(bits,k));
        Vec_IntPush(p->vPatBests,chosen[i]);
    }
    assert(nChosen==nWords && Vec_IntSize(init)==Aig_ManRegNum(p->pAig)*nWords);
}

/**Function*************************************************************

  Synopsis    [Runs the private rarity search with the selected simulator.]

  Description [Returns a candidate trace for replay by the caller.]

  SideEffects [Updates progress callbacks and the parameter result fields.]

  SeeAlso     [Ssw_RarFindCexGia Ssw_RarFindCexGiaMultiword]

***********************************************************************/
static Abc_Cex_t * Ssw_RarFindCexGiaInt( Gia_Man_t * pGia, Ssw_RarPars_t * pPars, int fMultiword )
{
    Vec_Int_t * vOps;
    int nAndOps, fFused;
    Ssw_RarMan_t * p;
    Aig_Man_t * pAig;
    Abc_Cex_t * pCex = NULL;
    abctime Start = Abc_Clock(), Deadline;
    int Round, Restarts = 0, Seed, f;
    if ( !pGia || !pPars || !Gia_ManRegNum(pGia) || pGia->nConstrs ||
         pPars->fSolveAll || pPars->fSetLastState || pPars->fUseFfGrouping || pPars->fUseCex ||
         pPars->nFrames <= 0 || pPars->nWords <= 0 || pPars->nWords > 256 ||
         (pPars->nBinSize != 8 && pPars->nBinSize != 16) || pPars->nRandSeed < 0 ||
         pPars->nRounds < 0 || pPars->nRestart < 0 || pPars->TimeOut < 0 || pPars->TimeOutGap ||
         (ABC_INT64_T)Gia_ManObjNum(pGia) * pPars->nWords > INT_MAX / sizeof(word) ||
         (ABC_INT64_T)(Gia_ManRegNum(pGia) / pPars->nBinSize) * 256 > INT_MAX / sizeof(int) ) return NULL;
    pPars->nSolved = 0;
    Seed = pPars->nRandSeed;
    Deadline = pPars->TimeOut ? Start + (abctime)pPars->TimeOut * CLOCKS_PER_SEC : 0;
    pAig = Gia_ManToAigSimple( pGia );
    p = Ssw_RarManStart( pAig, pPars, 1 );
    p->vInits = Vec_IntStart( Aig_ManRegNum(pAig) * pPars->nWords );
    fFused = fMultiword && pPars->nWords >= 8;
    if ( fFused )
        vOps = Ssw_RarFusedPrepare( p, &nAndOps );
    else if ( fMultiword && pPars->nWords > 1 )
        vOps = Ssw_RarPrepareLive( p, &nAndOps );
    else
        vOps = Ssw_RarPrepareFast( p, &nAndOps );
    Ssw_RarPrivateReset( p, Seed );
    for ( Round = 0; ; Round++ )
    {
        if ( (Deadline && Abc_Clock() >= Deadline) ||
             (pPars->nRounds && (ABC_INT64_T)Restarts * pPars->nRestart + Round >= pPars->nRounds) ) break;
        if ( Round > (INT_MAX - pPars->nFrames) / pPars->nFrames ||
             Round >= INT_MAX / pPars->nWords - 1 ) break;
        for ( f = 0; f < pPars->nFrames; f++ )
        {
            int Frame = Round * pPars->nFrames + f;
            if ( pPars->pFuncProgress && pPars->pFuncProgress(pPars->pProgress, 0, (unsigned)Frame) )
                goto finish;
            if ( Deadline && Abc_Clock() >= Deadline ) goto finish;
            if ( fFused )
                Ssw_RarFusedSimulate( p, f ? NULL : p->vInits, vOps, nAndOps );
            else if ( fMultiword && pPars->nWords > 1 )
                Ssw_RarSimulatePairs( p, f ? NULL : p->vInits, vOps, nAndOps );
            else Ssw_RarSimulateFast( p, f ? NULL : p->vInits, vOps, nAndOps );
            if ( !Ssw_RarManCheckNonConstOutputs(p, Frame, Abc_Clock() - Start) ) continue;
            if ( (ABC_INT64_T)Saig_ManPiNum(pAig) * (Frame + 1) + Aig_ManRegNum(pAig) > INT_MAX - 32 )
                goto finish;
            Ssw_RarPrivateReset( p, Seed );
            pCex = Ssw_RarDeriveCex( p, Frame, p->iFailPo, p->iFailPat, 0 );
            goto finish;
        }
        if ( pPars->nRestart && Round == pPars->nRestart )
        {
            Round = -1;
            Seed = (Seed + 1) % 1000;
            Ssw_RarPrivateReset( p, Seed );
            Vec_IntFill( p->vInits, Aig_ManRegNum(pAig) * pPars->nWords, 0 );
            Vec_IntClear( p->vPatBests );
            Restarts++;
        }
        else if ( fFused ) Ssw_RarTransfer( p, p->vInits );
        else Ssw_RarTransferPatterns( p, p->vInits );
    }
finish:
    Vec_IntFree( vOps );
    Ssw_RarManStop( p );
    Aig_ManStop( pAig );
    return pCex;
}

/**Function*************************************************************

  Synopsis    [Searches for a candidate trace using manager-owned random state.]

  Description [The caller owns the returned trace and must replay it before
  accepting a result. The input graph and its counterexample are unchanged.
  Retains legacy byte-pattern selection for bin settings 8 and 16 using only
  256 counters per group. Counters saturate and inverse-square weights use
  floating point. A found trace is
  regenerated even if the search deadline expires during reconstruction.]

  SideEffects [Updates progress callbacks and the parameter result fields.]

  SeeAlso     [Ssw_RarSimulateGia]

***********************************************************************/
Abc_Cex_t * Ssw_RarFindCexGia( Gia_Man_t * pGia, Ssw_RarPars_t * pPars )
{
    return Ssw_RarFindCexGiaInt( pGia, pPars, 0 );
}

/**Function*************************************************************

  Synopsis    [Searches for a candidate trace with multiword simulation.]

  Description [The caller owns the returned trace and must replay it.]

  SideEffects [Updates progress callbacks and the parameter result fields.]

  SeeAlso     [Ssw_RarFindCexGia]

***********************************************************************/
Abc_Cex_t * Ssw_RarFindCexGiaMultiword( Gia_Man_t * pGia, Ssw_RarPars_t * pPars )
{
    return Ssw_RarFindCexGiaInt( pGia, pPars, 1 );
}

/**Function*************************************************************

  Synopsis    [Filter equivalence classes of nodes.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarSignalFilter( Aig_Man_t * pAig, Ssw_RarPars_t * pPars )
{
    Ssw_RarMan_t * p;
    int r, f = -1, i, k;
    abctime clkTotal = Abc_Clock();
    abctime nTimeToStop = pPars->TimeOut ? pPars->TimeOut * CLOCKS_PER_SEC + Abc_Clock(): 0;
    int nNumRestart = 0;
    int nSavedSeed = pPars->nRandSeed;
    int RetValue = -1;
    assert( Aig_ManRegNum(pAig) > 0 );
    assert( Aig_ManConstrNum(pAig) == 0 );
    // consider the case of empty AIG
    if ( Aig_ManNodeNum(pAig) == 0 )
        return -1;
    // check trivially SAT miters
    if ( pPars->fMiter && Ssw_RarCheckTrivial( pAig, 1 ) )
        return 0;
    if ( pPars->fVerbose )
        Abc_Print( 1, "Rarity equiv filtering with %d words, %d frames, %d rounds, %d seed, and %d sec timeout.\n",
            pPars->nWords, pPars->nFrames, pPars->nRounds, pPars->nRandSeed, pPars->TimeOut );
    // reset random numbers
    Ssw_RarManPrepareRandom( nSavedSeed );

    // create manager
    p = Ssw_RarManStart( pAig, pPars, 0 );
    // compute starting state if needed
    assert( p->vInits == NULL );
    if ( pPars->pCex )
    {
        p->vInits = Ssw_RarFindStartingState( pAig, pPars->pCex );
        Abc_Print( 1, "Beginning simulation from the state derived using the counter-example.\n" );
    }
    else
        p->vInits = Vec_IntStart( Aig_ManRegNum(pAig) );
    // duplicate the array
    for ( i = 1; i < pPars->nWords; i++ )
        for ( k = 0; k < Aig_ManRegNum(pAig); k++ )
            Vec_IntPush( p->vInits, Vec_IntEntry(p->vInits, k) );
    assert( Vec_IntSize(p->vInits) == Aig_ManRegNum(pAig) * pPars->nWords );

    // create trivial equivalence classes with all nodes being candidates for constant 1
    if ( pAig->pReprs == NULL )
        p->ppClasses = Ssw_ClassesPrepareSimple( pAig, pPars->fLatchOnly, 0 );
    else
        p->ppClasses = Ssw_ClassesPrepareFromReprs( pAig );
    Ssw_ClassesSetData( p->ppClasses, p, Ssw_RarManObjHashWord, Ssw_RarManObjIsConst, Ssw_RarManObjsAreEqual );
    // print the stats
    if ( pPars->fVerbose )
    {
        Abc_Print( 1, "Initial  :  " );
        Ssw_ClassesPrint( p->ppClasses, 0 );
    }
    // refine classes using BMC
    for ( r = 0; !pPars->nRounds || (nNumRestart * pPars->nRestart + r < pPars->nRounds); r++ )
    {
        // start filtering equivalence classes
        if ( Ssw_ClassesCand1Num(p->ppClasses) == 0 && Ssw_ClassesClassNum(p->ppClasses) == 0 )
        {
            Abc_Print( 1, "All equivalences are refined away.\n" );
            break;
        }
        // simulate
        for ( f = 0; f < pPars->nFrames; f++ )
        {
            Ssw_RarManSimulate( p, f ? NULL : p->vInits, 1, !r && !f );
            if ( pPars->fMiter && Ssw_RarManCheckNonConstOutputs(p, -1, 0) )
            {
                if ( !pPars->fVerbose )
                    Abc_Print( 1, "%s", Abc_FrameIsBatchMode() ? "\n" : "\r" );
//                Abc_Print( 1, "Simulation asserted a PO in frame f: %d <= f < %d.\n", r * pPars->nFrames, (r+1) * pPars->nFrames );
                if ( pPars->fVerbose )
                    Abc_Print( 1, "Simulated %d frames for %d rounds with %d restarts.\n", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart );
                Ssw_RarManPrepareRandom( nSavedSeed );
                Abc_CexFree( pAig->pSeqModel );
                pAig->pSeqModel = Ssw_RarDeriveCex( p, r * p->pPars->nFrames + f, p->iFailPo, p->iFailPat, 1 );
                // print final report
                Abc_Print( 1, "Output %d of miter \"%s\" was asserted in frame %d.  ", pAig->pSeqModel->iPo, pAig->pName, pAig->pSeqModel->iFrame );
                Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
                RetValue = 0;
                goto finish;
            }
            // check timeout
            if ( pPars->TimeOut && Abc_Clock() > nTimeToStop )
            {
                if ( pPars->fVerbose ) Abc_Print( 1, "\n" );
                Abc_Print( 1, "Simulated %d frames for %d rounds with %d restarts.  ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart );
                Abc_Print( 1, "Reached timeout (%d sec).\n",  pPars->TimeOut );
                goto finish;
            }
        }
        // get initialization patterns
        if ( pPars->pCex == NULL && pPars->nRestart && r == pPars->nRestart )
        {
            r = -1;
            nSavedSeed = (nSavedSeed + 1) % 1000;
            Ssw_RarManPrepareRandom( nSavedSeed );
            Vec_IntFill( p->vInits, Aig_ManRegNum(pAig) * pPars->nWords, 0 );
            nNumRestart++;
            Vec_IntClear( p->vPatBests );
            // clean rarity info
//            memset( p->pRarity, 0, sizeof(int) * (1 << nBinSize) * p->nGroups );
        }
        else
            Ssw_RarTransferPatterns( p, p->vInits );
        // printout
        if ( pPars->fVerbose )
        {
            Abc_Print( 1, "Round %3d:  ", r );
            Ssw_ClassesPrint( p->ppClasses, 0 );
        }
        else
        {
            Abc_Print( 1, "." );
        }
    }
finish:
    // report
    if ( r == pPars->nRounds && f == pPars->nFrames )
    {
        if ( !pPars->fVerbose )
            Abc_Print( 1, "%s", Abc_FrameIsBatchMode() ? "\n" : "\r" );
        Abc_Print( 1, "Simulation of %d frames for %d rounds with %d restarts did not assert POs.    ", pPars->nFrames, nNumRestart * pPars->nRestart + r, nNumRestart );
        Abc_PrintTime( 1, "Time", Abc_Clock() - clkTotal );
    }
    // cleanup
    Ssw_RarManStop( p );
    return RetValue;
}

/**Function*************************************************************

  Synopsis    [Filter equivalence classes of nodes.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Ssw_RarSignalFilterGia( Gia_Man_t * p, Ssw_RarPars_t * pPars )
{
    Aig_Man_t * pAig;
    int RetValue;
    pAig = Gia_ManToAigSimple( p );
    if ( p->pReprs != NULL )
    {
        Gia_ManReprToAigRepr2( pAig, p );
        ABC_FREE( p->pReprs );
        ABC_FREE( p->pNexts );
    }
    RetValue = Ssw_RarSignalFilter( pAig, pPars );
    Gia_ManReprFromAigRepr( pAig, p );
    // save counter-example
    Abc_CexFree( p->pCexSeq );
    p->pCexSeq = pAig->pSeqModel; pAig->pSeqModel = NULL;
    Aig_ManStop( pAig );
    return RetValue;
}


////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
