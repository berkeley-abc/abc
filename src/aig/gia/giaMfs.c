/**CFile****************************************************************

  FileName    [giaMfs.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Interface with the MFS package.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: giaMfs.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include "gia.h"
#include "giaEdit.h"
#include "opt/sfm/sfm.h"
#include "misc/tim/tim.h"
#include "misc/util/utilTruth.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

// Only small white boxes contribute Boolean relations to the SAT window.
// Wider boxes have independent outputs and observable inputs, exactly like
// black boxes. Do not change the type or timing table of the original box.
#define GIA_MFS_BOX_MAX 15

/**Function*************************************************************

  Synopsis    [Identifies boxes whose internal logic is excluded from MFS.]

***********************************************************************/
static int Gia_MfsOpaque( Gia_Man_t * p, int i )
{
    Tim_Man_t * t = (Tim_Man_t *)p->pManTime;
    return !p->pAigExtra || Tim_ManBoxIsBlack(t,i) ||
           Tim_ManBoxInputNum(t,i) > GIA_MFS_BOX_MAX;
}

/**Function*************************************************************

  Synopsis    [Counts opaque pins and returns the largest visible box support.]

***********************************************************************/
static int Gia_MfsCountPins( Gia_Man_t * p, int * pIns, int * pOuts )
{
    Tim_Man_t * t = (Tim_Man_t *)p->pManTime;
    int i, nVars = 0;
    *pIns = *pOuts = 0;
    for ( i = 0; i < Gia_ManBoxNum(p); ++i )
        if ( Gia_MfsOpaque(p,i) )
        {
            *pIns += Tim_ManBoxInputNum(t,i);
            *pOuts += Tim_ManBoxOutputNum(t,i);
        }
        else
            nVars = Abc_MaxInt(nVars, Tim_ManBoxInputNum(t,i));
    return nVars;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Sfm_Ntk_t * Gia_ManExtractMfs( Gia_Man_t * p )
{
    word uTruth, * pTruth, uTruths6[6] = {
        ABC_CONST(0xAAAAAAAAAAAAAAAA),
        ABC_CONST(0xCCCCCCCCCCCCCCCC),
        ABC_CONST(0xF0F0F0F0F0F0F0F0),
        ABC_CONST(0xFF00FF00FF00FF00),
        ABC_CONST(0xFFFF0000FFFF0000),
        ABC_CONST(0xFFFFFFFF00000000)
    };
    Gia_Obj_t * pObj, * pObjExtra;
    Sfm_Ntk_t * pNtk;
    Vec_Wec_t * vFanins; // mfs data
    Vec_Str_t * vFixed;  // mfs data 
    Vec_Str_t * vEmpty;  // mfs data
    Vec_Wrd_t * vTruths; // mfs data
    Vec_Int_t * vArray;
    Vec_Int_t * vStarts;
    Vec_Wrd_t * vTruths2;
    Vec_Int_t * vLeaves;
    Tim_Man_t * pManTime = (Tim_Man_t *)p->pManTime;
    int nBoxes   = Gia_ManBoxNum(p), nVars;
    int nRealPis = nBoxes ? Tim_ManPiNum(pManTime) : Gia_ManPiNum(p);
    int nRealPos = nBoxes ? Tim_ManPoNum(pManTime) : Gia_ManPoNum(p);
    int i, j, k, curCi, curCo, nBoxIns, nBoxOuts, w, nWords;
    int Id, iFan, nMfsVars, nBbIns = 0, nBbOuts = 0, Counter = 0;
    int nLutSizeMax = Gia_ManLutSizeMax( p );
    int nBoxVars = Gia_MfsCountPins( p, &nBbIns, &nBbOuts );
    nLutSizeMax = Abc_MaxInt( nLutSizeMax, 6 );
    assert( nLutSizeMax < 16 );
    // skip PIs due to box outputs
    Counter += nBbOuts;
    // prepare storage
    nMfsVars = Gia_ManCiNum(p) + 1 + Gia_ManLutNum(p) + Gia_ManCoNum(p) + nBbIns + nBbOuts;
    vFanins  = Vec_WecStart( nMfsVars );
    vFixed   = Vec_StrStart( nMfsVars );
    vEmpty   = Vec_StrStart( nMfsVars );
    vTruths  = Vec_WrdStart( nMfsVars );
    vStarts  = Vec_IntStart( nMfsVars );
    vTruths2 = Vec_WrdAlloc( 10000 );
    // set internal PIs
    Gia_ManCleanCopyArray( p );
    Gia_ManForEachCiId( p, Id, i )
        Gia_ObjSetCopyArray( p, Id, Counter++ );
    // set constant node
    Vec_StrWriteEntry( vFixed, Counter, (char)1 );
    Vec_WrdWriteEntry( vTruths, Counter, (word)0 );
    Gia_ObjSetCopyArray( p, 0, Counter++ );
    // set internal LUTs
    vLeaves = Vec_IntAlloc( nLutSizeMax );
    Gia_ObjComputeTruthTableStart( p, nLutSizeMax );
    Gia_ManForEachLut( p, Id )
    {
        Vec_IntClear( vLeaves );
        vArray = Vec_WecEntry( vFanins, Counter );
        Vec_IntGrow( vArray, Gia_ObjLutSize(p, Id) );
        Gia_LutForEachFanin( p, Id, iFan, k )
        {
            assert( Gia_ObjCopyArray(p, iFan) >= 0 );
            Vec_IntPush( vArray, Gia_ObjCopyArray(p, iFan) );
            Vec_IntPush( vLeaves, iFan );
        }
        assert( Vec_IntSize(vLeaves) < 16 );
        assert( Vec_IntSize(vLeaves) == Gia_ObjLutSize(p, Id) );
//        uTruth = *Gia_ObjComputeTruthTableCut( p, Gia_ManObj(p, Id), vLeaves );
//        nVars = Abc_Tt6MinBase( &uTruth, Vec_IntArray(vArray), Vec_IntSize(vArray) );
        pTruth = Gia_ObjComputeTruthTableCut( p, Gia_ManObj(p, Id), vLeaves );
        nVars = Abc_TtMinBase( pTruth, Vec_IntArray(vArray), Vec_IntSize(vArray), Vec_IntSize(vLeaves) );
        Vec_IntShrink( vArray, nVars );
        Vec_WrdWriteEntry( vTruths, Counter, pTruth[0] );
        nWords = Abc_Truth6WordNum( nVars );
        Vec_IntWriteEntry( vStarts, Counter, Vec_WrdSize(vTruths2) );
        for ( w = 0; w < nWords; w++ )
            Vec_WrdPush( vTruths2, pTruth[w] );
        if ( Gia_ObjLutIsMux(p, Id) )
        {
            Vec_StrWriteEntry( vFixed, Counter, (char)1 );
            Vec_StrWriteEntry( vEmpty, Counter, (char)1 );
        }
        Gia_ObjSetCopyArray( p, Id, Counter++ );
    }
    Gia_ObjComputeTruthTableStop( p );
    // set all POs
    Gia_ManForEachCo( p, pObj, i )
    {
        iFan = Gia_ObjFaninId0p( p, pObj );
        assert( Gia_ObjCopyArray(p, iFan) >= 0 );
        vArray = Vec_WecEntry( vFanins, Counter );
        Vec_IntFill( vArray, 1, Gia_ObjCopyArray(p, iFan) );
        if ( i < Gia_ManCoNum(p) - nRealPos ) // internal PO
        {
            Vec_StrWriteEntry( vFixed, Counter, (char)1 );
            Vec_StrWriteEntry( vEmpty, Counter, (char)1 );
            uTruth = Gia_ObjFaninC0(pObj) ? ~uTruths6[0]: uTruths6[0];
            Vec_WrdWriteEntry( vTruths, Counter, uTruth );
            Vec_IntWriteEntry( vStarts, Counter, Vec_WrdSize(vTruths2) );
            Vec_WrdPush( vTruths2, uTruth );
        }
        Gia_ObjSetCopyArray( p, Gia_ObjId(p, pObj), Counter++ );
    }
    // skip POs due to box inputs
    Counter += nBbIns;
    assert( Counter == nMfsVars );
    // add functions of the boxes
    if ( nBoxes )
    {
        int iBbIn = 0, iBbOut = 0;
        if ( nBoxVars )
            Gia_ObjComputeTruthTableStart( p->pAigExtra, nBoxVars );
        curCi = nRealPis;
        curCo = 0;
        for ( k = 0; k < nBoxes; k++ )
        {
            nBoxIns = Tim_ManBoxInputNum( pManTime, k );
            nBoxOuts = Tim_ManBoxOutputNum( pManTime, k );
            // iterate through box outputs
            if ( !Gia_MfsOpaque(p, k) )
            {
                // collect truth table leaves
                Vec_IntClear( vLeaves );
                for ( i = 0; i < nBoxIns; i++ )
                    Vec_IntPush( vLeaves, Gia_ObjId(p->pAigExtra, Gia_ManCi(p->pAigExtra, i)) );
                for ( j = 0; j < nBoxOuts; j++ )
                {
                    // CI corresponding to the box outputs
                    pObj = Gia_ManCi( p, curCi + j );
                    Counter = Gia_ObjCopyArray( p, Gia_ObjId(p, pObj) );
                    // add box inputs (POs of the AIG) as fanins
                    vArray = Vec_WecEntry( vFanins, Counter );
                    Vec_IntGrow( vArray, nBoxIns );
                    for ( i = 0; i < nBoxIns; i++ )
                    {
                        iFan = Gia_ObjId( p, Gia_ManCo(p, curCo + i) );
                        assert( Gia_ObjCopyArray(p, iFan) >= 0 );
                        Vec_IntPush( vArray, Gia_ObjCopyArray(p, iFan) );
                    }
                    Vec_StrWriteEntry( vFixed, Counter, (char)1 );
                    // box output in the extra manager
                    pObjExtra = Gia_ManCo( p->pAigExtra, curCi - nRealPis + j );
                    // Use a private copy. A constant or a direct CI can be a
                    // multi-word truth table, and the elementary tables are shared.
                    {
                        word Truth[1 << (GIA_MFS_BOX_MAX - 6)];
                        if ( !nBoxIns )
                            Truth[0] = Gia_ObjFaninC0(pObjExtra) ? ~(word)0 : 0;
                        else
                        {
                            pTruth = Gia_ObjComputeTruthTableCut( p->pAigExtra, Gia_ObjFanin0(pObjExtra), vLeaves );
                            Abc_TtCopy( Truth, pTruth, Abc_Truth6WordNum(nBoxIns), Gia_ObjFaninC0(pObjExtra) );
                        }
                        pTruth = Truth;
                        nVars = Abc_TtMinBase( pTruth, Vec_IntArray(vArray), Vec_IntSize(vArray), Vec_IntSize(vLeaves) );
                        Vec_IntShrink( vArray, nVars );
                        if ( nVars <= 6 )
                            Vec_WrdWriteEntry( vTruths, Counter, pTruth[0] );
                        else
                        {
                            int w, nWords = Abc_Truth6WordNum( nVars );
                            Vec_IntWriteEntry( vStarts, Counter, Vec_WrdSize(vTruths2) );
                            for ( w = 0; w < nWords; w++ )
                                Vec_WrdPush( vTruths2, pTruth[w] );
                        }
                    }
                }
            }
            else // create buffers for black box inputs and outputs
            {
                for ( j = 0; j < nBoxOuts; j++ )
                {
                    // CI corresponding to the box outputs
                    pObj = Gia_ManCi( p, curCi + j );
                    Counter = Gia_ObjCopyArray( p, Gia_ObjId(p, pObj) );
                    // connect it with the special primary input (iBbOut)
                    vArray = Vec_WecEntry( vFanins, Counter );
                    assert( Vec_IntSize(vArray) == 0 );
                    Vec_IntFill( vArray, 1, iBbOut++ );
                    Vec_StrWriteEntry( vFixed, Counter, (char)1 );
                    Vec_StrWriteEntry( vEmpty, Counter, (char)1 );
                    Vec_WrdWriteEntry( vTruths, Counter, uTruths6[0] );
                }
                for ( i = 0; i < nBoxIns; i++ )
                {
                    // CO corresponding to the box inputs
                    pObj = Gia_ManCo( p, curCo + i );
                    Counter = Gia_ObjCopyArray( p, Gia_ObjId(p, pObj) );
                    // connect it with the special primary output (iBbIn)
                    vArray = Vec_WecEntry( vFanins, nMfsVars - nBbIns + iBbIn++ );
                    assert( Vec_IntSize(vArray) == 0 );
                    Vec_IntFill( vArray, 1, Counter );
                }
            }
            // set internal POs pointing directly to internal PIs as no-delay
            for ( i = 0; i < nBoxIns; i++ )
            {
                pObj = Gia_ManCo( p, curCo + i );
                if ( !Gia_ObjIsCi( Gia_ObjFanin0(pObj) ) )
                    continue;
                Counter = Gia_ObjCopyArray( p, Gia_ObjFaninId0p(p, pObj) );
                Vec_StrWriteEntry( vEmpty, Counter, (char)1 );
            }
            curCo += nBoxIns;
            curCi += nBoxOuts;
        }
        curCo += nRealPos;
        if ( nBoxVars ) Gia_ObjComputeTruthTableStop( p->pAigExtra );
        // verify counts
        assert( curCi == Gia_ManCiNum(p) );
        assert( curCo == Gia_ManCoNum(p) );
        assert( !p->pAigExtra || curCi - nRealPis == Gia_ManCoNum(p->pAigExtra) );
        assert( iBbIn  == nBbIns );
        assert( iBbOut == nBbOuts );
    }
    // finalize 
    Vec_IntFree( vLeaves );
    pNtk = Sfm_NtkConstruct( vFanins, nBbOuts + nRealPis, nRealPos + nBbIns, vFixed, vEmpty, vTruths, vStarts, vTruths2 );
    if ( Gia_ManBoxNum(p) )
    {
        Tim_Man_t * pTim = (Tim_Man_t *)p->pManTime;
        int i, k, Id;
        for ( i = 0; i < Tim_ManBoxNum(pTim); i++ )
        {
            for ( k = 0; k < Tim_ManBoxInputNum(pTim, i); k++ )
            {
                Id = Gia_ObjId( p, Gia_ManCo(p, Tim_ManBoxInputFirst(pTim, i) + k) );
                Sfm_NtkSetBoxPin( pNtk, Gia_ObjCopyArray(p, Id), i + 1 );
            }
            for ( k = 0; k < Tim_ManBoxOutputNum(pTim, i); k++ )
            {
                int iMfs;
                Id = Gia_ObjId( p, Gia_ManCi(p, Tim_ManBoxOutputFirst(pTim, i) + k) );
                iMfs = Gia_ObjCopyArray( p, Id );
                Sfm_NtkSetBoxPin( pNtk, iMfs, -i - 1 );
                if ( Gia_MfsOpaque(p, i) )
                {
                    // Black-box outputs also have independent SAT inputs.
                    // Selecting those directly must obey the same order.
                    Vec_Int_t * vFanins = Sfm_NodeReadFanins( pNtk, iMfs );
                    assert( Vec_IntSize(vFanins) == 1 );
                    Sfm_NtkSetBoxPin( pNtk, Vec_IntEntry(vFanins, 0), -i - 1 );
                }
            }
        }
    }
    return pNtk;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Gia_ManInsertMfs( Gia_Man_t * p, Sfm_Ntk_t * pNtk, int fAllBoxes )
{
    extern int Gia_ManFromIfLogicCreateLut( Gia_Man_t * pNew, word * pRes, Vec_Int_t * vLeaves, Vec_Int_t * vCover, Vec_Int_t * vMapping, Vec_Int_t * vMapping2 );
    Gia_Man_t * pNew;  Gia_Obj_t * pObj;
    Tim_Man_t * pManTime = (Tim_Man_t *)p->pManTime;
    int nBoxes   = Gia_ManBoxNum(p);
    int nRealPis = nBoxes ? Tim_ManPiNum(pManTime) : Gia_ManPiNum(p);
    int nRealPos = nBoxes ? Tim_ManPoNum(pManTime) : Gia_ManPoNum(p);
    int i, k, curCi, curCo, nBoxIns, nBoxOuts, iLitNew, iMfsId, iGroup, Fanin, iBox;
    int nMfsNodes;
    word * pTruth, uTruthVar = ABC_CONST(0xAAAAAAAAAAAAAAAA);
    Vec_Wec_t * vGroups = Vec_WecStart( nBoxes );
    Vec_Int_t * vMfs2Gia, * vMfs2Old;
    Vec_Int_t * vGroupMap;
    Vec_Int_t * vMfsTopo, * vCover, * vBoxesLeft, * vBoxKeep;
    Vec_Int_t * vArray, * vLeaves;
    Vec_Int_t * vMapping, * vMapping2;
    Vec_Int_t * vCoDrivers;
    Vec_Int_t * vBbOutLit = NULL;
    int nBbIns, nBbOuts, iBbOut = 0;
    Gia_MfsCountPins( p, &nBbIns, &nBbOuts );
    nMfsNodes = 1 + Gia_ManCiNum(p) + Gia_ManLutNum(p) + Gia_ManCoNum(p) + nBbIns + nBbOuts;
    vMfs2Gia  = Vec_IntStartFull( nMfsNodes );
    vMfs2Old  = Vec_IntStartFull( nMfsNodes );
    vGroupMap = Vec_IntStartFull( nMfsNodes );
    Gia_ManForEachObj( p, pObj, i )
        if ( Gia_ObjCopyArray(p, i) >= 0 )
            Vec_IntWriteEntry( vMfs2Old, Gia_ObjCopyArray(p, i), i );
    // collect nodes
    curCi = nRealPis;
    curCo = 0;
    for ( i = 0; i < nBoxes; i++ )
    {
        nBoxIns = Tim_ManBoxInputNum( pManTime, i );
        nBoxOuts = Tim_ManBoxOutputNum( pManTime, i );
        vArray = Vec_WecEntry( vGroups, i );
        for ( k = 0; k < nBoxIns; k++ )
        {
            pObj = Gia_ManCo( p, curCo + k );
            iMfsId = Gia_ObjCopyArray( p, Gia_ObjId(p, pObj) );
            assert( iMfsId >= 0 );
            Vec_IntPush( vArray, iMfsId );
            Vec_IntWriteEntry( vGroupMap, iMfsId, Abc_Var2Lit(i,0) );
        }
        for ( k = 0; k < nBoxOuts; k++ )
        {
            pObj = Gia_ManCi( p, curCi + k );
            iMfsId = Gia_ObjCopyArray( p, Gia_ObjId(p, pObj) );
            assert( iMfsId >= 0 );
            Vec_IntPush( vArray, iMfsId );
            Vec_IntWriteEntry( vGroupMap, iMfsId, Abc_Var2Lit(i,1) );
        }
        curCo += nBoxIns;
        curCi += nBoxOuts;
    }
    curCo += nRealPos;
    assert( curCi == Gia_ManCiNum(p) );
    assert( curCo == Gia_ManCoNum(p) );

    // Opaque terminals and the register groups at the end of the box
    // list must survive even if unobserved. Other white boxes follow -b.
    vBoxKeep = Vec_IntStart( nBoxes );
    for ( i = 0; i < nBoxes; ++i )
        if ( Gia_MfsOpaque(p,i) || i >= Gia_ManNonRegBoxNum(p) )
            Vec_IntWriteEntry( vBoxKeep, i, 1 );
    if ( nBbOuts ) vBbOutLit = Vec_IntStartFull( nBbOuts );
    vBoxesLeft = Vec_IntAlloc( nBoxes );
    vMfsTopo = Sfm_NtkDfsKeep( pNtk, vGroups, vGroupMap, vBoxesLeft, fAllBoxes, NULL, vBoxKeep );
    Vec_IntUniqify( vBoxesLeft ); // reduce to sorted unique indices expected by the timing manager
    Vec_IntForEachEntry( vBoxesLeft, iBox, i )
        Vec_IntWriteEntry( vBoxKeep, iBox, 1 );
    assert( Vec_IntSize(vBoxesLeft) <= nBoxes );

    // start new GIA
    pNew = Gia_ManStart( Gia_ManObjNum(p) );
    pNew->pName = Abc_UtilStrsav( p->pName );
    pNew->pSpec = Abc_UtilStrsav( p->pSpec );

    // start mapping
    vMapping  = Vec_IntStart( Gia_ManObjNum(p) );
    vMapping2 = Vec_IntStart( 1 );
    // create const LUT
    Vec_IntWriteEntry( vMapping, 0, Vec_IntSize(vMapping2) );
    Vec_IntPush( vMapping2, 0 );
    Vec_IntPush( vMapping2, 0 );

    // map constant
    Vec_IntWriteEntry( vMfs2Gia, Gia_ObjCopyArray(p, 0), 0 );
    // map primary inputs (real ones and preserved box outputs)
    Gia_ManForEachCi( p, pObj, i )
    {
        int iCiId = Gia_ObjId( p, pObj );
        int iBox = pManTime ? Tim_ManBoxForCi( pManTime, Gia_ObjCioId(pObj) ) : -1;
        if ( iBox >= 0 && !Vec_IntEntry(vBoxKeep, iBox) )
        {
            Vec_IntWriteEntry( vMfs2Gia, Gia_ObjCopyArray(p, iCiId), -1 );
            continue;
        }
        iLitNew = Gia_ManAppendCi(pNew);
        Vec_IntWriteEntry( vMfs2Gia, Gia_ObjCopyArray(p, iCiId), iLitNew );
        if ( nBbOuts && iBox >= 0 && Gia_MfsOpaque(p, iBox) )
            Vec_IntWriteEntry( vBbOutLit, iBbOut++, iLitNew );
    }
    assert( iBbOut == nBbOuts );
    // map internal nodes
    vLeaves = Vec_IntAlloc( 6 );
    vCover = Vec_IntAlloc( 1 << 16 );
    vCoDrivers = Vec_IntStartFull( Gia_ManCoNum(p) );
    Vec_IntForEachEntry( vMfsTopo, iMfsId, i )
    {
        pTruth = Sfm_NodeReadTruth( pNtk, iMfsId );
        iGroup = Vec_IntEntry( vGroupMap, iMfsId );
        vArray = Sfm_NodeReadFanins( pNtk, iMfsId ); // belongs to pNtk
        // skip unreal inputs: the buffer from a black-box output to the CI
        // representing it; after resubstitution, an internal node may also
        // be driven by a black-box output alone and is handled below
        if ( iGroup >= 0 && Abc_LitIsCompl(iGroup) && Vec_IntSize(vArray) == 1 && Vec_IntEntry(vArray,0) < nBbOuts )
        {
            assert( vBbOutLit != NULL );
            iLitNew = Vec_IntEntry( vBbOutLit, Vec_IntEntry(vArray,0) );
            assert( iLitNew >= 0 );
            Vec_IntWriteEntry( vMfs2Gia, iMfsId, iLitNew );
            continue;
        }
        Vec_IntClear( vLeaves );
        Vec_IntForEachEntry( vArray, Fanin, k )
        {
            if ( Fanin < nBbOuts )
                iLitNew = Vec_IntEntry( vBbOutLit, Fanin );
            else
                iLitNew = Vec_IntEntry( vMfs2Gia, Fanin );
            assert( iLitNew >= 0 );
            Vec_IntPush( vLeaves, iLitNew );            
        }
        if ( iGroup == -1 ) // internal node
        {
            assert( Sfm_NodeReadUsed(pNtk, iMfsId) );
            if ( Gia_ObjLutIsMux(p, Vec_IntEntry(vMfs2Old, iMfsId)) )
            {
                int MapSize = Vec_IntSize(vMapping2);
                int nVarsNew;
                Abc_TtSimplify( pTruth, Vec_IntArray(vLeaves), Vec_IntSize(vLeaves), &nVarsNew );
                Vec_IntShrink( vLeaves, nVarsNew );
                Abc_TtFlipVar5( pTruth, Vec_IntSize(vLeaves) );
                iLitNew = Gia_ManFromIfLogicCreateLut( pNew, pTruth, vLeaves, vCover, vMapping, vMapping2 );
                Abc_TtFlipVar5( pTruth, Vec_IntSize(vLeaves) );
                if ( MapSize < Vec_IntSize(vMapping2) )
                {
                    assert( Vec_IntEntryLast(vMapping2) == Abc_Lit2Var(iLitNew) );
                    Vec_IntWriteEntry(vMapping2, Vec_IntSize(vMapping2)-1, -Abc_Lit2Var(iLitNew) );
                }
            }
            else
            {
                Abc_TtFlipVar5( pTruth, Vec_IntSize(vLeaves) );
                iLitNew = Gia_ManFromIfLogicCreateLut( pNew, pTruth, vLeaves, vCover, vMapping, vMapping2 );
                Abc_TtFlipVar5( pTruth, Vec_IntSize(vLeaves) );
            }
        }
        else if ( Abc_LitIsCompl(iGroup) ) // internal CI (box output)
        {
            iLitNew = Vec_IntEntry( vMfs2Gia, iMfsId );
            if ( iLitNew < 0 )
                continue;
        }
        else // internal CO
        {
            int iObjOld = Vec_IntEntry( vMfs2Old, iMfsId );
            int iCoIdx;
            assert( iObjOld >= 0 );
            assert( pTruth[0] == uTruthVar || pTruth[0] == ~uTruthVar );
            iLitNew = Abc_LitNotCond( Vec_IntEntry(vLeaves, 0), pTruth[0] == ~uTruthVar );
            iCoIdx = Gia_ObjCioId( Gia_ManObj(p, iObjOld) );
            Vec_IntWriteEntry( vCoDrivers, iCoIdx, iLitNew );
        }
        Vec_IntWriteEntry( vMfs2Gia, iMfsId, iLitNew );
    }
    Vec_IntFree( vCover );
    Vec_IntFree( vLeaves );

    // map primary outputs (internal box inputs followed by real POs)
    Gia_ManForEachCo( p, pObj, i )
    {
        if ( i < Gia_ManCoNum(p) - nRealPos )
        {
            iLitNew = Vec_IntEntry( vCoDrivers, i );
            if ( iLitNew == -1 )
                continue;
            Gia_ManAppendCo( pNew, iLitNew );
            continue;
        }
        iLitNew = Vec_IntEntry( vMfs2Gia, Gia_ObjCopyArray(p, Gia_ObjFaninId0p(p, pObj)) );
        assert( iLitNew >= 0 );
        Gia_ManAppendCo( pNew, Abc_LitNotCond(iLitNew, Gia_ObjFaninC0(pObj)) );
    }

    // finish mapping 
    if ( Vec_IntSize(vMapping) > Gia_ManObjNum(pNew) )
        Vec_IntShrink( vMapping, Gia_ManObjNum(pNew) );
    else
        Vec_IntFillExtra( vMapping, Gia_ManObjNum(pNew), 0 );
    assert( Vec_IntSize(vMapping) == Gia_ManObjNum(pNew) );
    Vec_IntForEachEntry( vMapping, iLitNew, i )
        if ( iLitNew > 0 )
            Vec_IntAddToEntry( vMapping, i, Gia_ManObjNum(pNew) );
    Vec_IntAppend( vMapping, vMapping2 );
    Vec_IntFree( vMapping2 );
    assert( pNew->vMapping == NULL );
    pNew->vMapping = vMapping;

    // Keeping every box preserves copy indices, holes and timing verbatim.
    if ( nBoxes && Vec_IntSize(vBoxesLeft) == nBoxes )
        Gie_ManDupMetadata( pNew, p );
    else
    {
        // create new timing manager and extra AIG
        if ( pManTime )
            pNew->pManTime = Gia_ManUpdateTimMan2( p, vBoxesLeft, 0 );
        // update extra STG
        if ( p->pAigExtra )
            pNew->pAigExtra = Gia_ManUpdateExtraAig2( p->pManTime, p->pAigExtra, vBoxesLeft );
        // duplicated flops
        if ( p->vRegClasses )
            pNew->vRegClasses = Vec_IntDup( p->vRegClasses );
        // duplicated initial state
        if ( p->vRegInits )
            pNew->vRegInits = Vec_IntDup( p->vRegInits );
        pNew->nAnd2Delay = p->nAnd2Delay;

    }

    // cleanup
    Vec_WecFree( vGroups );
    Vec_IntFree( vMfsTopo );
    Vec_IntFree( vGroupMap );
    Vec_IntFree( vMfs2Gia );
    Vec_IntFree( vMfs2Old );
    Vec_IntFree( vBoxesLeft );
    Vec_IntFree( vBoxKeep );
    Vec_IntFree( vCoDrivers );
    Vec_IntFreeP( &vBbOutLit );
    return pNew;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Gia_ManPerformMfsTimed( Gia_Man_t * p, Sfm_Par_t * pPars, abctime Deadline )
{
    Sfm_Ntk_t * pNtk;
    Gia_Man_t * pNew;
    int nFaninMax, nNodes = 0;
    assert( Gia_ManRegNum(p) == 0 );
    assert( p->vMapping != NULL );
    // count fanouts
    nFaninMax = Gia_ManLutSizeMax( p );
    if ( nFaninMax > 15 )
    {
        Abc_Print( 1, "Currently \"&mfs\" cannot process the network containing nodes with more than 15 fanins.\n" );
        return NULL;
    }
    // collect information
    pNtk = Gia_ManExtractMfs( p );
    // perform optimization
    nNodes = Sfm_NtkPerformTimed( pNtk, pPars, Deadline );
    if ( nNodes == 0 )
    {
        if ( p->pManTime )
            Abc_Print( 1, "The network is not changed by \"&mfs\".\n" );
        pNew = Gia_ManDup( p );
        pNew->vMapping = Vec_IntDup( p->vMapping );
        Gia_ManTransferTiming( pNew, p );
    }
    else
    {
        pNew = Gia_ManInsertMfs( p, pNtk, pPars->fAllBoxes );
        if( pPars->fVerbose )
            Abc_Print( 1, "The network has %d nodes changed by \"&mfs\".\n", nNodes );
        // check integrity
        //Gia_ManCheckIntegrityWithBoxes( pNew );
    }
    Sfm_NtkFree( pNtk );
    return pNew;
}

/**Function*************************************************************

  Synopsis    [Optimizes a LUT cover using the supplied MFS parameters.]

***********************************************************************/
Gia_Man_t * Gia_ManPerformMfs( Gia_Man_t * p, Sfm_Par_t * pPars )
{
    return Gia_ManPerformMfsTimed(p, pPars, 0);
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
