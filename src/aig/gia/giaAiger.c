/**CFile****************************************************************

  FileName    [giaAiger.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Procedures to read/write binary AIGER format developed by
  Armin Biere, Johannes Kepler University (http://fmv.jku.at/)]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: giaAiger.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include "gia.h"
#include "misc/tim/tim.h"
#include "base/main/main.h"
#include "map/if/if.h"

ABC_NAMESPACE_IMPL_START

#define XAIG_VERBOSE 0

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    []

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Gia_FileFixName( char * pFileName )
{
    char * pName;
    for ( pName = pFileName; *pName; pName++ )
        if ( *pName == '>' )
            *pName = '\\';
}
char * Gia_FileNameGeneric( char * FileName )
{
    char * pDot, * pRes;
    pRes = Abc_UtilStrsav( FileName );
    if ( (pDot = strrchr( pRes, '.' )) )
        *pDot = 0;
    return pRes;
}
int Gia_FileSize( char * pFileName )
{
    FILE * pFile;
    int nFileSize;
    pFile = fopen( pFileName, "r" );
    if ( pFile == NULL )
    {
        printf( "Gia_FileSize(): The file is unavailable (absent or open).\n" );
        return 0;
    }
    fseek( pFile, 0, SEEK_END );  
    nFileSize = ftell( pFile ); 
    fclose( pFile );
    return nFileSize;
}
void Gia_FileWriteBufferSize( FILE * pFile, int nSize )
{
    unsigned char Buffer[5];
    Gia_AigerWriteInt( Buffer, nSize );
    fwrite( Buffer, 1, 4, pFile );
}

/**Function*************************************************************

  Synopsis    [Create the array of literals to be written.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Int_t * Gia_AigerCollectLiterals( Gia_Man_t * p )
{
    Vec_Int_t * vLits;
    Gia_Obj_t * pObj;
    int i;
    vLits = Vec_IntAlloc( Gia_ManPoNum(p) );
    Gia_ManForEachRi( p, pObj, i )
        Vec_IntPush( vLits, Gia_ObjFaninLit0p(p, pObj) );
    Gia_ManForEachPo( p, pObj, i )
        Vec_IntPush( vLits, Gia_ObjFaninLit0p(p, pObj) );
    return vLits;
}
Vec_Int_t * Gia_AigerReadLiterals( unsigned char ** ppPos, int nEntries )
{
    Vec_Int_t * vLits;
    int Lit, LitPrev, Diff, i;
    vLits = Vec_IntAlloc( nEntries );
    LitPrev = Gia_AigerReadUnsigned( ppPos );
    Vec_IntPush( vLits, LitPrev );
    for ( i = 1; i < nEntries; i++ )
    {
//        Diff = Lit - LitPrev;
//        Diff = (Lit < LitPrev)? -Diff : Diff;
//        Diff = ((2 * Diff) << 1) | (int)(Lit < LitPrev);
        Diff = Gia_AigerReadUnsigned( ppPos );
        Diff = (Diff & 1)? -(Diff >> 1) : Diff >> 1;
        Lit  = Diff + LitPrev;
        Vec_IntPush( vLits, Lit );
        LitPrev = Lit;
    }
    return vLits;
}
Vec_Str_t * Gia_AigerWriteLiterals( Vec_Int_t * vLits )
{
    Vec_Str_t * vBinary;
    int Pos = 0, Lit, LitPrev, Diff, i;
    vBinary = Vec_StrAlloc( 2 * Vec_IntSize(vLits) );
    LitPrev = Vec_IntEntry( vLits, 0 );
    Pos = Gia_AigerWriteUnsignedBuffer( (unsigned char *)Vec_StrArray(vBinary), Pos, LitPrev ); 
    Vec_IntForEachEntryStart( vLits, Lit, i, 1 )
    {
        Diff = Lit - LitPrev;
        Diff = (Lit < LitPrev)? -Diff : Diff;
        Diff = (Diff << 1) | (int)(Lit < LitPrev);
        Pos = Gia_AigerWriteUnsignedBuffer( (unsigned char *)Vec_StrArray(vBinary), Pos, Diff );
        LitPrev = Lit;
        if ( Pos + 10 > vBinary->nCap )
            Vec_StrGrow( vBinary, vBinary->nCap+1 );
    }
    vBinary->nSize = Pos;
/*
    // verify
    {
        extern Vec_Int_t * Gia_AigerReadLiterals( char ** ppPos, int nEntries );
        char * pPos = Vec_StrArray( vBinary );
        Vec_Int_t * vTemp = Gia_AigerReadLiterals( &pPos, Vec_IntSize(vLits) );
        for ( i = 0; i < Vec_IntSize(vLits); i++ )
        {
            int Entry1 = Vec_IntEntry(vLits,i);
            int Entry2 = Vec_IntEntry(vTemp,i);
            assert( Entry1 == Entry2 );
        }
        Vec_IntFree( vTemp );
    }
*/
    return vBinary;
}

/**Function*************************************************************

  Synopsis    [Updates a decoded cell cover after constraint or reset normalization.]

  Description [These rewrites can change CI polarity and reorder or complement
  outputs. Reset expansion for unknown initial values introduces unmapped logic.]

***********************************************************************/
static int Gia_AigerUpdateCellMapping( Gia_Man_t * p, Vec_Int_t * vFileIds, int nCis, int nAnds )
{
    Gia_Obj_t * pObj;
    int i, k, Lit, Fan;
    if ( Gia_ManCiNum(p) != nCis || Gia_ManAndNum(p) != nAnds )
        return 0;
    // The record offsets refer to the original CI and AND IDs.
    for ( i = 1; i <= nCis+nAnds; ++i )
    {
        int Copy = Vec_IntEntry(vFileIds, i);
        if ( Copy != Abc_Var2Lit(i, 0) && !(i <= nCis && Copy == Abc_Var2Lit(i, 1)) )
            return 0;
        if ( Abc_LitIsCompl(Copy) )
            Vec_IntWriteEntry(p->vCellMapping, Abc_Var2Lit(i, 1), 0);
    }
    Gia_ManForEachCell( p, Lit )
    {
        if ( Gia_ObjIsCellInv(p, Lit) ) continue;
        Gia_CellForEachFanin( p, Lit, Fan, k )
            if ( Abc_LitIsCompl(Vec_IntEntry(vFileIds, Abc_Lit2Var(Fan))) )
            {
                Gia_ObjCellFanins(p, Lit)[k] = Abc_LitNot(Fan);
                if ( !Abc_LitIsCompl(Fan) )
                    Vec_IntWriteEntry(p->vCellMapping, Abc_LitNot(Fan), -1);
            }
    }
    // An inverted constraint or register input may need the other phase
    // of a cell already in the cover.
    Gia_ManForEachCo( p, pObj, i )
    {
        Lit = Gia_ObjFaninLit0p(p, pObj);
        if ( Lit < 2 || Gia_ObjIsCell(p, Lit) ||
             (!Abc_LitIsCompl(Lit) && Gia_ObjIsCi(Gia_ObjFanin0(pObj))) )
            continue;
        if ( !Gia_ObjIsCi(Gia_ObjFanin0(pObj)) && !Gia_ObjIsCell(p, Abc_LitNot(Lit)) )
            return 0;
        Vec_IntWriteEntry(p->vCellMapping, Lit, -1);
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Reads the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Gia_AigerReadFromMemoryInt( char * pContents, int nFileSize, int fGiaSimple, int fSkipStrash, int fCheck, int fBadOnly, Vec_Int_t ** pvFileIds )
{
    Gia_Man_t * pNew, * pTemp;
    Vec_Ptr_t * vNamesIn = NULL, * vNamesOut = NULL, * vNamesRegIn = NULL, * vNamesRegOut = NULL, * vNamesNode = NULL;
    Vec_Int_t * vLits = NULL, * vPoTypes = NULL;
    Vec_Int_t * vNodes, * vDrivers, * vInits = NULL;
    Vec_Int_t * vFileIds = NULL, * vCellMapping = NULL;
    int iObj, iNode0, iNode1, fHieOnly = 0, fUpdateCellMapping = 0;
    int nTotal, nInputs, nOutputs, nLatches, nAnds, nSkip, i;
    int nBad = 0, nConstr = 0, nJust = 0, nFair = 0;
    unsigned char * pDrivers, * pSymbols, * pCur, * pCellData = NULL, * pCellEnd = NULL;
    unsigned uLit0, uLit1, uLit;

    // read the parameters (M I L O A + B C J F)
    pCur = (unsigned char *)pContents;         while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of objects
    nTotal = atoi( (const char *)pCur );    while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of inputs
    nInputs = atoi( (const char *)pCur );   while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of latches
    nLatches = atoi( (const char *)pCur );  while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of outputs
    nOutputs = atoi( (const char *)pCur );  while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of nodes
    nAnds = atoi( (const char *)pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
    if ( *pCur == ' ' )
    {
//        assert( nOutputs == 0 );
        // read the number of properties
        pCur++;
        nBad = atoi( (const char *)pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nBad;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nConstr = atoi( (const char *)pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nConstr;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nJust = atoi( (const char *)pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nJust;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nFair = atoi( (const char *)pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nFair;
    }
    if ( *pCur != '\n' )
    {
        fprintf( stdout, "The parameter line is in a wrong format.\n" );
        return NULL;
    }
    pCur++;

    // check the parameters
    if ( nTotal != nInputs + nLatches + nAnds )
    {
        fprintf( stdout, "The number of objects does not match.\n" );
        return NULL;
    }
    if ( nJust || nFair )
    {
        fprintf( stdout, "Reading AIGER files with liveness properties is currently not supported.\n" );
        return NULL;
    }

    if ( nConstr )
    {
        if ( nConstr == 1 )
            fprintf( stdout, "Warning: The last output is interpreted as a constraint.\n" );
        else
            fprintf( stdout, "Warning: The last %d outputs are interpreted as constraints.\n", nConstr );
    }

    // allocate the empty AIG
    pNew = Gia_ManStart( nTotal + nLatches + nOutputs + 1 );
    pNew->nConstrs = nConstr;
    pNew->fGiaSimple = fGiaSimple;

    // prepare the array of nodes
    vNodes = Vec_IntAlloc( 1 + nTotal );
    Vec_IntPush( vNodes, 0 );

    // create the PIs
    for ( i = 0; i < nInputs + nLatches; i++ )
    {
        iObj = Gia_ManAppendCi(pNew);    
        Vec_IntPush( vNodes, iObj );
    }

    // remember the beginning of latch/PO literals
    pDrivers = pCur;
    if ( pContents[3] == ' ' ) // standard AIGER
    {
        // scroll to the beginning of the binary data
        for ( i = 0; i < nLatches + nOutputs; )
            if ( *pCur++ == '\n' )
                i++;
    }
    else // modified AIGER
    {
        vLits = Gia_AigerReadLiterals( &pCur, nLatches + nOutputs );
    }

    // create the AND gates
    if ( !fGiaSimple && !fSkipStrash )
        Gia_ManHashAlloc( pNew );
    for ( i = 0; i < nAnds; i++ )
    {
        uLit = ((i + 1 + nInputs + nLatches) << 1);
        uLit1 = uLit  - Gia_AigerReadUnsigned( &pCur );
        uLit0 = uLit1 - Gia_AigerReadUnsigned( &pCur );
//        assert( uLit1 > uLit0 );
        iNode0 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit0 >> 1), uLit0 & 1 );
        iNode1 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit1 >> 1), uLit1 & 1 );
        assert( Vec_IntSize(vNodes) == i + 1 + nInputs + nLatches );
        if ( !fGiaSimple && fSkipStrash )
        {
            if ( iNode0 == iNode1 )
                Vec_IntPush( vNodes, Gia_ManAppendBuf(pNew, iNode0) );
            else
                Vec_IntPush( vNodes, Gia_ManAppendAnd(pNew, iNode0, iNode1) );
        }
        else
            Vec_IntPush( vNodes, Gia_ManHashAnd(pNew, iNode0, iNode1) );
    }
    if ( !fGiaSimple && !fSkipStrash )
        Gia_ManHashStop( pNew );

    // remember the place where symbols begin
    pSymbols = pCur;

    // read the latch driver literals
    vDrivers = Vec_IntAlloc( nLatches + nOutputs );
    if ( pContents[3] == ' ' ) // standard AIGER
    {
        vInits = Vec_IntAlloc( nLatches );
        pCur = pDrivers;
        for ( i = 0; i < nLatches; i++ )
        {
            uLit0 = atoi( (char *)pCur );   
            while ( *pCur != ' ' && *pCur != '\n' ) 
                pCur++;
            if ( *pCur == ' ' )
            {
                pCur++;
                Vec_IntPush( vInits, atoi( (char *)pCur ) );
                while ( *pCur++ != '\n' );
            }
            else
            {
                pCur++;
                Vec_IntPush( vInits, 0 );
            }
            iNode0 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Vec_IntPush( vDrivers, iNode0 );
        }
        // read the PO driver literals
        for ( i = 0; i < nOutputs; i++ )
        {
            uLit0 = atoi( (char *)pCur );   while ( *pCur++ != '\n' );
            iNode0 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Vec_IntPush( vDrivers, iNode0 );
        }

    }
    else
    {
        // read the latch driver literals
        for ( i = 0; i < nLatches; i++ )
        {
            uLit0 = Vec_IntEntry( vLits, i );
            iNode0 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Vec_IntPush( vDrivers, iNode0 );
        }
        // read the PO driver literals
        for ( i = 0; i < nOutputs; i++ )
        {
            uLit0 = Vec_IntEntry( vLits, i+nLatches );
            iNode0 = Abc_LitNotCond( Vec_IntEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Vec_IntPush( vDrivers, iNode0 );
        }
        Vec_IntFree( vLits );
    }

    // The file lists ordinary outputs before bad properties and constraints.
    nSkip = fBadOnly && nBad ? nOutputs - nBad - nConstr : 0;
    for ( i = nSkip; i < nOutputs; i++ )
        Gia_ManAppendCo( pNew, Vec_IntEntry(vDrivers, nLatches + i) );
    nOutputs -= nSkip;
    for ( i = 0; i < nLatches; i++ )
        Gia_ManAppendCo( pNew, Vec_IntEntry(vDrivers, i) );
    Vec_IntFree( vDrivers );

    // create the latches
    Gia_ManSetRegNum( pNew, nLatches );
    if ( pvFileIds )
    {
        vFileIds = vNodes;
        vNodes = NULL;
        for ( i = 0; i < Gia_ManCoNum(pNew); i++ )
            Vec_IntPush( vFileIds, Gia_Obj2Lit(pNew, Gia_ManCo(pNew, i)) );
    }
    else if ( !fGiaSimple && !fSkipStrash )
        Vec_IntFreeP( &vNodes );

    // read signal names if they are of the special type
    pCur = pSymbols;
    if ( pCur < (unsigned char *)pContents + nFileSize )
    {
        int fReadNames = 1;
        if ( fReadNames )
        {
            int fError = 0;
            while ( !fError && pCur < (unsigned char *)pContents + nFileSize )
            {
                int iTerm;
                char * pType = (char *)pCur;
                char * pName = NULL;
                // A constraint symbol starts with c and a digit. A bare c starts the comments.
                if ( *pCur == 'c' && (pCur + 1 == (unsigned char *)pContents + nFileSize || pCur[1] < '0' || pCur[1] > '9') )
                    break;
                if ( *pCur != 'i' && *pCur != 'o' && *pCur != 'b' && *pCur != 'c' && *pCur != 'l' && *pCur != 'n' )
                {
                    fError = 1;
                    break;
                }
                // get terminal number
                iTerm = atoi( (char *)++pCur );  while ( *pCur++ != ' ' );
                // skip spaces
                while ( *pCur == ' ' )
                    pCur++;
                // skip till the end of line
                for ( pName = (char *)pCur; *pCur && *pCur != '\n'; pCur++ );
                if ( *pCur == '\n' )
                    *pCur = 0;
                // save the name
                if ( *pType == 'i' )
                {
                    if ( vNamesIn == NULL )
                        vNamesIn = Vec_PtrStart( nInputs );
                    if ( Vec_PtrSize(vNamesIn) <= iTerm )
                    {
                        fError = 1;
                        break;
                    }
                    Vec_PtrWriteEntry( vNamesIn, iTerm, Abc_UtilStrsav(pName) );
                }
                else if ( *pType == 'o' || *pType == 'b' || *pType == 'c' )
                {
                    if ( *pType == 'o' && nSkip )
                    {
                        pCur++;
                        continue;
                    }
                    if ( *pType == 'b' )
                        iTerm += nOutputs - nBad - nConstr;
                    if ( *pType == 'c' )
                        iTerm += nOutputs - nConstr;
                    if ( vNamesOut == NULL )
                        vNamesOut = Vec_PtrStart( nOutputs );
                    if ( Vec_PtrSize(vNamesOut) <= iTerm )
                    {
                        fError = 1;
                        break;
                    }
                    Vec_PtrWriteEntry( vNamesOut, iTerm,  Abc_UtilStrsav(pName) );
                }
                else if ( *pType == 'l' )
                {
                    if ( vNamesRegIn == NULL )
                        vNamesRegIn = Vec_PtrStart( nLatches );
                    if ( vNamesRegOut == NULL )
                        vNamesRegOut = Vec_PtrStart( nLatches );
                    if ( Vec_PtrSize(vNamesRegIn) <= iTerm )
                    {
                        fError = 1;
                        break;
                    }
                    Vec_PtrWriteEntry( vNamesRegIn,  iTerm, Abc_UtilStrsavTwo(pName, (char *)"_in") );
                    Vec_PtrWriteEntry( vNamesRegOut, iTerm, Abc_UtilStrsav(pName) );
                }
                else if ( *pType == 'n' )
                {
                    if ( Vec_IntSize(&pNew->vHTable) != 0 )
                    {
                        printf( "Structural hashing should be disabled to read internal nodes names.\n" );
                        fError = 1;
                        break;
                    }
                    if ( vNamesNode == NULL )
                        vNamesNode = Vec_PtrStart( Gia_ManObjNum(pNew) );
                    Vec_PtrWriteEntry( vNamesNode, iTerm, Abc_UtilStrsav(pName) );
                }
                else
                {
                    fError = 1;
                    break;
                }
                pCur++;
            }
            if ( fError )
            {
                printf( "Error occurred when reading signal names. Signal names ignored.\n" );
                if ( vNamesIn ) Vec_PtrFreeFree( vNamesIn ), vNamesIn = NULL;
                if ( vNamesOut ) Vec_PtrFreeFree( vNamesOut ), vNamesOut = NULL;
                if ( vNamesRegIn ) Vec_PtrFreeFree( vNamesRegIn ), vNamesRegIn = NULL;
                if ( vNamesRegOut ) Vec_PtrFreeFree( vNamesRegOut ), vNamesRegOut = NULL;
                if ( vNamesNode )    Vec_PtrFreeFree( vNamesNode ),    vNamesNode = NULL;
            }
        }
        else
        {
        int fBreakUsed = 0;
        unsigned char * pCurOld = pCur;
        pNew->vUserPiIds = Vec_IntStartFull( nInputs );
        pNew->vUserPoIds = Vec_IntStartFull( nOutputs );
        pNew->vUserFfIds = Vec_IntStartFull( nLatches );
        while ( pCur < (unsigned char *)pContents + nFileSize && *pCur != 'c' )
        {
            int iTerm;
            char * pType = (char *)pCur;
            // check terminal type
            if ( *pCur != 'i' && *pCur != 'o' && *pCur != 'l'  )
            {
//                fprintf( stdout, "Wrong terminal type.\n" );
                fBreakUsed = 1;
                break;
            }
            // get terminal number
            iTerm = atoi( (char *)++pCur );  while ( *pCur++ != ' ' );
            // skip spaces
            while ( *pCur == ' ' )
                pCur++;
            // decode the user numbers:
            // flops are named: @l<num>
            // PIs are named: @i<num>
            // POs are named: @o<num>
            if ( *pCur++ != '@' )
            {
                fBreakUsed = 1;
                break;
            }
            if ( *pCur == 'i' && *pType == 'i' )
                Vec_IntWriteEntry( pNew->vUserPiIds, iTerm, atoi((char *)pCur+1) );
            else if ( *pCur == 'o' && *pType == 'o' )
                Vec_IntWriteEntry( pNew->vUserPoIds, iTerm, atoi((char *)pCur+1) );
            else if ( *pCur == 'l' && *pType == 'l' )
                Vec_IntWriteEntry( pNew->vUserFfIds, iTerm, atoi((char *)pCur+1) );
            else
            {
                fprintf( stdout, "Wrong name format.\n" );
                fBreakUsed = 1;
                break;
            }
            // skip digits
            while ( *pCur++ != '\n' );
        }
        // in case of abnormal termination, remove the arrays
        if ( fBreakUsed )
        {
            unsigned char * pName;
            int Entry, nInvars, nConstr, iTerm;

            Vec_Int_t * vPoNames = Vec_IntStartFull( nOutputs );

            Vec_IntFreeP( &pNew->vUserPiIds );
            Vec_IntFreeP( &pNew->vUserPoIds );
            Vec_IntFreeP( &pNew->vUserFfIds );

            // try to figure out signal names
            fBreakUsed = 0;
            pCur = (unsigned char *)pCurOld;
            while ( pCur < (unsigned char *)pContents + nFileSize && *pCur != 'c' )
            {
                // get the terminal type
                if ( *pCur == 'i' || *pCur == 'l' )
                {
                    // skip till the end of the line
                    while ( *pCur++ != '\n' );
                    *(pCur-1) = 0;
                    continue;
                }
                if ( *pCur != 'o' )
                {
//                    fprintf( stdout, "Wrong terminal type.\n" );
                    fBreakUsed = 1;
                    break;
                }
                // get the terminal number
                iTerm = atoi( (char *)++pCur );  while ( *pCur++ != ' ' );
                // get the node
                if ( iTerm < 0 || iTerm >= nOutputs )
                {
                    fprintf( stdout, "The output number (%d) is out of range.\n", iTerm );
                    fBreakUsed = 1;
                    break;
                }
                if ( Vec_IntEntry(vPoNames, iTerm) != ~0 )
                {
                    fprintf( stdout, "The output number (%d) is listed twice.\n", iTerm );
                    fBreakUsed = 1;
                    break;
                }

                // get the name
                pName = pCur;          while ( *pCur++ != '\n' );
                *(pCur-1) = 0;
                // assign the name
                Vec_IntWriteEntry( vPoNames, iTerm, pName - (unsigned char *)pContents );
            } 

            // check that all names are assigned
            if ( !fBreakUsed )
            {
                nInvars = nConstr = 0;
                vPoTypes = Vec_IntStart( Gia_ManPoNum(pNew) );
                Vec_IntForEachEntry( vPoNames, Entry, i )
                {
                    if ( Entry == ~0 )
                        continue;
                    if ( strncmp( pContents+Entry, "constraint:", 11 ) == 0 )
                    {
                        Vec_IntWriteEntry( vPoTypes, i, 1 );
                        nConstr++;
                    }
                    if ( strncmp( pContents+Entry, "invariant:", 10 ) == 0 )
                    {
                        Vec_IntWriteEntry( vPoTypes, i, 2 );
                        nInvars++;
                    }
                }
                if ( nConstr )
                    fprintf( stdout, "Recognized and added %d constraints.\n", nConstr );
                if ( nInvars )
                    fprintf( stdout, "Recognized and skipped %d invariants.\n", nInvars );
                if ( nConstr == 0 && nInvars == 0 )
                    Vec_IntFreeP( &vPoTypes );
            }
            Vec_IntFree( vPoNames );
        }
        }
    }


    // check if there are other types of information to read
    if ( pCur + 1 < (unsigned char *)pContents + nFileSize && *pCur == 'c' )
    {
        int fVerbose = XAIG_VERBOSE;
        Vec_Str_t * vStr;
        unsigned char * pCurTemp;
        pCur++;
        // skip new line if present
//        if ( *pCur == '\n' )
//            pCur++;
        while ( pCur < (unsigned char *)pContents + nFileSize )
        {
            // read extra AIG
            if ( *pCur == 'a' )
            {
                pCur++;
                vStr = Vec_StrStart( Gia_AigerReadInt(pCur) );             pCur += 4;
                memcpy( Vec_StrArray(vStr), pCur, (size_t)Vec_StrSize(vStr) );
                pCur += Vec_StrSize(vStr);
                pNew->pAigExtra = Gia_AigerReadFromMemory( Vec_StrArray(vStr), Vec_StrSize(vStr), 0, 0, 0 );
                Vec_StrFree( vStr );
                if ( fVerbose ) printf( "Finished reading extension \"a\".\n" );
            }
            // read number of constraints
            else if ( *pCur == 'c' )
            {
                pCur++;
                assert( Gia_AigerReadInt(pCur) == 4 );                     pCur += 4;
                pNew->nConstrs = Gia_AigerReadInt( pCur );                 pCur += 4;
                if ( fVerbose ) printf( "Finished reading extension \"c\".\n" );
            }
            // read delay information
            else if ( *pCur == 'd' )
            {
                pCur++;
                assert( Gia_AigerReadInt(pCur) == 4 );                     pCur += 4;
                pNew->nAnd2Delay = Gia_AigerReadInt(pCur);                 pCur += 4;
                if ( fVerbose ) printf( "Finished reading extension \"d\".\n" );
            }
            else if ( *pCur == 'i' )
            {
                pCur++;
                nInputs = Gia_AigerReadInt(pCur)/4;                        pCur += 4;
                int nPiFf = Gia_ManPiNum(pNew) + Gia_ManRegNum(pNew);
                if ( nInputs > nPiFf ) { 
                    printf( "Warning: Timing info size (%d) exceeds PIs+FFs (%d). Using first %d values.\n", nInputs, nPiFf, nPiFf ); 
                    nInputs = nPiFf; 
                }
                else if ( nInputs > Gia_ManPiNum(pNew) && nInputs < nPiFf ) { 
                    printf( "Warning: Timing info size (%d) is between PIs (%d) and PIs+FFs (%d). Using first %d values.\n", nInputs, Gia_ManPiNum(pNew), nPiFf, Gia_ManPiNum(pNew) ); 
                    nInputs = Gia_ManPiNum(pNew); 
                }
                pNew->vInArrs  = Vec_FltStart( nInputs );
                memcpy( Vec_FltArray(pNew->vInArrs),  pCur, (size_t)4*nInputs );   pCur += 4*nInputs;
                if ( fVerbose ) printf( "Finished reading extension \"i\".\n" );
            }
            else if ( *pCur == 'o' )
            {
                pCur++;
                nOutputs = Gia_AigerReadInt(pCur)/4;                       pCur += 4;
                int nPoFf = Gia_ManPoNum(pNew) + Gia_ManRegNum(pNew);
                if ( nOutputs > nPoFf ) { 
                    printf( "Warning: Required time size (%d) exceeds POs+FFs (%d). Using first %d values.\n", nOutputs, nPoFf, nPoFf ); 
                    nOutputs = nPoFf; 
                }
                else if ( nOutputs > Gia_ManPoNum(pNew) && nOutputs < nPoFf ) { 
                    printf( "Warning: Required time size (%d) is between POs (%d) and POs+FFs (%d). Using first %d values.\n", nOutputs, Gia_ManPoNum(pNew), nPoFf, Gia_ManPoNum(pNew) ); 
                    nOutputs = Gia_ManPoNum(pNew); 
                }
                pNew->vOutReqs  = Vec_FltStart( nOutputs );
                memcpy( Vec_FltArray(pNew->vOutReqs),  pCur, (size_t)4*nOutputs ); pCur += 4*nOutputs;
                // Convert -1.0 back to TIM_ETERNITY for internal use
                {
                    float * pArr = Vec_FltArray(pNew->vOutReqs);
                    int i;
                    for ( i = 0; i < nOutputs; i++ )
                        if ( pArr[i] < 0 )
                            pArr[i] = TIM_ETERNITY;
                }
                if ( fVerbose ) printf( "Finished reading extension \"o\".\n" );
            }
            // read equivalence classes
            //else if ( *pCur == 'e' )
            //{
            //    extern Gia_Rpr_t * Gia_AigerReadEquivClasses( unsigned char ** ppPos, int nSize );
            //    pCur++;
            //    pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;              pCur += 4;
            //    pNew->pReprs = Gia_AigerReadEquivClasses( &pCur, Gia_ManObjNum(pNew) );
            //    pNew->pNexts = Gia_ManDeriveNexts( pNew );
            //    assert( pCur == pCurTemp );
            //    if ( fVerbose ) printf( "Finished reading extension \"e\".\n" );
            //}
            // read flop classes
            else if ( *pCur == 'f' )
            {
                int i, nRegs;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                nRegs = Gia_AigerReadInt(pCur);                         pCur += 4;
                //nRegs = (pCurTemp - pCur)/4;
                pNew->vFlopClasses = Vec_IntAlloc( nRegs );
                for ( i = 0; i < nRegs; i++ )
                    Vec_IntPush( pNew->vFlopClasses, Gia_AigerReadInt(pCur) ), pCur += 4;
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"f\".\n" );
            }
            // read gate classes
            else if ( *pCur == 'g' )
            {
                pCur++;
                assert( Gia_AigerReadInt(pCur) == 4*Gia_ManObjNum(pNew) );   pCur += 4;
                pNew->vGateClasses  = Vec_IntStart( Gia_ManObjNum(pNew) );
                memcpy( Vec_IntArray(pNew->vGateClasses),  pCur, (size_t)4*Gia_ManObjNum(pNew) );   pCur += 4*Gia_ManObjNum(pNew);
                if ( fVerbose ) printf( "Finished reading extension \"g\".\n" );
            }
            // read hierarchy information
            else if ( *pCur == 'h' )
            {
                pCur++;
                vStr = Vec_StrStart( Gia_AigerReadInt(pCur) );          pCur += 4;
                memcpy( Vec_StrArray(vStr), pCur, (size_t)Vec_StrSize(vStr) );
                pCur += Vec_StrSize(vStr);
                pNew->pManTime = Tim_ManLoad( vStr, 1 );
                Vec_StrFree( vStr );
                fHieOnly = 1;
                if ( fVerbose ) printf( "Finished reading extension \"h\".\n" );
            }
            // read packing
            else if ( *pCur == 'k' )
            {
                extern Vec_Int_t * Gia_AigerReadPacking( unsigned char ** ppPos, int nSize );
                int nSize;
                pCur++;
                nSize = Gia_AigerReadInt(pCur);
                pCurTemp = pCur + nSize + 4;                            pCur += 4;
                pNew->vPacking = Gia_AigerReadPacking( &pCur, nSize ); 
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"k\".\n" );
            }
            // read mapping
            else if ( *pCur == 'm' )
            {
                extern Vec_Int_t * Gia_AigerReadMappingDoc( unsigned char ** ppPos, int nObjs );
                unsigned char * end = (unsigned char *)pContents + nFileSize;
                int nSize;
                if ( end - ++pCur < 4 ) break;
                nSize = Gia_AigerReadInt(pCur); pCur += 4;
                if ( nSize < 8 || nSize > end - pCur ) break;
                // LUT roots and leaves refer to object IDs in the file.
                if ( (fSkipStrash || fGiaSimple) && Gia_ManAndNum(pNew) == nAnds )
                {
                    pCurTemp = pCur + nSize;
                    pNew->vMapping = Gia_AigerReadMappingDoc( &pCur, Gia_ManObjNum(pNew) );
                    assert( pCur == pCurTemp );
                }
                else
                {
                    pCur += nSize;
                    Abc_Print( 0, "Structural hashing enabled while reading AIGER invalidated the mapping.  Consider using \"&r -s\".\n" );
                }
                if ( fVerbose ) printf( "Finished reading extension \"m\".\n" );
            }
            // Named standard-cell mapping. The file literals must have their original IDs.
            else if ( *pCur == 'M' )
            {
                unsigned char * end = (unsigned char *)pContents + nFileSize;
                int nSize;
                if ( end - ++pCur < 4 ) break;
                nSize = Gia_AigerReadInt(pCur); pCur += 4;
                if ( nSize < 0 || nSize > end - pCur ) break;
                if ( fSkipStrash || fGiaSimple )
                {
                    pCellData = pCur;
                    pCellEnd = pCur+nSize;
                }
                pCur += nSize;
            }
            // read model name
            else if ( *pCur == 'n' )
            {
                pCur++;
                if ( (*pCur >= 'a' && *pCur <= 'z') || (*pCur >= 'A' && *pCur <= 'Z') || (*pCur >= '0' && *pCur <= '9') )
                {
                    ABC_FREE( pNew->pName );
                    pNew->pName = Abc_UtilStrsav( (char *)pCur );       pCur += strlen(pNew->pName) + 1;
                }
                else
                {
                    pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;       pCur += 4;
                    ABC_FREE( pNew->pName );
                    pNew->pName = Abc_UtilStrsav( (char *)pCur );       pCur += strlen(pNew->pName) + 1;
                    assert( pCur == pCurTemp );
                }
            }
            // read placement
            else if ( *pCur == 'p' )
            {
                Gia_Plc_t * pPlacement;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                pPlacement = ABC_ALLOC( Gia_Plc_t, Gia_ManObjNum(pNew) );
                memcpy( pPlacement, pCur, (size_t)4*Gia_ManObjNum(pNew) );      pCur += 4*Gia_ManObjNum(pNew);
                assert( pCur == pCurTemp );
                pNew->pPlacement = pPlacement;
                if ( fVerbose ) printf( "Finished reading extension \"p\".\n" );
            }
            // read register classes
            else if ( *pCur == 'r' )
            {
                int i, nRegs;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                nRegs = Gia_AigerReadInt(pCur);                         pCur += 4;
                //nRegs = (pCurTemp - pCur)/4;
                pNew->vRegClasses = Vec_IntAlloc( nRegs );
                for ( i = 0; i < nRegs; i++ )
                    Vec_IntPush( pNew->vRegClasses, Gia_AigerReadInt(pCur) ), pCur += 4;
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"r\".\n" );
            }
            // read register inits
            else if ( *pCur == 's' )
            {
                int i, nRegs;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                nRegs = Gia_AigerReadInt(pCur);                         pCur += 4;
                pNew->vRegInits = Vec_IntAlloc( nRegs );
                for ( i = 0; i < nRegs; i++ )
                    Vec_IntPush( pNew->vRegInits, Gia_AigerReadInt(pCur) ), pCur += 4;
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"s\".\n" );
            }
            // read configuration data
            else if ( *pCur == 'b' )
            {
                int nSize;
                pCur++;
                nSize = Gia_AigerReadInt(pCur);
                pCurTemp = pCur + nSize + 4;                            pCur += 4;
                pNew->pCellStr = Abc_UtilStrsav( (char*)pCur );         pCur += strlen((char*)pCur) + 1;
                nSize = nSize - strlen(pNew->pCellStr) - 1;
                assert( nSize % 4 == 0 );
                pNew->vConfigs = Vec_IntAlloc(nSize / 4);
//                memcpy(Vec_IntArray(pNew->vConfigs), pCur, (size_t)nSize);      pCur += nSize;
                for ( i = 0; i < nSize / 4; i++ )
                    Vec_IntPush( pNew->vConfigs, Gia_AigerReadInt(pCur) ), pCur += 4;
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"b\".\n" );
            }
            // read configuration data for extension "j"
            else if ( *pCur == 'j' )
            {
                int nSize, NumCellTypes;
                pCur++;
                nSize = Gia_AigerReadInt(pCur);
                pCurTemp = pCur + nSize + 4;                            pCur += 4;
                // Read reserved value (should be 0)
                assert( Gia_AigerReadInt(pCur) == 0 );                  pCur += 4;
                // Read number of cell types
                NumCellTypes = Gia_AigerReadInt(pCur);                  pCur += 4;
                // Skip cell type definitions (we know them already)
                for ( i = 0; i < NumCellTypes; i++ )
                {
                    pCur += 4; // cell ID
                    // Skip function description string (null-terminated)
                    while ( *pCur++ != '\0' );
                    pCur += 4; // bytes per instance
                }
                pCur += 4; // total number of instances
                // Create byte vector for instance data
                pNew->vConfigs2 = Vec_StrAlloc( (int)(pCurTemp - pCur) );
                // Read instance data as bytes
                while ( pCur < pCurTemp )
                    Vec_StrPush( pNew->vConfigs2, *pCur++ );
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"j\".\n" );
            }
            // read choices
            else if ( *pCur == 'q' )
            {
                int i, nPairs, iRepr, iNode;
                assert( !Gia_ManHasChoices(pNew) );
                pNew->pSibls = ABC_CALLOC( int, Gia_ManObjNum(pNew) );
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                nPairs = Gia_AigerReadInt(pCur);                        pCur += 4;
                for ( i = 0; i < nPairs; i++ )
                {
                    iRepr = Gia_AigerReadInt(pCur);                     pCur += 4;
                    iNode = Gia_AigerReadInt(pCur);                     pCur += 4;
                    pNew->pSibls[iRepr] = iNode;
                    assert( iRepr > iNode );
                }
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"q\".\n" );
            }
            // read switching activity
            else if ( *pCur == 'u' )
            { 
                unsigned char * pSwitching;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                pSwitching = ABC_ALLOC( unsigned char, Gia_ManObjNum(pNew) );
                memcpy( pSwitching, pCur, (size_t)Gia_ManObjNum(pNew) );        pCur += Gia_ManObjNum(pNew);
                assert( pCur == pCurTemp );
                if ( fVerbose ) printf( "Finished reading extension \"s\".\n" );
            }
            // read timing manager
            else if ( *pCur == 't' )
            {
                pCur++;
                vStr = Vec_StrStart( Gia_AigerReadInt(pCur) );          pCur += 4;
                memcpy( Vec_StrArray(vStr), pCur, (size_t)Vec_StrSize(vStr) );  pCur += Vec_StrSize(vStr);
                pNew->pManTime = Tim_ManLoad( vStr, 0 );
                Vec_StrFree( vStr );
                if ( fVerbose ) printf( "Finished reading extension \"t\".\n" );
            }
            // read object classes
            else if ( *pCur == 'v' )
            {
                pCur++;
                pNew->vObjClasses = Vec_IntStart( Gia_AigerReadInt(pCur)/4 ); pCur += 4;
                memcpy( Vec_IntArray(pNew->vObjClasses), pCur, (size_t)4*Vec_IntSize(pNew->vObjClasses) );
                pCur += 4*Vec_IntSize(pNew->vObjClasses);
                if ( fVerbose ) printf( "Finished reading extension \"v\".\n" );
            }
            // read edge information
            else if ( *pCur == 'w' )
            {
                Vec_Int_t * vPairs;
                int i, nPairs;
                pCur++;
                pCurTemp = pCur + Gia_AigerReadInt(pCur) + 4;           pCur += 4;
                nPairs = Gia_AigerReadInt(pCur);                        pCur += 4;
                vPairs = Vec_IntAlloc( 2*nPairs );
                for ( i = 0; i < 2*nPairs; i++ )
                    Vec_IntPush( vPairs, Gia_AigerReadInt(pCur) ),      pCur += 4;
                assert( pCur == pCurTemp );
                if ( fSkipStrash )
                {
                    Gia_ManEdgeFromArray( pNew, vPairs );
                    if ( fVerbose ) printf( "Finished reading extension \"w\".\n" );
                }
                else
                    printf( "Cannot read extension \"w\" because AIG is rehashed. Use \"&r -s <file.aig>\".\n" );
                Vec_IntFree( vPairs );
            }
            // read object ID mapping
            else if ( *pCur == 'y' )
            {
                pCur++;
                int nInts = Gia_AigerReadInt(pCur)/4; pCur += 4;
                if ( fSkipStrash ) {
                    pNew->vEquLitIds = Vec_IntStart( nInts );
                    memcpy( Vec_IntArray(pNew->vEquLitIds), pCur, (size_t)4*nInts );
                    if ( Vec_IntSize(pNew->vEquLitIds) != Gia_ManObjNum(pNew) ) {
                        printf( "Cannot read extension \"y\" because object count changed. Use \"&r -s <file.aig>\".\n" );
                        Vec_IntFreeP( &pNew->vEquLitIds );
                    }
                    else if ( fVerbose ) printf( "Finished reading extension \"y\".\n" );
                }
                else {
                    if ( fVerbose ) printf( "Cannot read extension \"y\" because AIG is rehashed. Use \"&r -s <file.aig>\".\n" );
                }
                pCur += 4*nInts;
            }
            else break;
        }
    }

    // update polarity of the additional outputs
    if ( nBad || nConstr || nJust || nFair )
    {
        Gia_ManInvertConstraints( pNew );
        if ( vFileIds )
            for ( i = Gia_ManPoNum(pNew) - Gia_ManConstrNum(pNew); i < Gia_ManPoNum(pNew); i++ )
                Vec_IntWriteEntry( vFileIds, nTotal + 1 + i, Vec_IntEntry(vFileIds, nTotal + 1 + i) ^ 1 );
    }

    // The writer encodes constraint outputs in the opposite AIGER polarity.
    // Validate the mapping after restoring the GIA outputs, then retain it
    // across any subsequent manager replacement or change of register phase.
    if ( pCellData )
    {
        vCellMapping = Gia_AigerReadCellMappingDoc(pNew, pCellData, pCellEnd);
        if ( !vCellMapping )
            Abc_Print(0, "Cell mapping could not be restored. Load the matching cell library before &read -s.\n");
        else if ( !vFileIds )
        {
            // Only CI and AND literals are needed to update the mapped pins.
            vFileIds = vNodes;
            vNodes = NULL;
        }
    }
    Vec_IntFreeP( &vNodes );

    // clean the PO drivers
    if ( vPoTypes )
    {
        pNew = Gia_ManDupWithConstraints( pTemp = pNew, vPoTypes );
        fUpdateCellMapping = 1;
        if ( vFileIds )
            Gia_ManDupRemapLiterals( vFileIds, pTemp );
        Gia_ManStop( pTemp );
        Vec_IntFreeP( &vPoTypes );
    }

    if ( !fGiaSimple && !fSkipStrash && Gia_ManHasDangling(pNew) )
    {
        Tim_Man_t * pManTime;
        Gia_Man_t * pAigExtra;
        Vec_Int_t * vFlopMap, * vGateMap, * vObjMap, * vRegClasses, * vRegInits;
        vRegClasses = pNew->vRegClasses;  pNew->vRegClasses    = NULL;
        vRegInits   = pNew->vRegInits;    pNew->vRegInits      = NULL;
        vFlopMap    = pNew->vFlopClasses; pNew->vFlopClasses   = NULL;
        vGateMap    = pNew->vGateClasses; pNew->vGateClasses   = NULL;
        vObjMap     = pNew->vObjClasses;  pNew->vObjClasses    = NULL;
        pManTime = (Tim_Man_t *)pNew->pManTime; pNew->pManTime = NULL;
        pAigExtra   = pNew->pAigExtra;    pNew->pAigExtra      = NULL;
        pNew = Gia_ManCleanup( pTemp = pNew );
        if ( vFileIds )
            Gia_ManDupRemapLiterals( vFileIds, pTemp );
        if ( (vGateMap || vObjMap) && (Gia_ManObjNum(pNew) < Gia_ManObjNum(pTemp)) )
            printf( "Cleanup removed objects after reading. Old gate/object abstraction maps are invalid!\n" );
        Gia_ManStop( pTemp );
        pNew->vRegClasses  = vRegClasses;
        pNew->vRegInits    = vRegInits;
        pNew->vFlopClasses = vFlopMap;
        pNew->vGateClasses = vGateMap;
        pNew->vObjClasses  = vObjMap;
        pNew->pManTime     = pManTime;
        pNew->pAigExtra    = pAigExtra;
    }

    // Keep explicit regular-flop initialization when structural hashing is skipped.
    // Register boxes retain their existing initialization handling.
    if ( pNew->vRegInits && Vec_IntCountEntry(pNew->vRegInits, 1) > 0 &&
         (!fSkipStrash || (pNew->pManTime && Gia_ManRegBoxNum(pNew) > 0)) )
    {
        extern void Gia_ManFlipInit1( Gia_Man_t * p, Vec_Int_t * vInit );
        Tim_Man_t * pTimMan = (Tim_Man_t *)pNew->pManTime;
        fUpdateCellMapping = 1;
        if ( vFileIds )
            for ( i = 0; i < Gia_ManObjNum(pNew); i++ )
                Gia_ManObj(pNew, i)->Value = Abc_Var2Lit(i, 0);

        if ( pTimMan && Gia_ManRegBoxNum(pNew) > 0 )
        {
            // Handle register boxes: apply transformation to box inputs/outputs
            Gia_Obj_t * pObj;
            int i, curCo, curCi, nBoxIns, nBoxOuts;
            int iRegBox = 0;

            assert( Vec_IntSize(pNew->vRegInits) == Gia_ManRegBoxNum(pNew) );

            // Step 1: Mark register box outputs with init state 1
            curCi = Tim_ManPiNum(pTimMan);
            for ( i = 0; i < Gia_ManBoxNum(pNew); i++ )
            {
                nBoxIns = Tim_ManBoxInputNum(pTimMan, i);
                nBoxOuts = Tim_ManBoxOutputNum(pTimMan, i);
                // Check if this is a register box (1-input, 1-output)
                if ( nBoxIns == 1 && nBoxOuts == 1 )
                {
                    if ( Vec_IntEntry(pNew->vRegInits, iRegBox) == 1 )
                    {
                        pObj = Gia_ManCi(pNew, curCi);
                        pObj->fMark0 = 1;
                        if ( vFileIds )
                            pObj->Value ^= 1;
                    }
                    iRegBox++;
                }
                curCi += nBoxOuts;
            }

            // Step 2: Propagate complementation through AND gates
            Gia_ManForEachAnd( pNew, pObj, i )
            {
                if ( Gia_ObjFanin0(pObj)->fMark0 )
                    pObj->fCompl0 ^= 1;
                if ( Gia_ObjFanin1(pObj)->fMark0 )
                    pObj->fCompl1 ^= 1;
            }

            // Step 3: Complement CO fanins if needed
            Gia_ManForEachCo( pNew, pObj, i )
            {
                if ( Gia_ObjFanin0(pObj)->fMark0 )
                    pObj->fCompl0 ^= 1;
            }

            // Step 4: Clear marks
            curCi = Tim_ManPiNum(pTimMan);
            iRegBox = 0;
            for ( i = 0; i < Gia_ManBoxNum(pNew); i++ )
            {
                nBoxIns = Tim_ManBoxInputNum(pTimMan, i);
                nBoxOuts = Tim_ManBoxOutputNum(pTimMan, i);
                if ( nBoxIns == 1 && nBoxOuts == 1 )
                {
                    if ( Vec_IntEntry(pNew->vRegInits, iRegBox) == 1 )
                    {
                        pObj = Gia_ManCi(pNew, curCi);
                        pObj->fMark0 = 0;
                    }
                    iRegBox++;
                }
                curCi += nBoxOuts;
            }

            // Step 5: Complement register box inputs with init state 1
            curCo = 0;
            iRegBox = 0;
            for ( i = 0; i < Gia_ManBoxNum(pNew); i++ )
            {
                nBoxIns = Tim_ManBoxInputNum(pTimMan, i);
                nBoxOuts = Tim_ManBoxOutputNum(pTimMan, i);
                if ( nBoxIns == 1 && nBoxOuts == 1 )
                {
                    if ( Vec_IntEntry(pNew->vRegInits, iRegBox) == 1 )
                    {
                        pObj = Gia_ManCo(pNew, curCo);
                        pObj->fCompl0 ^= 1;
                        if ( vFileIds )
                            pObj->Value ^= 1;
                    }
                    iRegBox++;
                }
                curCo += nBoxIns;
            }

            // Clear all init states to 0 (transformation is now structural)
            Vec_IntFill( pNew->vRegInits, Vec_IntSize(pNew->vRegInits), 0 );
        }
        else if ( Gia_ManRegNum(pNew) > 0 )
        {
            // Handle regular flops (no boxes)
            if ( vFileIds )
                for ( i = 0; i < Gia_ManRegNum(pNew); i++ )
                    if ( Vec_IntEntry(pNew->vRegInits, i) == 1 )
                    {
                        Gia_ManRo(pNew, i)->Value ^= 1;
                        Gia_ManRi(pNew, i)->Value ^= 1;
                    }
            Gia_ManFlipInit1( pNew, pNew->vRegInits );
            // Clear all init states to 0 (transformation is now structural)
            Vec_IntFill( pNew->vRegInits, Vec_IntSize(pNew->vRegInits), 0 );
        }
        if ( vFileIds )
            Gia_ManDupRemapLiterals( vFileIds, pNew );
    }

    if ( fHieOnly )
    {
        void * pLibBox = Abc_FrameReadGlobalFrame() ? Abc_FrameReadLibBox() : NULL;
//        Tim_ManPrint( (Tim_Man_t *)pNew->pManTime );
        if ( pLibBox == NULL )
            printf( "Warning: Creating unit-delay box delay tables because box library is not available.\n" );
        Tim_ManCreate( (Tim_Man_t *)pNew->pManTime, pLibBox, pNew->vInArrs, pNew->vOutReqs );
    }
    Vec_FltFreeP( &pNew->vInArrs );
    Vec_FltFreeP( &pNew->vOutReqs );
/*
    // check the result
    if ( fCheck && !Gia_ManCheck( pNew ) )
    {
        printf( "Gia_AigerRead: The network check has failed.\n" );
        Gia_ManStop( pNew );
        return NULL;
    }
*/

    if ( vInits && Vec_IntSum(vInits) )
    {
        char * pInit = ABC_ALLOC( char, Vec_IntSize(vInits) + 1 );
        Gia_Obj_t * pObj;
        int i;
        assert( Vec_IntSize(vInits) == Gia_ManRegNum(pNew) );
        Gia_ManForEachRo( pNew, pObj, i )
        {
            if ( Vec_IntEntry(vInits, i) == 0 )
                pInit[i] = '0';
            else if ( Vec_IntEntry(vInits, i) == 1 )
                pInit[i] = '1';
            else 
            {
                assert( Vec_IntEntry(vInits, i) == Abc_Var2Lit(Gia_ObjId(pNew, pObj), 0) );
                // unitialized value of the latch is the latch literal according to http://fmv.jku.at/hwmcc11/beyond1.pdf
                pInit[i] = 'X';
            }
        }
        pInit[i] = 0;
        if ( !fSkipStrash ) 
        {
            pNew = Gia_ManDupZeroUndc( pTemp = pNew, pInit, 0, fGiaSimple, 1 );
            fUpdateCellMapping = 1;
            pNew->nConstrs = pTemp->nConstrs; pTemp->nConstrs = 0;
            if ( vFileIds )
                Gia_ManDupRemapLiterals( vFileIds, pTemp );
            Gia_ManStop( pTemp );
        }
        else if ( pNew->vRegInits == NULL )
        {
            // Preserve AIGER initialization for &put: 0, 1, or 2 (don't-care).
            // The ABC extension, when present, already supplies this information.
            pNew->vRegInits = Vec_IntAlloc( Gia_ManRegNum(pNew) );
            for ( i = 0; i < Gia_ManRegNum(pNew); i++ )
                Vec_IntPush( pNew->vRegInits, pInit[i] == '0' ? 0 : pInit[i] == '1' ? 1 : 2 );
        }
        ABC_FREE( pInit );
    }
    Vec_IntFreeP( &vInits );
    if ( vCellMapping )
    {
        pNew->vCellMapping = vCellMapping;
        if ( fUpdateCellMapping && !Gia_AigerUpdateCellMapping(pNew, vFileIds, nTotal-nAnds, nAnds) )
        {
            Vec_IntFreeP(&pNew->vCellMapping);
            Abc_Print(0, "Cell mapping cannot cover the rewritten initialization logic. Use &read -s to preserve it.\n");
        }
    }
    // Property symbols can be present even if no inputs were named.
    if ( vNamesOut && !vNamesIn && (nBad || nConstr) )
        vNamesIn = Vec_PtrStart( Gia_ManPiNum(pNew) );
    if ( vNamesIn && Gia_ManPiNum(pNew) != Vec_PtrSize(vNamesIn) )
        Abc_Print( 0, "The number of inputs does not match the number of input names.\n" );
    else if ( vNamesOut && Gia_ManPoNum(pNew) != Vec_PtrSize(vNamesOut) )
        Abc_Print( 0, "The number of output does not match the number of output names.\n" );
    else if ( vNamesRegOut && Gia_ManRegNum(pNew) != Vec_PtrSize(vNamesRegOut) )
        Abc_Print( 0, "The number of inputs does not match the number of flop names.\n" );
    else if ( vNamesIn && vNamesOut )
    {
        pNew->vNamesIn  = vNamesIn;   vNamesIn = NULL;
        pNew->vNamesOut = vNamesOut;  vNamesOut = NULL;
        if ( vNamesRegOut )
        {
            Vec_PtrAppend( pNew->vNamesIn, vNamesRegOut );
            Vec_PtrClear( vNamesRegOut );
            Vec_PtrFree( vNamesRegOut );
            vNamesRegOut = NULL;
        }
        if ( vNamesRegIn )
        {
            Vec_PtrAppend( pNew->vNamesOut, vNamesRegIn );
            Vec_PtrClear( vNamesRegIn );
            Vec_PtrFree( vNamesRegIn );
            vNamesRegIn = NULL;
        }
        // Writers need a name for every terminal, including unnamed latches.
        if ( nBad || nConstr )
        {
            Vec_PtrFillExtra( pNew->vNamesIn, Gia_ManCiNum(pNew), NULL );
            Vec_PtrFillExtra( pNew->vNamesOut, Gia_ManCoNum(pNew), NULL );
            for ( i = 0; i < Gia_ManCiNum(pNew); i++ )
                if ( !Gia_ObjCiName(pNew, i) )
                    Vec_PtrWriteEntry( pNew->vNamesIn, i, Abc_UtilStrsavNum("ci", i) );
            for ( i = 0; i < Gia_ManCoNum(pNew); i++ )
                if ( !Gia_ObjCoName(pNew, i) )
                    Vec_PtrWriteEntry( pNew->vNamesOut, i, Abc_UtilStrsavNum("co", i) );
        }
        Gia_ManRenameFlopOutputs( pNew );
    }
    if ( vNamesNode && Gia_ManObjNum(pNew) != Vec_PtrSize(vNamesNode) )
        Abc_Print( 0, "The size of the node name array does not match the number of objects. Names are not entered.\n" );
    else if ( vNamesNode )
        pNew->vNamesNode = vNamesNode, vNamesNode = NULL;
    if ( vNamesIn ) Vec_PtrFreeFree( vNamesIn );
    if ( vNamesOut ) Vec_PtrFreeFree( vNamesOut );
    if ( vNamesRegIn ) Vec_PtrFreeFree( vNamesRegIn );
    if ( vNamesRegOut ) Vec_PtrFreeFree( vNamesRegOut );
    if ( pvFileIds )
        *pvFileIds = vFileIds;
    else
        Vec_IntFreeP( &vFileIds );
    return pNew;
}
Gia_Man_t * Gia_AigerReadFromMemory( char * pContents, int nFileSize, int fGiaSimple, int fSkipStrash, int fCheck )
{
    return Gia_AigerReadFromMemoryInt( pContents, nFileSize, fGiaSimple, fSkipStrash, fCheck, 0, NULL );
}

/**Function*************************************************************

  Synopsis    [Reads the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Gia_AigerReadFile( char * pFileName, int fGiaSimple, int fSkipStrash, int fCheck, int fBadOnly, Vec_Int_t ** pvFileIds )
{
    FILE * pFile;
    Gia_Man_t * pNew;
    char * pName, * pContents;
    int nFileSize;
    int RetValue;
    if ( pvFileIds )
        *pvFileIds = NULL;

    // read the file into the buffer
    Gia_FileFixName( pFileName );
    nFileSize = Gia_FileSize( pFileName );
    if ( nFileSize <= 0 || (pFile = fopen(pFileName, "rb")) == NULL )
        return NULL;
    pContents = ABC_ALLOC( char, nFileSize );
    RetValue = fread( pContents, nFileSize, 1, pFile );
    fclose( pFile );

    pNew = RetValue == 1 ? Gia_AigerReadFromMemoryInt( pContents, nFileSize, fGiaSimple, fSkipStrash, fCheck, fBadOnly, pvFileIds ) : NULL;
    ABC_FREE( pContents );
    if ( pNew )
    {
        ABC_FREE( pNew->pName );
        pName = Gia_FileNameGeneric( pFileName );
        pNew->pName = Abc_UtilStrsav( pName );
        ABC_FREE( pName );

        assert( pNew->pSpec == NULL );
        pNew->pSpec = Abc_UtilStrsav( pFileName );
    }
    return pNew;
}
Gia_Man_t * Gia_AigerReadWithMapping( char * pFileName, int fGiaSimple, int fSkipStrash, int fCheck, Vec_Int_t ** pvFileIds )
{
    return Gia_AigerReadFile( pFileName, fGiaSimple, fSkipStrash, fCheck, 0, pvFileIds );
}
Gia_Man_t * Gia_AigerReadWithOptions( char * pFileName, int fGiaSimple, int fSkipStrash, int fCheck, int fBadOnly )
{
    return Gia_AigerReadFile( pFileName, fGiaSimple, fSkipStrash, fCheck, fBadOnly, NULL );
}
Gia_Man_t * Gia_AigerRead( char * pFileName, int fGiaSimple, int fSkipStrash, int fCheck )
{
    return Gia_AigerReadFile( pFileName, fGiaSimple, fSkipStrash, fCheck, 0, NULL );
}



/**Function*************************************************************

  Synopsis    [Writes the AIG in into the memory buffer.]

  Description [The resulting buffer constains the AIG in AIGER format. 
  The resulting buffer should be deallocated by the user.]
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Str_t * Gia_AigerWriteIntoMemoryStr( Gia_Man_t * p )
{
    Vec_Str_t * vBuffer;
    Gia_Obj_t * pObj;
    int nNodes = 0, i, uLit, uLit0, uLit1; 
    // set the node numbers to be used in the output file
    Gia_ManConst0(p)->Value = nNodes++;
    Gia_ManForEachCi( p, pObj, i )
        pObj->Value = nNodes++;
    Gia_ManForEachAnd( p, pObj, i )
        pObj->Value = nNodes++;

    // write the header "M I L O A" where M = I + L + A
    vBuffer = Vec_StrAlloc( 3*Gia_ManObjNum(p) );
    Vec_StrPrintStr( vBuffer, "aig " );
    Vec_StrPrintNum( vBuffer, Gia_ManCandNum(p) );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Gia_ManPiNum(p) );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Gia_ManRegNum(p) );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Gia_ManPoNum(p) );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Gia_ManAndNum(p) );
    Vec_StrPrintStr( vBuffer, "\n" );

    // write latch drivers
    Gia_ManForEachRi( p, pObj, i )
    {
        uLit = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        Vec_StrPrintNum( vBuffer, uLit );
        Vec_StrPrintStr( vBuffer, "\n" );
    }

    // write PO drivers
    Gia_ManForEachPo( p, pObj, i )
    {
        uLit = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        Vec_StrPrintNum( vBuffer, uLit );
        Vec_StrPrintStr( vBuffer, "\n" );
    }
    // write the nodes into the buffer
    Gia_ManForEachAnd( p, pObj, i )
    {
        uLit  = Abc_Var2Lit( Gia_ObjValue(pObj), 0 );
        uLit0 = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        uLit1 = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin1(pObj)), Gia_ObjFaninC1(pObj) );
        assert( uLit0 != uLit1 );
        if ( uLit0 > uLit1 )
        {
            int Temp = uLit0;
            uLit0 = uLit1;
            uLit1 = Temp;
        }
        Gia_AigerWriteUnsigned( vBuffer, uLit  - uLit1 );
        Gia_AigerWriteUnsigned( vBuffer, uLit1 - uLit0 );
    }
    Vec_StrPrintStr( vBuffer, "c\n" );
    return vBuffer;
}

/**Function*************************************************************

  Synopsis    [Writes the AIG in into the memory buffer.]

  Description [The resulting buffer constains the AIG in AIGER format.
  The CI/CO/AND nodes are assumed to be ordered according to some rule.
  The resulting buffer should be deallocated by the user.]
  
  SideEffects [Note that in vCos, PIs are order first, followed by latches!]

  SeeAlso     []

***********************************************************************/
Vec_Str_t * Gia_AigerWriteIntoMemoryStrPart( Gia_Man_t * p, Vec_Int_t * vCis, Vec_Int_t * vAnds, Vec_Int_t * vCos, int nRegs )
{
    Vec_Str_t * vBuffer;
    Gia_Obj_t * pObj;
    int nNodes = 0, i, uLit, uLit0, uLit1; 
    // set the node numbers to be used in the output file
    Gia_ManConst0(p)->Value = nNodes++;
    Gia_ManForEachObjVec( vCis, p, pObj, i )
    {
        assert( Gia_ObjIsCi(pObj) );
        pObj->Value = nNodes++;
    }
    Gia_ManForEachObjVec( vAnds, p, pObj, i )
    {
        assert( Gia_ObjIsAnd(pObj) );
        pObj->Value = nNodes++;
    }

    // write the header "M I L O A" where M = I + L + A
    vBuffer = Vec_StrAlloc( 3*Gia_ManObjNum(p) );
    Vec_StrPrintStr( vBuffer, "aig " );
    Vec_StrPrintNum( vBuffer, Vec_IntSize(vCis) + Vec_IntSize(vAnds) );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Vec_IntSize(vCis) - nRegs );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, nRegs );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Vec_IntSize(vCos) - nRegs );
    Vec_StrPrintStr( vBuffer, " " );
    Vec_StrPrintNum( vBuffer, Vec_IntSize(vAnds) );
    Vec_StrPrintStr( vBuffer, "\n" );

    // write latch drivers
    Gia_ManForEachObjVec( vCos, p, pObj, i )
    {
        assert( Gia_ObjIsCo(pObj) );
        if ( i < Vec_IntSize(vCos) - nRegs )
            continue;
        uLit = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        Vec_StrPrintNum( vBuffer, uLit );
        Vec_StrPrintStr( vBuffer, "\n" );
    }
    // write output drivers
    Gia_ManForEachObjVec( vCos, p, pObj, i )
    {
        assert( Gia_ObjIsCo(pObj) );
        if ( i >= Vec_IntSize(vCos) - nRegs )
            continue;
        uLit = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        Vec_StrPrintNum( vBuffer, uLit );
        Vec_StrPrintStr( vBuffer, "\n" );
    }

    // write the nodes into the buffer
    Gia_ManForEachObjVec( vAnds, p, pObj, i )
    {
        uLit  = Abc_Var2Lit( Gia_ObjValue(pObj), 0 );
        uLit0 = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin0(pObj)), Gia_ObjFaninC0(pObj) );
        uLit1 = Abc_Var2Lit( Gia_ObjValue(Gia_ObjFanin1(pObj)), Gia_ObjFaninC1(pObj) );
        assert( uLit0 != uLit1 );
        if ( uLit0 > uLit1 )
        {
            int Temp = uLit0;
            uLit0 = uLit1;
            uLit1 = Temp;
        }
        Gia_AigerWriteUnsigned( vBuffer, uLit  - uLit1 );
        Gia_AigerWriteUnsigned( vBuffer, uLit1 - uLit0 );
    }
    Vec_StrPrintStr( vBuffer, "c" );
    return vBuffer;
}

/**Function*************************************************************

  Synopsis    [Writes binary AIGER and reports whether the stream closed successfully.]

  Description [Callers publishing a saved mapping can discard a failed write.
  Timing and name attributes borrowed during normalization return to the input.]

***********************************************************************/
int Gia_AigerWriteChecked( Gia_Man_t * pInit, const char * pFileName, int fWriteSymbols, int fCompact, int fWriteNewLine, int fSkipComment )
{
    int fVerbose = XAIG_VERBOSE;
    FILE * pFile;
    Gia_Man_t * p;
    Gia_Obj_t * pObj;
    Vec_Str_t * vStrExt;
    int i, fSuccess = 0;
    size_t nBufferSize, Pos;
    unsigned char * pBuffer;
    unsigned uLit0, uLit1, uLit;
    if ( Gia_ManXorNum(pInit) || Gia_ManMuxNum(pInit) )
    {
        // Keep each expanded XOR's three ANDs adjacent and unshared.
        p = Gia_ManDupExpand( pInit );
        fSuccess = Gia_AigerWriteChecked( p, pFileName, fWriteSymbols, fCompact, fWriteNewLine, fSkipComment );
        Gia_ManStop( p );
        return fSuccess;
    }

    if ( Gia_ManCoNum(pInit) == 0 )
    {
        printf( "AIG cannot be written because it has no POs.\n" );
        return 0;
    }

    // start the output stream
    pFile = fopen( pFileName, "wb" );
    if ( pFile == NULL )
    {
        fprintf( stdout, "Gia_AigerWrite(): Cannot open the output file \"%s\".\n", pFileName );
        return 0;
    }

    // create normalized AIG
    if ( !Gia_ManIsNormalized(pInit) )
    {
//        printf( "Gia_AigerWrite(): Normalizing AIG for writing.\n" );
        p = Gia_ManDupNormalize( pInit, 0 );
        if ( pInit->vEquLitIds )
        {
            // Rows follow the serialized object order; spec literals do not change.
            assert( Vec_IntSize(pInit->vEquLitIds) == Gia_ManObjNum(pInit) );
            p->vEquLitIds = Vec_IntStartFull( Gia_ManObjNum(p) );
            Gia_ManForEachObj( pInit, pObj, i )
                Vec_IntWriteEntry( p->vEquLitIds, Abc_Lit2Var(pObj->Value), Vec_IntEntry(pInit->vEquLitIds, i) );
        }
        Gia_ManTransferMapping( p, pInit );
        if ( Gia_ManHasCellMapping(pInit) )
        {
            extern void Gia_ManTransferCellMapping( Gia_Man_t *, Gia_Man_t * );
            Gia_ManTransferCellMapping(p, pInit);
        }
        Gia_ManTransferPacking( p, pInit );
        Gia_ManTransferTiming( p, pInit );
        p->nConstrs   = pInit->nConstrs;
    }
    else
        p = pInit;

    // write the header "M I L O A" where M = I + L + A
    fprintf( pFile, "aig%s %u %u %u %u %u", 
        fCompact? "2" : "",
        Gia_ManCiNum(p) + Gia_ManAndNum(p), 
        Gia_ManPiNum(p),
        Gia_ManRegNum(p),
        Gia_ManConstrNum(p) ? 0 : Gia_ManPoNum(p),
        Gia_ManAndNum(p) );
    // write the extended header "B C J F"
    if ( Gia_ManConstrNum(p) )
        fprintf( pFile, " %u %u", Gia_ManPoNum(p) - Gia_ManConstrNum(p), Gia_ManConstrNum(p) );
    fprintf( pFile, "\n" ); 

    Gia_ManInvertConstraints( p );
    if ( !fCompact ) 
    {
        // write latch drivers
        Gia_ManForEachRi( p, pObj, i )
            fprintf( pFile, "%u\n", Gia_ObjFaninLit0p(p, pObj) );
        // write PO drivers
        Gia_ManForEachPo( p, pObj, i )
            fprintf( pFile, "%u\n", Gia_ObjFaninLit0p(p, pObj) );
    }
    else
    {
        Vec_Int_t * vLits = Gia_AigerCollectLiterals( p );
        Vec_Str_t * vBinary = Gia_AigerWriteLiterals( vLits );
        fwrite( Vec_StrArray(vBinary), 1, Vec_StrSize(vBinary), pFile );
        Vec_StrFree( vBinary );
        Vec_IntFree( vLits );
    }
    Gia_ManInvertConstraints( p );

    // write the nodes into the buffer
    Pos = 0;
    if ( (size_t)Gia_ManAndNum(p) > ((size_t)-1 - 100) / 8 )
        goto finish;
    nBufferSize = 8 * (size_t)Gia_ManAndNum(p) + 100;
    pBuffer = ABC_ALLOC( unsigned char, nBufferSize );
    if ( !pBuffer )
        goto finish;
    Gia_ManForEachAnd( p, pObj, i )
    {
        uLit  = Abc_Var2Lit( i, 0 );
        uLit0 = Gia_ObjFaninLit0( pObj, i );
        uLit1 = Gia_ObjFaninLit1( pObj, i );
        assert( p->fGiaSimple || Gia_ManBufNum(p) || uLit0 < uLit1 );
        Pos += Gia_AigerWriteUnsignedBuffer( pBuffer + Pos, 0, uLit  - uLit1 );
        Pos += Gia_AigerWriteUnsignedBuffer( pBuffer + Pos, 0, uLit1 - uLit0 );
        if ( Pos > nBufferSize - 10 )
        {
            printf( "Gia_AigerWrite(): AIGER generation has failed because the allocated buffer is too small.\n" );
            ABC_FREE( pBuffer );
            goto finish;
        }
    }
    assert( Pos < nBufferSize );

    // write the buffer
    fwrite( pBuffer, 1, Pos, pFile );
    ABC_FREE( pBuffer );

    // write the symbol table
    if ( p->vNamesIn && p->vNamesOut )
    {
        assert( Vec_PtrSize(p->vNamesIn)  == Gia_ManCiNum(p) );
        assert( Vec_PtrSize(p->vNamesOut) == Gia_ManCoNum(p) );
        // write PIs
        Gia_ManForEachPi( p, pObj, i )
            fprintf( pFile, "i%d %s\n", i, (char *)Vec_PtrEntry(p->vNamesIn, i) );
        // write latches
        Gia_ManForEachRo( p, pObj, i )
            fprintf( pFile, "l%d %s\n", i, (char *)Vec_PtrEntry(p->vNamesIn, Gia_ManPiNum(p) + i) );
        // write POs
        Gia_ManForEachPo( p, pObj, i )
            fprintf( pFile, "o%d %s\n", i, (char *)Vec_PtrEntry(p->vNamesOut, i) );
    }
    if ( p->vNamesNode && Vec_PtrSize(p->vNamesNode) != Gia_ManObjNum(p) )
        Abc_Print( 0, "The size of the node name array does not match the number of objects. Names are not written.\n" );
    else if ( p->vNamesNode )
    {
        Gia_ManForEachAnd( p, pObj, i )
            if ( Vec_PtrEntry(p->vNamesNode, i) )
                fprintf( pFile, "n%d %s\n", i, (char *)Vec_PtrEntry(p->vNamesNode, i) );
    }

    // write the comment
    if ( fWriteNewLine ) 
        fprintf( pFile, "c\n" );
    else
        fprintf( pFile, "c" );

    // write additional AIG
    if ( p->pAigExtra )
    {
        fprintf( pFile, "a" );
        vStrExt = Gia_AigerWriteIntoMemoryStr( p->pAigExtra );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
        if ( fVerbose ) printf( "Finished writing extension \"a\".\n" );
    }
    // write constraints
    if ( p->nConstrs )
    {
        fprintf( pFile, "c" );
        Gia_FileWriteBufferSize( pFile, 4 );
        Gia_FileWriteBufferSize( pFile, p->nConstrs );
    }
    // write timing information
    if ( p->nAnd2Delay )
    {
        fprintf( pFile, "d" );
        Gia_FileWriteBufferSize( pFile, 4 );
        Gia_FileWriteBufferSize( pFile, p->nAnd2Delay );
    }
    if ( p->pManTime )
    {
        float * pTimes;
        pTimes = Tim_ManGetArrTimes( (Tim_Man_t *)p->pManTime, Gia_ManRegNum(p) );
        if ( pTimes )
        {
            int nPis = Tim_ManPiNum((Tim_Man_t *)p->pManTime);
            int nFlops = Gia_ManRegNum(p);
            fprintf( pFile, "i" );
            Gia_FileWriteBufferSize( pFile, 4*(nPis + nFlops) );
            fwrite( pTimes, 1, 4*(nPis + nFlops), pFile );
            ABC_FREE( pTimes );
            if ( fVerbose ) printf( "Finished writing extension \"i\" (PIs+Flops).\n" );
        }
        pTimes = Tim_ManGetReqTimes( (Tim_Man_t *)p->pManTime, Gia_ManRegNum(p) );
        if ( pTimes )
        {
            int nPos = Tim_ManPoNum((Tim_Man_t *)p->pManTime);
            int nFlops = Gia_ManRegNum(p);
            // Convert TIM_ETERNITY sentinel to -1.0 per XAIG spec
            {
                int i;
                for ( i = 0; i < nPos + nFlops; i++ )
                    if ( pTimes[i] >= TIM_ETERNITY )
                        pTimes[i] = -1.0;
            }
            fprintf( pFile, "o" );
            Gia_FileWriteBufferSize( pFile, 4*(nPos + nFlops) );
            fwrite( pTimes, 1, 4*(nPos + nFlops), pFile );
            ABC_FREE( pTimes );
            if ( fVerbose ) printf( "Finished writing extension \"o\" (POs+Flops).\n" );
        }
    }
    // write equivalences
    //if ( p->pReprs && p->pNexts )
    //{
    //    extern Vec_Str_t * Gia_WriteEquivClasses( Gia_Man_t * p );
    //    fprintf( pFile, "e" );
    //    vStrExt = Gia_WriteEquivClasses( p );
    //    Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
    //    fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
    //    Vec_StrFree( vStrExt );
    //}
    // write flop classes
    if ( p->vFlopClasses )
    {
        int i;
        fprintf( pFile, "f" );
        Gia_FileWriteBufferSize( pFile, 4*(Vec_IntSize(p->vFlopClasses)+1) );
        Gia_FileWriteBufferSize( pFile, Vec_IntSize(p->vFlopClasses) );
        for ( i = 0; i < Vec_IntSize(p->vFlopClasses); i++ )
            Gia_FileWriteBufferSize( pFile, Vec_IntEntry(p->vFlopClasses, i) );
        if ( fVerbose ) printf( "Finished writing extension \"f\".\n" );
    }
    // write gate classes
    if ( p->vGateClasses )
    {
        fprintf( pFile, "g" );
        Gia_FileWriteBufferSize( pFile, 4*Gia_ManObjNum(p) );
        assert( Vec_IntSize(p->vGateClasses) == Gia_ManObjNum(p) );
        fwrite( Vec_IntArray(p->vGateClasses), 1, 4*Gia_ManObjNum(p), pFile );
    }
    // write hierarchy info
    if ( p->pManTime )
    {
        fprintf( pFile, "h" );
        vStrExt = Tim_ManSave( (Tim_Man_t *)p->pManTime, 1 );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
        if ( fVerbose ) printf( "Finished writing extension \"h\".\n" );
    }
    // write packing
    if ( p->vPacking )
    {
        extern Vec_Str_t * Gia_WritePacking( Vec_Int_t * vPacking );
        fprintf( pFile, "k" );
        vStrExt = Gia_WritePacking( p->vPacking );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
        if ( fVerbose ) printf( "Finished writing extension \"k\".\n" );
    }
    // write edges
    if ( p->vEdge1 )
    {
        Vec_Int_t * vPairs = Gia_ManEdgeToArray( p );
        int i;
        fprintf( pFile, "w" );
        Gia_FileWriteBufferSize( pFile, 4*(Vec_IntSize(vPairs)+1) );
        Gia_FileWriteBufferSize( pFile, Vec_IntSize(vPairs)/2 );
        for ( i = 0; i < Vec_IntSize(vPairs); i++ )
            Gia_FileWriteBufferSize( pFile, Vec_IntEntry(vPairs, i) );
        Vec_IntFree( vPairs );
    }
    // write mapping
    if ( Gia_ManHasMapping(p) )
    {
        extern Vec_Str_t * Gia_AigerWriteMapping( Gia_Man_t * p );
        extern Vec_Str_t * Gia_AigerWriteMappingSimple( Gia_Man_t * p );
        extern Vec_Str_t * Gia_AigerWriteMappingDoc( Gia_Man_t * p );
        fprintf( pFile, "m" );
        vStrExt = Gia_AigerWriteMappingDoc( p );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
        if ( fVerbose ) printf( "Finished writing extension \"m\".\n" );
    }
    // write cell mapping
    if ( Gia_ManHasCellMapping(p) )
    {
        fprintf( pFile, "M" );
        vStrExt = Gia_AigerWriteCellMappingDoc( p );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
        if ( fVerbose ) printf( "Finished writing extension \"M\".\n" );

    }
    // write placement
    if ( p->pPlacement )
    {
        fprintf( pFile, "p" );
        Gia_FileWriteBufferSize( pFile, 4*Gia_ManObjNum(p) );
        fwrite( p->pPlacement, 1, 4*Gia_ManObjNum(p), pFile );
    }
    // write register classes
    if ( p->vRegClasses )
    {
        int i;
        fprintf( pFile, "r" );
        Gia_FileWriteBufferSize( pFile, 4*(Vec_IntSize(p->vRegClasses)+1) );
        Gia_FileWriteBufferSize( pFile, Vec_IntSize(p->vRegClasses) );
        for ( i = 0; i < Vec_IntSize(p->vRegClasses); i++ )
            Gia_FileWriteBufferSize( pFile, Vec_IntEntry(p->vRegClasses, i) );
        if ( fVerbose ) printf( "Finished writing extension \"r\".\n" );
    }
    // write register inits
    if ( p->vRegInits )
    {
        int i;
        fprintf( pFile, "s" );
        Gia_FileWriteBufferSize( pFile, 4*(Vec_IntSize(p->vRegInits)+1) );
        Gia_FileWriteBufferSize( pFile, Vec_IntSize(p->vRegInits) );
        for ( i = 0; i < Vec_IntSize(p->vRegInits); i++ )
            Gia_FileWriteBufferSize( pFile, Vec_IntEntry(p->vRegInits, i) );
    }
    // write configuration data
    if ( p->vConfigs )
    {
        fprintf( pFile, "b" );
        assert( p->pCellStr != NULL );
        Gia_FileWriteBufferSize( pFile, 4*Vec_IntSize(p->vConfigs) + strlen(p->pCellStr) + 1 );
        fwrite( p->pCellStr, 1, strlen(p->pCellStr) + 1, pFile );
//        fwrite( Vec_IntArray(p->vConfigs), 1, 4*Vec_IntSize(p->vConfigs), pFile );
        for ( i = 0; i < Vec_IntSize(p->vConfigs); i++ )
            Gia_FileWriteBufferSize( pFile, Vec_IntEntry(p->vConfigs, i) );
    }
    // write configuration data for extension "j"
    if ( p->vConfigs2 )
    {
        int nTotalSize, nInstances = 0;
        If_LibCell_t * pLibCell = (If_LibCell_t *)Abc_FrameReadLibCell();
        char *pCell0, *pCell1, *pCell2;

        // Get formulas from cell library or use defaults
        if ( pLibCell && pLibCell->nCellNum == 3 &&
             pLibCell->pCellNames[0] && pLibCell->pCellNames[1] && pLibCell->pCellNames[2] )
        {
            pCell0 = pLibCell->pCellNames[0];
            pCell1 = pLibCell->pCellNames[1];
            pCell2 = pLibCell->pCellNames[2];
        }
        else
        {
            if ( !pLibCell )
                Abc_Print( 0, "Warning: Cell library is not loaded. Using generic formulas.\n" );
            else if ( pLibCell->nCellNum != 3 )
                Abc_Print( 0, "Warning: Cell library has %d cells (expected exactly 3). Using generic formulas.\n", pLibCell->nCellNum );
            else
                Abc_Print( 0, "Warning: Cell library does not contain all required cells. Using generic formulas.\n" );
            pCell0 = "Formula1";
            pCell1 = "Formula2";
            pCell2 = "Formula3";
        }
        // Count instances by scanning the byte data
        for ( i = 0; i < Vec_StrSize(p->vConfigs2); )
        {
            unsigned char CellId = (unsigned char)Vec_StrEntry(p->vConfigs2, i);
            if ( CellId == 0 )    
                i += 7;  // 1 byte CellId + 4 bytes mapping + 2 bytes truth table
            else if ( CellId == 1 )
                i += 12; // 1 byte CellId + 7 bytes mapping + 4 bytes truth tables
            else if ( CellId == 2 )
                i += 14; // 1 byte CellId + 9 bytes mapping + 4 bytes truth tables
            else
                assert( 0 ); // Unknown cell type
            nInstances++;
        }
        fprintf( pFile, "j" );
        // Calculate total size
        nTotalSize = 4;  // Reserved value
        nTotalSize += 4; // Number of cell types
        // Cell type 0
        nTotalSize += 4; // CellId
        nTotalSize += strlen(pCell0) + 1; // Function description
        nTotalSize += 4; // Bytes per instance
        // Cell type 1
        nTotalSize += 4; // CellId
        nTotalSize += strlen(pCell1) + 1; // Function description
        nTotalSize += 4; // Bytes per instance
        // Cell type 2
        nTotalSize += 4; // CellId
        nTotalSize += strlen(pCell2) + 1; // Function description
        nTotalSize += 4; // Bytes per instance
        // Instance data
        nTotalSize += 4; // Total instances count
        nTotalSize += Vec_StrSize(p->vConfigs2); // Actual instance data
        Gia_FileWriteBufferSize( pFile, nTotalSize );
        // Write reserved value
        Gia_FileWriteBufferSize( pFile, 0 );
        // Write number of cell types
        Gia_FileWriteBufferSize( pFile, 3 );
        // Write cell type 0 (LUT4)
        Gia_FileWriteBufferSize( pFile, 0 ); // CellId
        fwrite( pCell0, 1, strlen(pCell0) + 1, pFile );
        Gia_FileWriteBufferSize( pFile, 7 ); // 1 byte CellId + 4 bytes mapping + 2 bytes truth table
        // Write cell type 1 (S44)
        Gia_FileWriteBufferSize( pFile, 1 ); // CellId
        fwrite( pCell1, 1, strlen(pCell1) + 1, pFile );
        Gia_FileWriteBufferSize( pFile, 12 ); // 1 byte CellId + 7 bytes mapping + 4 bytes truth tables
        // Write cell type 2 (9-input)
        Gia_FileWriteBufferSize( pFile, 2 ); // CellId
        fwrite( pCell2, 1, strlen(pCell2) + 1, pFile );
        Gia_FileWriteBufferSize( pFile, 14 ); // 1 byte CellId + 9 bytes mapping + 4 bytes truth tables
        // Write total instances
        Gia_FileWriteBufferSize( pFile, nInstances );
        // Write instance data as raw bytes
        fwrite( Vec_StrArray(p->vConfigs2), 1, Vec_StrSize(p->vConfigs2), pFile );
    }
    // write choices
    if ( Gia_ManHasChoices(p) )
    {
        int i, nPairs = 0;
        fprintf( pFile, "q" );
        for ( i = 0; i < Gia_ManObjNum(p); i++ )
            nPairs += (Gia_ObjSibl(p, i) > 0);
        Gia_FileWriteBufferSize( pFile, 4*(nPairs * 2 + 1) );
        Gia_FileWriteBufferSize( pFile, nPairs );
        for ( i = 0; i < Gia_ManObjNum(p); i++ )
            if ( Gia_ObjSibl(p, i) )
            {
                assert( i > Gia_ObjSibl(p, i) );
                Gia_FileWriteBufferSize( pFile, i );
                Gia_FileWriteBufferSize( pFile, Gia_ObjSibl(p, i) );
            }
        if ( fVerbose ) printf( "Finished writing extension \"q\".\n" );
    }
    // write switching activity
    if ( p->pSwitching )
    {
        fprintf( pFile, "u" );
        Gia_FileWriteBufferSize( pFile, Gia_ManObjNum(p) );
        fwrite( p->pSwitching, 1, Gia_ManObjNum(p), pFile );
    }
/*
    // write timing information
    if ( p->pManTime )
    {
        fprintf( pFile, "t" );
        vStrExt = Tim_ManSave( (Tim_Man_t *)p->pManTime, 0 );
        Gia_FileWriteBufferSize( pFile, Vec_StrSize(vStrExt) );
        fwrite( Vec_StrArray(vStrExt), 1, Vec_StrSize(vStrExt), pFile );
        Vec_StrFree( vStrExt );
    }
*/
    // write object classes
    if ( p->vObjClasses )
    {
        fprintf( pFile, "v" );
        Gia_FileWriteBufferSize( pFile, 4*Gia_ManObjNum(p) );
        assert( Vec_IntSize(p->vObjClasses) == Gia_ManObjNum(p) );
        fwrite( Vec_IntArray(p->vObjClasses), 1, 4*Gia_ManObjNum(p), pFile );
    }
    // write object classes
    if ( p->vEquLitIds )
    {
        fprintf( pFile, "y" );
        Gia_FileWriteBufferSize( pFile, 4*Gia_ManObjNum(p) );
        assert( Vec_IntSize(p->vEquLitIds) == Gia_ManObjNum(p) );
        fwrite( Vec_IntArray(p->vEquLitIds), 1, 4*Gia_ManObjNum(p), pFile );
        if ( fVerbose ) printf( "Finished writing extension \"y\".\n" );
    }
    // write name
    if ( p->pName )
    {
        fprintf( pFile, "n" );
        Gia_FileWriteBufferSize( pFile, strlen(p->pName)+1 );
        fwrite( p->pName, 1, strlen(p->pName), pFile );
        fprintf( pFile, "%c", '\0' );
    }
    // write comments
    if ( fWriteNewLine )
        fprintf( pFile, "c\n" );
    if ( !fSkipComment ) {
        fprintf( pFile, "\nThis file was produced by the GIA package in ABC on %s\n", Gia_TimeStamp() );
        fprintf( pFile, "For information about AIGER format, refer to %s\n", "http://fmv.jku.at/aiger" );
    }
    fSuccess = !ferror( pFile );
finish:
    if ( fclose(pFile) != 0 )
        fSuccess = 0;
    if ( p != pInit )
    {
        Gia_ManTransferTiming( pInit, p );
        Gia_ManStop( p );
    }
    return fSuccess;
}

/**Function*************************************************************

  Synopsis    [Writes binary AIGER using the existing void-returning interface.]

***********************************************************************/
void Gia_AigerWriteS( Gia_Man_t * p, char * pFileName, int fWriteSymbols, int fCompact, int fWriteNewLine, int fSkipComment )
{
    Gia_AigerWriteChecked( p, pFileName, fWriteSymbols, fCompact, fWriteNewLine, fSkipComment );
}

/**Function*************************************************************

  Synopsis    [Writes the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Gia_AigerWrite( Gia_Man_t * pInit, char * pFileName, int fWriteSymbols, int fCompact, int fWriteNewLine )
{
     Gia_AigerWriteS( pInit, pFileName, fWriteSymbols, fCompact, fWriteNewLine, 0 );
}

/**Function*************************************************************

  Synopsis    [Writes the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Gia_DumpAiger( Gia_Man_t * p, char * pFilePrefix, int iFileNum, int nFileNumDigits )
{
    char Buffer[100];
    sprintf( Buffer, "%s%0*d.aig", pFilePrefix, nFileNumDigits, iFileNum );
    Gia_AigerWrite( p, Buffer, 0, 0, 0 );
}

/**Function*************************************************************

  Synopsis    [Writes the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Gia_AigerWriteSimple( Gia_Man_t * pInit, char * pFileName )
{
    FILE * pFile;
    Vec_Str_t * vStr;
    if ( Gia_ManPoNum(pInit) == 0 )
    {
        printf( "Gia_AigerWriteSimple(): AIG cannot be written because it has no POs.\n" );
        return;
    }
    // start the output stream
    pFile = fopen( pFileName, "wb" );
    if ( pFile == NULL )
    {
        fprintf( stdout, "Gia_AigerWriteSimple(): Cannot open the output file \"%s\".\n", pFileName );
        return;
    }
    // write the buffer
    vStr = Gia_AigerWriteIntoMemoryStr( pInit );
    fwrite( Vec_StrArray(vStr), 1, Vec_StrSize(vStr), pFile );
    Vec_StrFree( vStr );
    fclose( pFile );
}



/**Function*************************************************************

  Synopsis    [Simple AIGER reader/writer.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline unsigned Aiger_ReadUnsigned( FILE * pFile )
{
    unsigned x = 0, i = 0;
    unsigned char ch;
    while ((ch = fgetc(pFile)) & 0x80)
        x |= (ch & 0x7f) << (7 * i++);
    return x | (ch << (7 * i));
}
static inline void Aiger_WriteUnsigned( FILE * pFile, unsigned x )
{
    unsigned char ch;
    while (x & ~0x7f)
    {
        ch = (x & 0x7f) | 0x80;
        fputc( ch, pFile );
        x >>= 7;
    }
    ch = x;
    fputc( ch, pFile );
}
int * Aiger_Read( char * pFileName, int * pnObjs, int * pnIns, int * pnLats, int * pnOuts, int * pnAnds )
{
    int i, Temp, Value = 0, nTotal, nObjs, nIns, nLats, nOuts, nAnds, * pObjs;
    FILE * pFile = fopen( pFileName, "rb" );
    if ( pFile == NULL )
    {
        fprintf( stdout, "Aiger_Read(): Cannot open the output file \"%s\".\n", pFileName );
        return NULL;
    }
    if ( fgetc(pFile) != 'a' || fgetc(pFile) != 'i' || fgetc(pFile) != 'g' )
    {
        fprintf( stdout, "Aiger_Read(): Can only read binary AIGER.\n" );
        fclose( pFile );
        return NULL;
    }
    if ( fscanf(pFile, "%d %d %d %d %d", &nTotal, &nIns, &nLats, &nOuts, &nAnds) != 5 )
    {
        fprintf( stdout, "Aiger_Read(): Cannot read the header line.\n" );
        fclose( pFile );
        return NULL;
    }
    if ( nTotal != nIns + nLats + nAnds )
    {
        fprintf( stdout, "The number of objects does not match.\n" );
        fclose( pFile );
        return NULL;
    }
    nObjs = 1 + nIns + 2*nLats + nOuts + nAnds;
    pObjs = ABC_CALLOC( int, nObjs * 2 );
    // read flop input literals
    for ( i = 0; i < nLats; i++ )
    {
        while ( fgetc(pFile) != '\n' );
        Value += fscanf( pFile, "%d", &Temp );
        pObjs[2*(nObjs-nLats+i)+0] = Temp;
        pObjs[2*(nObjs-nLats+i)+1] = Temp;
    }
    // read output literals
    for ( i = 0; i < nOuts; i++ )
    {
        while ( fgetc(pFile) != '\n' );
        Value += fscanf( pFile, "%d", &Temp );
        pObjs[2*(nObjs-nOuts-nLats+i)+0] = Temp;
        pObjs[2*(nObjs-nOuts-nLats+i)+1] = Temp;
    }
    assert( Value == nLats + nOuts );
    // read the binary part
    while ( fgetc(pFile) != '\n' );
    for ( i = 0; i < nAnds; i++ )
    {
        int uLit  = 2*(1 + nIns + nLats + i);
        int uLit1 = uLit  - Aiger_ReadUnsigned( pFile );
        int uLit0 = uLit1 - Aiger_ReadUnsigned( pFile );
        pObjs[2*(1+nIns+nLats+i)+0] = uLit0;
        pObjs[2*(1+nIns+nLats+i)+1] = uLit1;
    }
    fclose( pFile );
    if ( pnObjs ) *pnObjs = nObjs;
    if ( pnIns )  *pnIns  = nIns;
    if ( pnLats ) *pnLats = nLats;
    if ( pnOuts ) *pnOuts = nOuts;
    if ( pnAnds ) *pnAnds = nAnds;
    return pObjs;
}
void Aiger_Write( char * pFileName, int * pObjs, int nObjs, int nIns, int nLats, int nOuts, int nAnds )
{
    FILE * pFile = fopen( pFileName, "wb" ); int i;
    if ( pFile == NULL )
    {
        fprintf( stdout, "Aiger_Write(): Cannot open the output file \"%s\".\n", pFileName );
        return;
    }
    fprintf( pFile, "aig %d %d %d %d %d\n", nIns + nLats + nAnds, nIns, nLats, nOuts, nAnds );
    for ( i = 0; i < nLats; i++ )
        fprintf( pFile, "%d\n", pObjs[2*(nObjs-nLats+i)+0] );
    for ( i = 0; i < nOuts; i++ )
        fprintf( pFile, "%d\n", pObjs[2*(nObjs-nOuts-nLats+i)+0] );
    for ( i = 0; i < nAnds; i++ )
    {
        int uLit  = 2*(1 + nIns + nLats + i);
        int uLit0 = pObjs[2*(1+nIns+nLats+i)+0];
        int uLit1 = pObjs[2*(1+nIns+nLats+i)+1];
        Aiger_WriteUnsigned( pFile, uLit  - uLit1 );
        Aiger_WriteUnsigned( pFile, uLit1 - uLit0 );
    }
    fprintf( pFile, "c\n" );
    fclose( pFile );
}
void Aiger_Test( char * pFileNameIn, char * pFileNameOut )
{
    int nObjs, nIns, nLats, nOuts, nAnds, * pObjs = Aiger_Read( pFileNameIn, &nObjs, &nIns, &nLats, &nOuts, &nAnds );
    if ( pObjs == NULL )
        return;
    printf( "Read input file \"%s\".\n", pFileNameIn );
    Aiger_Write( pFileNameOut, pObjs, nObjs, nIns, nLats, nOuts, nAnds );
    printf( "Written output file \"%s\".\n", pFileNameOut );
    ABC_FREE( pObjs );
}

/*
int main( int argc, char ** argv )
{
    if ( argc != 3 )
        return 0;
    Aiger_Test( argv[1], argv[2] );
    return 1;
}
*/

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
