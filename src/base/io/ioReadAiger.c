/**CFile****************************************************************

  FileName    [ioReadAiger.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Command processing package.]

  Synopsis    [Procedures to read binary AIGER format developed by
  Armin Biere, Johannes Kepler University (http://fmv.jku.at/)]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 16, 2006.]

  Revision    [$Id: ioReadAiger.c,v 1.00 2006/12/16 00:00:00 alanmi Exp $]

***********************************************************************/

// The code in this file is developed in collaboration with Mark Jarvin of Toronto.

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

#include "misc/bzlib/bzlib.h"
#include "misc/zlib/zlib.h"
#include "ioAbc.h"

ABC_NAMESPACE_IMPL_START


////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Extracts one unsigned AIG edge from the input buffer.]

  Description [This procedure is a slightly modified version of Armin Biere's
  procedure "unsigned decode (FILE * file)". ]
  
  SideEffects [Updates the current reading position.]

  SeeAlso     []

***********************************************************************/
static inline unsigned Io_ReadAigerDecode( char ** ppPos )
{
    unsigned x = 0, i = 0;
    unsigned char ch;

//    while ((ch = getnoneofch (file)) & 0x80)
    while ((ch = *(*ppPos)++) & 0x80)
        x |= (ch & 0x7f) << (7 * i++);

    return x | (ch << (7 * i));
}

/**Function*************************************************************

  Synopsis    [Reads one 4-byte big-endian integer, as in the AIGER extensions.]

  Description []

  SideEffects [Updates the current reading position.]

  SeeAlso     []

***********************************************************************/
static unsigned Io_ReadAigerInt( char ** ppPos )
{
    unsigned Value = ((unsigned char)(*ppPos)[0] << 24) | ((unsigned char)(*ppPos)[1] << 16) | ((unsigned char)(*ppPos)[2] << 8) | (unsigned char)(*ppPos)[3];
    *ppPos += 4;
    return Value;
}

/**Function*************************************************************

  Synopsis    [Detects the comment marker 'c' in the AIGER file.]

  Description [The comment marker is the letter 'c' NOT followed by a digit.
  A 'c' followed by a digit is a constraint symbol entry (for example "c0").]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Io_ReadAigerIsCommentMarker( char * pCur, char * pEnd )
{
    if ( pCur >= pEnd || *pCur != 'c' )
        return 0;
    return !( pCur + 1 < pEnd && pCur[1] >= '0' && pCur[1] <= '9' );
}

/**Function*************************************************************

  Synopsis    [Adds one entry to the fanout vector of a node.]

  Description [Duplicates the growth logic of Vec_IntPushMem() (cf. abcFanio.c),
  because the fanout vectors of the networks created with the memory manager
  are allocated from the stepped memory manager and cannot be reallocated
  with realloc().]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Io_ReadAigerFanoutPush( Abc_Ntk_t * pNtk, Abc_Obj_t * pObj, int Entry )
{
    Vec_Int_t * p = &pObj->vFanouts;
    if ( p->nSize == p->nCap )
    {
        int * pArray;
        int i;
        if ( p->nSize == 0 )
            p->nCap = 1;
        if ( pNtk->pMmStep )
            pArray = (int *)Mem_StepEntryFetch( pNtk->pMmStep, p->nCap * 8 );
        else
            pArray = ABC_ALLOC( int, p->nCap * 2 );
        if ( p->pArray )
        {
            for ( i = 0; i < p->nSize; i++ )
                pArray[i] = p->pArray[i];
            if ( pNtk->pMmStep )
                Mem_StepEntryRecycle( pNtk->pMmStep, (char *)p->pArray, p->nCap * 4 );
            else
                ABC_FREE( p->pArray );
        }
        p->nCap *= 2;
        p->pArray = pArray;
    }
    p->pArray[p->nSize++] = Entry;
}

/**Function*************************************************************

  Synopsis    [Decodes the encoded array of literals.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Int_t * Io_WriteDecodeLiterals( char ** ppPos, int nEntries )
{
    Vec_Int_t * vLits;
    int Lit, LitPrev, Diff, i;
    vLits = Vec_IntAlloc( nEntries );
    LitPrev = Io_ReadAigerDecode( ppPos );
    Vec_IntPush( vLits, LitPrev );
    for ( i = 1; i < nEntries; i++ )
    {
//        Diff = Lit - LitPrev;
//        Diff = (Lit < LitPrev)? -Diff : Diff;
//        Diff = ((2 * Diff) << 1) | (int)(Lit < LitPrev);
        Diff = Io_ReadAigerDecode( ppPos );
        Diff = (Diff & 1)? -(Diff >> 1) : Diff >> 1;
        Lit  = Diff + LitPrev;
        Vec_IntPush( vLits, Lit );
        LitPrev = Lit;
    }
    return vLits;
}


/**Function*************************************************************

  Synopsis    [Reads the file into a character buffer.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
typedef struct buflist {
  char buf[1<<20];
  int nBuf;
  struct buflist * next;
} buflist;

static char * Ioa_ReadLoadFileBz2Aig( char * pFileName, int * pFileSize )
{
    FILE    * pFile;
    int       nFileSize = 0;
    char    * pContents;
    BZFILE  * b;
    int       bzError;
    struct buflist * pNext;
    buflist * bufHead = NULL, * buf = NULL;
    int RetValue;

    pFile = fopen( pFileName, "rb" );
    if ( pFile == NULL )
    {
        printf( "Ioa_ReadLoadFileBz2(): The file is unavailable (absent or open).\n" );
        return NULL;
    }
    b = BZ2_bzReadOpen(&bzError,pFile,0,0,NULL,0);
    if (bzError != BZ_OK) {
        printf( "Ioa_ReadLoadFileBz2(): BZ2_bzReadOpen() failed with error %d.\n",bzError );
        return NULL;
    }
    do {
        if (!bufHead)
            buf = bufHead = ABC_ALLOC( buflist, 1 );
        else
            buf = buf->next = ABC_ALLOC( buflist, 1 );
        nFileSize += buf->nBuf = BZ2_bzRead(&bzError,b,buf->buf,1<<20);
        buf->next = NULL;
    } while (bzError == BZ_OK);
    if (bzError == BZ_STREAM_END) {
        // we're okay
        char * p;
        int nBytes = 0;
        BZ2_bzReadClose(&bzError,b);
        p = pContents = ABC_ALLOC( char, nFileSize + 10 );
        buf = bufHead;
        do {
            memcpy(p+nBytes,buf->buf,(size_t)buf->nBuf);
            nBytes += buf->nBuf;
//        } while((buf = buf->next));
            pNext = buf->next;
            ABC_FREE( buf );
        } while((buf = pNext));
    } else if (bzError == BZ_DATA_ERROR_MAGIC) {
        // not a BZIP2 file
        BZ2_bzReadClose(&bzError,b);
        fseek( pFile, 0, SEEK_END );
        nFileSize = ftell( pFile );
        if ( nFileSize == 0 )
        {
            printf( "Ioa_ReadLoadFileBz2(): The file is empty.\n" );
            return NULL;
        }
        pContents = ABC_ALLOC( char, nFileSize + 10 );
        rewind( pFile );
        RetValue = fread( pContents, nFileSize, 1, pFile );
    } else { 
        // Some other error.
        printf( "Ioa_ReadLoadFileBz2(): Unable to read the compressed BLIF.\n" );
        return NULL;
    }
    fclose( pFile );
    // finish off the file with the spare .end line
    // some benchmarks suddenly break off without this line
//    strcpy( pContents + nFileSize, "\n.end\n" );
    *pFileSize = nFileSize;
    return pContents;
}

/**Function*************************************************************

  Synopsis    [Reads the file into a character buffer.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static char * Ioa_ReadLoadFileGzAig( char * pFileName, int * pFileSize )
{
    const int READ_BLOCK_SIZE = 100000;
    gzFile pFile;
    char * pContents;
    int amtRead, readBlock, nFileSize = READ_BLOCK_SIZE;
    pFile = gzopen( pFileName, "rb" ); // if pFileName doesn't end in ".gz" then this acts as a passthrough to fopen
    if ( pFile == NULL )
        return NULL;
    pContents = ABC_ALLOC( char, nFileSize );
    readBlock = 0;
    while ((amtRead = gzread(pFile, pContents + readBlock * READ_BLOCK_SIZE, READ_BLOCK_SIZE)) == READ_BLOCK_SIZE) {
        //printf("%d: read %d bytes\n", readBlock, amtRead);
        nFileSize += READ_BLOCK_SIZE;
        pContents = ABC_REALLOC(char, pContents, nFileSize);
        ++readBlock;
    }
    //printf("%d: read %d bytes\n", readBlock, amtRead);
    assert( amtRead != -1 ); // indicates a zlib error
    nFileSize -= (READ_BLOCK_SIZE - amtRead);
    gzclose(pFile);
    *pFileSize = nFileSize;
    return pContents;
}


/**Function*************************************************************

  Synopsis    [Reads the AIG in the binary AIGER format.]

  Description []
  
  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Ntk_t * Io_ReadAiger( char * pFileName, int fCheck )
{
    return Io_ReadAigerWithOptions( pFileName, fCheck, 0 );
}
Abc_Ntk_t * Io_ReadAigerWithOptions( char * pFileName, int fCheck, int fBadOnly )
{
    ProgressBar * pProgress;
    FILE * pFile;
    Vec_Ptr_t * vNodes, * vTerms;
    Vec_Int_t * vLits = NULL, * vChoices = NULL;
    Abc_Obj_t * pObj, * pNode0, * pNode1;
    Abc_Ntk_t * pNtkNew;
    int nTotal, nInputs, nOutputs, nLatches, nAnds;
    int nBad = 0, nConstr = 0, nJust = 0, nFair = 0;
    int nSkip;
    int nFileSize = -1, iTerm, nDigits, i;
    int fBadExt = 0;
    char * pContents, * pDrivers = NULL, * pSymbols, * pCur, * pName, * pType;
    unsigned uLit0, uLit1, uLit;
    int RetValue;

    // read the file into the buffer
    if ( Extra_FileIsType(pFileName, ".bz2", NULL, NULL) )
        pContents = Ioa_ReadLoadFileBz2Aig( pFileName, &nFileSize );
    else if ( Extra_FileIsType(pFileName, ".gz", NULL, NULL) )
        pContents = Ioa_ReadLoadFileGzAig( pFileName, &nFileSize );
    else
    {
//        pContents = Ioa_ReadLoadFile( pFileName );
        pFile = fopen( pFileName, "rb" );
        if ( pFile == NULL )
        {
            fprintf( stdout, "Cannot open input file \"%s\".\n", pFileName );
            return NULL;
        }
        nFileSize = Extra_FileSize( pFileName );
        pContents = ABC_ALLOC( char, nFileSize );
        RetValue = fread( pContents, nFileSize, 1, pFile );
        fclose( pFile );
    }


    // check if the input file format is correct
    if ( pContents == NULL || nFileSize < 4 || strncmp(pContents, "aig", 3) != 0 || (pContents[3] != ' ' && pContents[3] != '2') )
    {
        fprintf( stdout, "Wrong input file format.\n" );
        ABC_FREE( pContents );
        return NULL;
    }

    // read the parameters (M I L O A + B C J F)
    pCur = pContents;         while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of objects
    nTotal = atoi( pCur );    while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of inputs
    nInputs = atoi( pCur );   while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of latches
    nLatches = atoi( pCur );  while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of outputs
    nOutputs = atoi( pCur );  while ( *pCur != ' ' ) pCur++; pCur++;
    // read the number of nodes
    nAnds = atoi( pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
    if ( *pCur == ' ' )
    {
//        assert( nOutputs == 0 );
        // read the number of properties
        pCur++;
        nBad = atoi( pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nBad;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nConstr = atoi( pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nConstr;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nJust = atoi( pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nJust;
    }
    if ( *pCur == ' ' )
    {
        // read the number of properties
        pCur++;
        nFair = atoi( pCur );     while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
        nOutputs += nFair;
    }
    if ( *pCur != '\n' )
    {
        fprintf( stdout, "The parameter line is in a wrong format.\n" );
        ABC_FREE( pContents );
        return NULL;
    }
    pCur++;

    // check the parameters
    if ( nTotal != nInputs + nLatches + nAnds )
    {
        fprintf( stdout, "The number of objects does not match.\n" );
        ABC_FREE( pContents );
        return NULL;
    }
    if ( nJust || nFair )
    {
        fprintf( stdout, "Reading AIGER files with liveness properties is currently not supported.\n" );
        ABC_FREE( pContents );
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
    pNtkNew = Abc_NtkAlloc( ABC_NTK_STRASH, ABC_FUNC_AIG, 1 );
    pName = Extra_FileNameGeneric( pFileName );
    pNtkNew->pName = Extra_UtilStrsav( pName );
    pNtkNew->pSpec = Extra_UtilStrsav( pFileName );
    ABC_FREE( pName );
    pNtkNew->nConstrs = nConstr;

    // prepare the array of nodes
    vNodes = Vec_PtrAlloc( 1 + nInputs + nLatches + nAnds );
    Vec_PtrPush( vNodes, Abc_ObjNot( Abc_AigConst1(pNtkNew) ) );

    // create the PIs
    for ( i = 0; i < nInputs; i++ )
    {
        pObj = Abc_NtkCreatePi(pNtkNew);    
        Vec_PtrPush( vNodes, pObj );
    }
    // The file lists ordinary outputs before bad properties and constraints.
    nSkip = fBadOnly && nBad ? nOutputs - nBad - nConstr : 0;
    for ( i = nSkip; i < nOutputs; i++ )
    {
        pObj = Abc_NtkCreatePo(pNtkNew);   
    }
    // create the latches
    nDigits = Abc_Base10Log( nLatches );
    for ( i = 0; i < nLatches; i++ )
    {
        pObj = Abc_NtkCreateLatch(pNtkNew);
        Abc_LatchSetInit0( pObj );
        pNode0 = Abc_NtkCreateBi(pNtkNew);
        pNode1 = Abc_NtkCreateBo(pNtkNew);
        Abc_ObjAddFanin( pObj, pNode0 );
        Abc_ObjAddFanin( pNode1, pObj );
        Vec_PtrPush( vNodes, pNode1 );
        // assign names to latch and its input
//        Abc_ObjAssignName( pObj, Abc_ObjNameDummy("_L", i, nDigits), NULL );
//        printf( "Creating latch %s with input %d and output %d.\n", Abc_ObjName(pObj), pNode0->Id, pNode1->Id );
    } 
    

    if ( pContents[3] == ' ' ) // standard AIGER
    {
        // remember the beginning of latch/PO literals
        pDrivers = pCur;
        // scroll to the beginning of the binary data
        for ( i = 0; i < nLatches + nOutputs; )
            if ( *pCur++ == '\n' )
                i++;
    }
    else // modified AIGER
    { 
        vLits = Io_WriteDecodeLiterals( &pCur, nLatches + nOutputs );
    }

    // create the AND gates
    pProgress = Extra_ProgressBarStart( stdout, nAnds );
    for ( i = 0; i < nAnds; i++ )
    {
        Extra_ProgressBarUpdate( pProgress, i, NULL );
        uLit = ((i + 1 + nInputs + nLatches) << 1);
        uLit1 = uLit  - Io_ReadAigerDecode( &pCur );
        uLit0 = uLit1 - Io_ReadAigerDecode( &pCur );
//        assert( uLit1 > uLit0 );
        pNode0 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit0 >> 1), uLit0 & 1 );
        pNode1 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit1 >> 1), uLit1 & 1 );
        assert( Vec_PtrSize(vNodes) == i + 1 + nInputs + nLatches );
        Vec_PtrPush( vNodes, Abc_AigAnd((Abc_Aig_t *)pNtkNew->pManFunc, pNode0, pNode1) );
    }
    Extra_ProgressBarStop( pProgress );

    // remember the place where symbols begin
    pSymbols = pCur;

    // read the latch driver literals
    pCur = pDrivers;
    if ( pContents[3] == ' ' ) // standard AIGER
    {
        Abc_NtkForEachLatchInput( pNtkNew, pObj, i )
        {
            uLit0 = atoi( pCur );  while ( *pCur != ' ' && *pCur != '\n' ) pCur++; 
            if ( *pCur == ' ' ) // read initial value
            {
                int Init;
                pCur++;
                Init = atoi( pCur );
                if ( Init == 0 )
                    Abc_LatchSetInit0( Abc_NtkBox(pNtkNew, i) );
                else if ( Init == 1 )
                    Abc_LatchSetInit1( Abc_NtkBox(pNtkNew, i) );
                else if ( Init == Abc_Var2Lit(1+Abc_NtkPiNum(pNtkNew)+i, 0) )
                {
                    // uninitialized value of the latch is the latch literal according to http://fmv.jku.at/hwmcc11/beyond1.pdf
                    Abc_LatchSetInitDc( Abc_NtkBox(pNtkNew, i) );
                }
                else
                {
                    fprintf( stdout, "The initial value of latch number %d is not recognized.\n", i );
                    goto fail;
                }
                while ( *pCur != ' ' && *pCur != '\n' ) pCur++;
            }
            if ( *pCur != '\n' )
            {
                fprintf( stdout, "The initial value of latch number %d is not recognized.\n", i );
                goto fail;
            }
            pCur++;

            pNode0 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );//^ (uLit0 < 2) );
            Abc_ObjAddFanin( pObj, pNode0 );
        }
        // read the PO driver literals
        for ( i = 0; i < nSkip; i++ )
            while ( *pCur++ != '\n' );
        Abc_NtkForEachPo( pNtkNew, pObj, i )
        {
            uLit0 = atoi( pCur );  while ( *pCur++ != '\n' );
            pNode0 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );//^ (uLit0 < 2) );
            Abc_ObjAddFanin( pObj, pNode0 );
        }
    }
    else
    {
        // read the latch driver literals
        Abc_NtkForEachLatchInput( pNtkNew, pObj, i )
        {
            uLit0 = Vec_IntEntry( vLits, i );
            pNode0 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Abc_ObjAddFanin( pObj, pNode0 );
        }
        // read the PO driver literals
        Abc_NtkForEachPo( pNtkNew, pObj, i )
        {
            uLit0 = Vec_IntEntry( vLits, i+nSkip+Abc_NtkLatchNum(pNtkNew) );
            pNode0 = Abc_ObjNotCond( (Abc_Obj_t *)Vec_PtrEntry(vNodes, uLit0 >> 1), (uLit0 & 1) );
            Abc_ObjAddFanin( pObj, pNode0 );
        }
        Vec_IntFree( vLits );
    }
 
    // read the names if present
    pCur = pSymbols;
    if ( pCur < pContents + nFileSize && !Io_ReadAigerIsCommentMarker( pCur, pContents + nFileSize ) )
    {
        int Counter = 0;
        int fNodeNames = 0;
        while ( pCur < pContents + nFileSize && !Io_ReadAigerIsCommentMarker( pCur, pContents + nFileSize ) )
        {
            // get the terminal type
            pType = pCur;
            if ( *pCur == 'o' && nSkip )
            {
                while ( *pCur++ != '\n' );
                continue;
            }
            if ( *pCur == 'i' )
                vTerms = pNtkNew->vPis;
            else if ( *pCur == 'l' )
                vTerms = pNtkNew->vBoxes;
            else if ( *pCur == 'o' || *pCur == 'b' || *pCur == 'c' || *pCur == 'j' || *pCur == 'f' )
                vTerms = pNtkNew->vPos;
            else if ( *pCur == 'n' )
            {
                fNodeNames++;
                while ( *pCur++ != '\n' );
                continue;
            }
            else
            {
//                fprintf( stdout, "Wrong terminal type.\n" );
                return NULL;
            }
            // get the terminal number
            iTerm = atoi( ++pCur );  while ( *pCur++ != ' ' );
            // AIGER numbers each section from zero.
            if ( *pType == 'b' )
                iTerm += Abc_NtkPoNum(pNtkNew) - nBad - nConstr;
            if ( *pType == 'c' )
                iTerm += Abc_NtkPoNum(pNtkNew) - nConstr;
            // get the node
            if ( iTerm >= Vec_PtrSize(vTerms) )
            {
                fprintf( stdout, "The number of terminal is out of bound.\n" );
                return NULL;
            }
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vTerms, iTerm );
            if ( *pType == 'l' )
                pObj = Abc_ObjFanout0(pObj);
            // assign the name
            pName = pCur;          while ( *pCur++ != '\n' );
            // assign this name 
            *(pCur-1) = 0;
            Abc_ObjAssignName( pObj, pName, NULL );
            if ( *pType == 'l' )
            {
                Abc_ObjAssignName( Abc_ObjFanin0(pObj), Abc_ObjName(pObj), "L" );
                Abc_ObjAssignName( Abc_ObjFanin0(Abc_ObjFanin0(pObj)), Abc_ObjName(pObj), "_in" );
            }
            // mark the node as named
            pObj->pCopy = (Abc_Obj_t *)Abc_ObjName(pObj);
        } 

        // assign the remaining names
        Abc_NtkForEachPi( pNtkNew, pObj, i )
        {
            if ( pObj->pCopy ) continue;
            Abc_ObjAssignName( pObj, Abc_ObjName(pObj), NULL );
            Counter++;
        }
        Abc_NtkForEachLatchOutput( pNtkNew, pObj, i )
        {
            if ( pObj->pCopy ) continue;
            Abc_ObjAssignName( pObj, Abc_ObjName(pObj), NULL );
            Abc_ObjAssignName( Abc_ObjFanin0(pObj), Abc_ObjName(pObj), "L" );
            Abc_ObjAssignName( Abc_ObjFanin0(Abc_ObjFanin0(pObj)), Abc_ObjName(pObj), "_in" );
            Counter++;
        }
        Abc_NtkForEachPo( pNtkNew, pObj, i )
        {
            if ( pObj->pCopy ) continue;
            Abc_ObjAssignName( pObj, Abc_ObjName(pObj), NULL );
            Counter++;
        }
//        if ( Counter )
//            printf( "Io_ReadAiger(): Added %d default names for nameless I/O/register objects.\n", Counter );
        if ( fNodeNames )
            printf( "Io_ReadAiger(): The names of internal nodes are not supported. Ignoring %d node names.\n", fNodeNames );
    }
    else
    {
//        printf( "Io_ReadAiger(): I/O/register names are not given. Generating short names.\n" );
        Abc_NtkShortNames( pNtkNew );
    }

    // read the name of the model if given
    // (pCur is at the comment marker 'c', either right after the ANDs or after the symbol table)
    if ( pCur + 1 < pContents + nFileSize && *pCur == 'c' )
    {
        pCur++;
        // read the extensions, skipping the known ones, until the model name or an unknown one
        while ( pCur + 8 < pContents + nFileSize )
        {
            if ( *pCur == 'q' ) // choices
            {
                char * pCurTemp;
                unsigned nSize, nPairs, k, iRepr, iNode;
                pCur++;
                nSize  = Io_ReadAigerInt( &pCur );
                nPairs = Io_ReadAigerInt( &pCur );
                pCurTemp = pCur - 4 + nSize;
                if ( pCurTemp > pContents + nFileSize || pCur + 8 * (size_t)nPairs != pCurTemp )
                {
                    printf( "Io_ReadAiger: Extension \"q\" is corrupted. Choices are ignored.\n" );
                    if ( vChoices )
                        Vec_IntFree( vChoices ), vChoices = NULL;
                    fBadExt = 1;
                    break;
                }
                if ( vChoices == NULL )
                    vChoices = Vec_IntAlloc( 2 * (int)nPairs );
                for ( k = 0; k < nPairs; k++ )
                {
                    iRepr = Io_ReadAigerInt( &pCur );
                    iNode = Io_ReadAigerInt( &pCur );
                    if ( iRepr <= iNode || iNode == 0 || iRepr >= (unsigned)Vec_PtrSize(vNodes) )
                    {
                        printf( "Io_ReadAiger: Extension \"q\" contains an invalid pair (%d, %d). Choices are ignored.\n", (int)iRepr, (int)iNode );
                        Vec_IntFree( vChoices ), vChoices = NULL;
                        fBadExt = 1;
                        break;
                    }
                    Vec_IntPush( vChoices, (int)iRepr );
                    Vec_IntPush( vChoices, (int)iNode );
                }
                if ( fBadExt )
                    break;
                continue;
            }
            // the extensions written by the GIA package have the format <letter> <4-byte size> <data>
            if ( *pCur && strchr( "abcdefghijkmoprstuvwy", *pCur ) )
            {
                unsigned nSize;
                pCur++;
                nSize = Io_ReadAigerInt( &pCur );
                if ( pContents + nFileSize - pCur < (long)nSize )
                {
                    fBadExt = 1;
                    break;
                }
                pCur += nSize;
                continue;
            }
            break;
        }
        // read the model name, given as a GIA-style record "n" <4-byte length> <name> <0>
        if ( !fBadExt && pContents + nFileSize - pCur > 5 && *pCur == 'n' )
        {
            unsigned nSize;
            pCur++;
            nSize = Io_ReadAigerInt( &pCur );
            if ( nSize > 1 && pCur + nSize <= pContents + nFileSize && pCur[nSize-1] == 0 )
            {
                ABC_FREE( pNtkNew->pName );
                pNtkNew->pName = Extra_UtilStrsav( pCur );
            }
        }
    }

    // skipping the comments
    ABC_FREE( pContents );

    // remove the extra nodes
    if ( vChoices == NULL )
    {
        Vec_PtrFree( vNodes );
        Abc_AigCleanup( (Abc_Aig_t *)pNtkNew->pManFunc );
    }
    else
    {
        Vec_Int_t * vMarks;
        Vec_Ptr_t * vClass;
        Abc_Obj_t * pHi, * pLo, * pObj, * pRepr, * pFanin;
        int iEntry, k = 0;
        // filter out the pairs that do not reference AND nodes
        for ( iEntry = 0; iEntry < Vec_IntSize(vChoices); iEntry += 2 )
        {
            pHi = (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry) );
            pLo = (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry+1) );
            if ( !Abc_ObjIsComplement(pHi) && !Abc_ObjIsComplement(pLo) &&
                 Abc_ObjIsNode(pHi) && Abc_ObjFaninNum(pHi) == 2 &&
                 Abc_ObjIsNode(pLo) && Abc_ObjFaninNum(pLo) == 2 )
            {
                Vec_IntWriteEntry( vChoices, k++, Vec_IntEntry(vChoices, iEntry) );
                Vec_IntWriteEntry( vChoices, k++, Vec_IntEntry(vChoices, iEntry+1) );
            }
        }
        Vec_IntShrink( vChoices, k );
        // temporarily add a dummy fanout to each choice node so that the cleanup
        // below does not remove them as dangling nodes (adding a real entry keeps
        // the fanout array consistent with its size while other nodes are deleted)
        for ( iEntry = 0; iEntry < Vec_IntSize(vChoices); iEntry++ )
            Io_ReadAigerFanoutPush( pNtkNew, (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry) ), -1 );
        Abc_AigCleanup( (Abc_Aig_t *)pNtkNew->pManFunc );
        // remove the dummy fanouts and set up the links given by the pairs
        // (the links are decreasing because the pairs are checked to be so)
        vMarks = Vec_IntStart( Vec_PtrSize(vNodes) );
        for ( iEntry = 0; iEntry < Vec_IntSize(vChoices); iEntry += 2 )
        {
            pHi = (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry) );
            pLo = (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry+1) );
            Vec_IntPop( &pHi->vFanouts );
            Vec_IntPop( &pLo->vFanouts );
            if ( pHi == pLo ) // structural hashing merged the two gates into one node
                continue;
            pHi->pData = pLo;
            Vec_IntWriteEntry( vMarks, Vec_IntEntry(vChoices, iEntry+1), 1 );
        }
        // rechain each class starting from its representative, which is the only
        // node of the class with fanouts (the largest node of the class is not
        // necessarily the representative, e.g., in the networks created by &put).
        // Only the nodes referenced by the pairs are visited here, because they
        // are guaranteed to have survived the cleanup; the other entries of the
        // file-ID table may point to the nodes removed by the cleanup.
        vClass = Vec_PtrAlloc( 100 );
        for ( iEntry = 0; iEntry < Vec_IntSize(vChoices); iEntry += 2 )
        {
            pObj = (Abc_Obj_t *)Vec_PtrEntry( vNodes, Vec_IntEntry(vChoices, iEntry) );
            if ( pObj->pData == NULL || Vec_IntEntry(vMarks, Vec_IntEntry(vChoices, iEntry)) )
                continue;
            // collect the class and find its representative
            Vec_PtrClear( vClass );
            for ( pFanin = pObj; pFanin; pFanin = (Abc_Obj_t *)pFanin->pData )
                Vec_PtrPush( vClass, pFanin );
            pRepr = NULL;
            Vec_PtrForEachEntry( Abc_Obj_t *, vClass, pFanin, k )
                if ( Abc_ObjFanoutNum(pFanin) > 0 )
                    pRepr = pFanin;
            if ( pRepr == NULL )
                continue;
            // rechain the class starting from the representative
            pObj = pRepr;
            Vec_PtrForEachEntry( Abc_Obj_t *, vClass, pFanin, k )
            {
                if ( pFanin == pRepr )
                    continue;
                pObj->pData = pFanin;
                pObj = pFanin;
            }
            pObj->pData = NULL;
        }
        Vec_PtrFree( vClass );
        Vec_IntFree( vMarks );
        Vec_IntFree( vChoices );
        Vec_PtrFree( vNodes );
    }

    // update polarity of the additional outputs
    if ( nBad || nConstr || nJust || nFair )
        Abc_NtkInvertConstraints( pNtkNew );

    // check the result
    if ( fCheck && !Abc_NtkCheckRead( pNtkNew ) )
    {
        printf( "Io_ReadAiger: The network check has failed.\n" );
        Abc_NtkDelete( pNtkNew );
        return NULL;
    }
    return pNtkNew;
fail:
    ABC_FREE( pContents );
    Vec_PtrFree( vNodes );
    Abc_NtkDelete( pNtkNew );
    return NULL;
}



////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END

