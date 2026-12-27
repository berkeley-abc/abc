/**CFile****************************************************************

  FileName    [sclLiberty.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Standard-cell library representation.]

  Synopsis    [Liberty parser.]

  Author      [Alan Mishchenko, Niklas Een]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - August 24, 2012.]

  Revision    [$Id: sclLiberty.c,v 1.0 2012/08/24 00:00:00 alanmi Exp $]

***********************************************************************/
#include <string.h>
#ifdef _WIN32
#include <shlwapi.h>
#pragma comment(lib, "shlwapi.lib")
#else 
#include <fnmatch.h>
#endif

#include "misc/zlib/zlib.h"
#include "sclLib.h"
#include "misc/st/st.h"
#include "misc/util/utilDec.h"
#include "map/mio/mio.h"

ABC_NAMESPACE_IMPL_START


////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

// #define ABC_MAX_LIB_STR_LEN 5000

// entry types
typedef enum { 
    SCL_LIBERTY_NONE = 0,        // 0:  unknown
    SCL_LIBERTY_PROC,            // 1:  procedure :  key(head){body}
    SCL_LIBERTY_EQUA,            // 2:  equation  :  key:head;
    SCL_LIBERTY_LIST             // 3:  list      :  key(head) 
} Scl_LibertyType_t;

typedef struct Scl_Pair_t_ Scl_Pair_t;
struct Scl_Pair_t_
{
    long            Beg;          // item beginning
    long            End;          // item end
};

typedef struct Scl_Item_t_ Scl_Item_t;
struct Scl_Item_t_
{
    int             Type;         // Scl_LibertyType_t
    long            iLine;        // file line where the item's spec begins
    Scl_Pair_t      Key;          // key part
    Scl_Pair_t      Head;         // head part 
    Scl_Pair_t      Body;         // body part
    long            Next;         // next item in the list 
    long            Child;        // first child item 
};

typedef struct Scl_Tree_t_ Scl_Tree_t;
struct Scl_Tree_t_
{
    char *          pFileName;    // input Liberty file name
    char *          pContents;    // file contents
    long            nContents;    // file size
    long            nLines;       // line counter
    long            nItems;       // number of items
    long            nItermAlloc;  // number of items allocated
    Scl_Item_t *    pItems;       // the items
    char *          pError;       // the error string
    abctime         clkStart;     // beginning time
    Vec_Str_t *     vBuffer;      // temp string buffer
};


static inline int          Scl_LibertyGlobMatch(const char * pattern, const char * string) {
    #ifdef _WIN32
    return PathMatchSpec(string, pattern); // if the compiler complains, add "-lshlwapi"
    #else
    return fnmatch(pattern, string, 0) == 0;
    #endif
}
static inline Scl_Item_t *  Scl_LibertyRoot( Scl_Tree_t * p )                                      { return p->pItems;                                                 }
static inline Scl_Item_t *  Scl_LibertyItem( Scl_Tree_t * p, long v )                               { assert( v < p->nItems ); return v < 0 ? NULL : p->pItems + v;     }
static inline long          Scl_LibertyCompare( Scl_Tree_t * p, Scl_Pair_t Pair, char * pStr )     { return strncmp( p->pContents+Pair.Beg, pStr, Pair.End-Pair.Beg ) || ((long)strlen(pStr) != Pair.End-Pair.Beg); }
static inline void          Scl_PrintWord( FILE * pFile, Scl_Tree_t * p, Scl_Pair_t Pair )         { char * pBeg = p->pContents+Pair.Beg, * pEnd = p->pContents+Pair.End; while ( pBeg < pEnd ) fputc( *pBeg++, pFile ); }
static inline void          Scl_PrintSpace( FILE * pFile, long nOffset )                           { long i; for ( i = 0; i < nOffset; i++ ) fputc(' ', pFile);         }
static inline long          Scl_LibertyItemId( Scl_Tree_t * p, Scl_Item_t * pItem )                { return pItem - p->pItems;                                         }

#define Scl_ItemForEachChild( p, pItem, pChild ) \
    for ( pChild = Scl_LibertyItem(p, pItem->Child); pChild; pChild = Scl_LibertyItem(p, pChild->Next) )
#define Scl_ItemForEachChildName( p, pItem, pChild, pName ) \
    for ( pChild = Scl_LibertyItem(p, pItem->Child); pChild; pChild = Scl_LibertyItem(p, pChild->Next) ) if ( Scl_LibertyCompare(p, pChild->Key, pName) ) {} else

static Mio_SeqLib_t * Scl_LibertyReadSeq( Scl_Tree_t * p, SC_DontUse dont_use );

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Prints parse tree in Liberty format.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Scl_LibertyParseDumpItem( FILE * pFile, Scl_Tree_t * p, Scl_Item_t * pItem, int nOffset )
{
    if ( pItem->Type == SCL_LIBERTY_PROC )
    {
        Scl_PrintSpace( pFile, nOffset );
        Scl_PrintWord( pFile, p, pItem->Key );
        fprintf( pFile, "(" );
        Scl_PrintWord( pFile, p, pItem->Head );
        fprintf( pFile, ") {\n" );
        if ( Scl_LibertyItem(p, pItem->Child) )
            Scl_LibertyParseDumpItem( pFile, p, Scl_LibertyItem(p, pItem->Child), nOffset + 2 );
        Scl_PrintSpace( pFile, nOffset );
        fprintf( pFile, "}\n" );
    }
    else if ( pItem->Type == SCL_LIBERTY_EQUA )
    {
        Scl_PrintSpace( pFile, nOffset );
        Scl_PrintWord( pFile, p, pItem->Key );
        fprintf( pFile, " : " );
        Scl_PrintWord( pFile, p, pItem->Head );
        fprintf( pFile, ";\n" );
    }
    else if ( pItem->Type == SCL_LIBERTY_LIST )
    {
        Scl_PrintSpace( pFile, nOffset );
        Scl_PrintWord( pFile, p, pItem->Key );
        fprintf( pFile, "(" );
        Scl_PrintWord( pFile, p, pItem->Head );
        fprintf( pFile, ");\n" );
    }
    else assert( 0 );
    if ( Scl_LibertyItem(p, pItem->Next) )
        Scl_LibertyParseDumpItem( pFile, p, Scl_LibertyItem(p, pItem->Next), nOffset );
}
int Scl_LibertyParseDump( Scl_Tree_t * p, char * pFileName )
{
    FILE * pFile;
    if ( pFileName == NULL )
        pFile = stdout;
    else
    {
        pFile = fopen( pFileName, "w" );
        if ( pFile == NULL )
        {
            printf( "Scl_LibertyParseDump(): The output file is unavailable (absent or open).\n" );
            return 0;
        }
    }
    Scl_LibertyParseDumpItem( pFile, p, Scl_LibertyRoot(p), 0 );
    if ( pFile != stdout )
        fclose( pFile );
    return 1;
}


/**Function*************************************************************

  Synopsis    [Gets the name to write.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
long Scl_LibertyCountItems( char * pBeg, char * pEnd )
{
    long Counter = 0;
    for ( ; pBeg < pEnd; pBeg++ )
        Counter += (*pBeg == '(' || *pBeg == ':');
    return Counter;
}
// removes C-style comments
/*
void Scl_LibertyWipeOutComments( char * pBeg, char * pEnd )
{
    char * pCur, * pStart;
    for ( pCur = pBeg; pCur < pEnd; pCur++ )
    if ( pCur[0] == '/' && pCur[1] == '*' )
        for ( pStart = pCur; pCur < pEnd; pCur++ )
        if ( pCur[0] == '*' && pCur[1] == '/' )
        {
            for ( ; pStart < pCur + 2; pStart++ )
            if ( *pStart != '\n' ) *pStart = ' ';
            break;
        }
}
*/
void Scl_LibertyWipeOutComments( char * pBeg, char * pEnd )
{
    char * pCur, * pStart;
    for ( pCur = pBeg; pCur < pEnd-1; pCur++ )
        if ( pCur[0] == '/' && pCur[1] == '*' )
        {
            for ( pStart = pCur; pCur < pEnd-1; pCur++ )
                if ( pCur[0] == '*' && pCur[1] == '/' )
                {
                    for ( ; pStart < pCur + 2; pStart++ )
                    if ( *pStart != '\n' ) *pStart = ' ';
                    break;
                }
        }
        else if ( pCur[0] == '/' && pCur[1] == '/' )
        {
            for ( pStart = pCur; pCur < pEnd; pCur++ )
                if ( pCur[0] == '\n' || pCur == pEnd-1 )
                {
                    for ( ; pStart < pCur; pStart++ ) *pStart = ' ';
                    break;
                }
        }
}
static inline long Scl_LibertyCharIsSpace( char c )
{
    return c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\\';
}
static inline long Scl_LibertySkipSpaces( Scl_Tree_t * p, char ** ppPos, char * pEnd, int fStopAtNewLine )
{
    char * pPos = *ppPos;
    for ( ; pPos < pEnd; pPos++ )
    {
        if ( *pPos == '\n' )
        {
            p->nLines++;
            if ( fStopAtNewLine )
                break;
        }        
        if ( !Scl_LibertyCharIsSpace(*pPos) )
            break;
    }
    *ppPos = pPos;
    return pPos == pEnd;
}
// skips entry delimited by " :;(){}" and returns 1 if reached the end
static inline long Scl_LibertySkipEntry( char ** ppPos, char * pEnd )
{
    char * pPos = *ppPos;
    if ( *pPos == '\"' )
    {
        for ( pPos++; pPos < pEnd; pPos++ )
            if ( *pPos == '\"' )
            {
                pPos++;
                break;
            }
    }
    else
    {
        for ( ; pPos < pEnd; pPos++ )
            if ( *pPos == ' ' || *pPos == '\r' || *pPos == '\n' || *pPos == '\t' ||
                 *pPos == ':' || *pPos == ';'  || 
                 *pPos == '(' || *pPos == ')'  || 
                 *pPos == '{' || *pPos == '}' )
                break;
    }
    *ppPos = pPos;
    return pPos == pEnd;
}
// finds the matching closing symbol
static inline char * Scl_LibertyFindMatch( char * pPos, char * pEnd )
{
    const char Open = *pPos, Close = Open == '(' ? ')' : '}';
    long Depth = 1;
    assert( Open == '(' || Open == '{' );
    ++pPos;
    // Search bounded runs of table data with the system byte scanner.
    // As in the original parser, count all nested delimiters, even in strings.
    while ( pPos < pEnd )
    {
        char * pStop = (char *)memchr( pPos, Close, pEnd - pPos );
        char * pStart;
        if ( !pStop ) break;
        while ( (pStart = (char *)memchr( pPos, Open, pStop - pPos )) != NULL )
            ++Depth, pPos = pStart + 1;
        if ( --Depth == 0 ) return pStop;
        pPos = pStop + 1;
    }
    return NULL;
}
// Preserve the line count, including newlines inside tables, and trim only the ends.
static inline Scl_Pair_t Scl_LibertyUpdateHead( Scl_Tree_t * p, Scl_Pair_t Head )
{
    char * pBeg = p->pContents + Head.Beg;
    char * pEnd = p->pContents + Head.End;
    char * pChar = pBeg;
    while ( pChar < pEnd && (pChar = (char *)memchr(pChar, '\n', pEnd - pChar)) != NULL )
        ++p->nLines, ++pChar;
    while ( pBeg < pEnd && Scl_LibertyCharIsSpace(*pBeg) ) ++pBeg;
    if ( pBeg == pEnd ) return Head;
    while ( Scl_LibertyCharIsSpace(pEnd[-1]) ) --pEnd;
    Head.Beg = pBeg - p->pContents;
    Head.End = pEnd - p->pContents;
    return Head;
}
// returns new item
static inline Scl_Item_t * Scl_LibertyNewItem( Scl_Tree_t * p, int Type )
{
    p->pItems[p->nItems].iLine = p->nLines;
    p->pItems[p->nItems].Type  = Type;
    p->pItems[p->nItems].Child = -1;
    p->pItems[p->nItems].Next  = -1;
    return p->pItems + p->nItems++;
}


/**Function*************************************************************

  Synopsis    [Gets the name to write.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
char * Scl_LibertyReadString( Scl_Tree_t * p, Scl_Pair_t Pair )   
{ 
    // static char Buffer[ABC_MAX_LIB_STR_LEN]; 
    char * Buffer;
    if ( Pair.End - Pair.Beg + 2 > Vec_StrSize(p->vBuffer) )
        Vec_StrFill( p->vBuffer, Pair.End - Pair.Beg + 100, '\0' );
    Buffer = Vec_StrArray( p->vBuffer );
    strncpy( Buffer, p->pContents+Pair.Beg, Pair.End-Pair.Beg ); 
    if ( Pair.Beg < Pair.End && Buffer[0] == '\"' )
    {
        assert( Buffer[Pair.End-Pair.Beg-1] == '\"' );
        Buffer[Pair.End-Pair.Beg-1] = 0;
        return Buffer + 1;
    }
    Buffer[Pair.End-Pair.Beg] = 0;
    return Buffer;
}
long Scl_LibertyItemNum( Scl_Tree_t * p, Scl_Item_t * pRoot, char * pName )
{
    Scl_Item_t * pItem;
    long Counter = 0;
    Scl_ItemForEachChildName( p, pRoot, pItem, pName )
        Counter++;
    return Counter;
}

/**Function*************************************************************

  Synopsis    [Returns free item.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
long Scl_LibertyBuildItem( Scl_Tree_t * p, char ** ppPos, char * pEnd )
{
    Scl_Item_t * pItem;
    Scl_Pair_t Key, Head, Body;
    char * pNext, * pStop;
    if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 0 ) )
        return -2;
    Key.Beg = Key.End = *ppPos - p->pContents;
    if ( Scl_LibertySkipEntry( ppPos, pEnd ) )
        goto exit;
    Key.End = *ppPos - p->pContents;
    if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 0 ) )
        goto exit;
    pNext = *ppPos;
    if ( *pNext == ':' )
    {
        *ppPos = pNext + 1;
        if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 0 ) )
            goto exit;
        Head.Beg = *ppPos - p->pContents;
        if ( Scl_LibertySkipEntry( ppPos, pEnd ) )
            goto exit;
        Head.End = *ppPos - p->pContents;
        if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 1 ) )
            goto exit;
        pNext = *ppPos;
        while ( *pNext == '+' || *pNext == '-' || *pNext == '*' || *pNext == '/' )
        {
        (*ppPos) += 1;
            if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 0 ) )
                goto exit;
            if ( Scl_LibertySkipEntry( ppPos, pEnd ) )
                goto exit;
            Head.End = *ppPos - p->pContents;
            if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 1 ) )
                goto exit;
        pNext = *ppPos;
        }
        if ( *pNext != ';' && *pNext != '\n' )
            goto exit;
        *ppPos = pNext + 1;
        // end of equation
        pItem = Scl_LibertyNewItem( p, SCL_LIBERTY_EQUA );
        pItem->Key  = Key;
        pItem->Head = Scl_LibertyUpdateHead( p, Head );
        pItem->Next = Scl_LibertyBuildItem( p, ppPos, pEnd );
        if ( pItem->Next == -1 )
            goto exit;
        return Scl_LibertyItemId( p, pItem );
    }
    if ( *pNext == '(' )
    {
        pStop = Scl_LibertyFindMatch( pNext, pEnd );
        if ( !pStop ) goto exit;
        Head.Beg = pNext - p->pContents + 1;
        Head.End = pStop - p->pContents;
        *ppPos = pStop + 1;
        if ( Scl_LibertySkipSpaces( p, ppPos, pEnd, 0 ) )
        {
            // end of list
            pItem = Scl_LibertyNewItem( p, SCL_LIBERTY_LIST );
            pItem->Key  = Key;
            pItem->Head = Scl_LibertyUpdateHead( p, Head );
            return Scl_LibertyItemId( p, pItem );
        }
        pNext = *ppPos;
        if ( *pNext == '{' ) // beginning of body
        {
            pStop = Scl_LibertyFindMatch( pNext, pEnd );
            if ( !pStop ) goto exit;
            Body.Beg = pNext - p->pContents + 1;
            Body.End = pStop - p->pContents;
            // end of body
            pItem = Scl_LibertyNewItem( p, SCL_LIBERTY_PROC );
            pItem->Key  = Key;
            pItem->Head = Scl_LibertyUpdateHead( p, Head );
            pItem->Body = Body;
            *ppPos = pNext + 1;
            pItem->Child = Scl_LibertyBuildItem( p, ppPos, pStop );
            if ( pItem->Child == -1 )
                goto exit;
            *ppPos = pStop + 1;
            pItem->Next = Scl_LibertyBuildItem( p, ppPos, pEnd );
            if ( pItem->Next == -1 )
                goto exit;
            return Scl_LibertyItemId( p, pItem );
        }
        // end of list
        if ( *pNext == ';' )
            *ppPos = pNext + 1;
        pItem = Scl_LibertyNewItem( p, SCL_LIBERTY_LIST );
        pItem->Key  = Key;
        pItem->Head = Scl_LibertyUpdateHead( p, Head );
        pItem->Next = Scl_LibertyBuildItem( p, ppPos, pEnd );
        if ( pItem->Next == -1 )
            goto exit;
        return Scl_LibertyItemId( p, pItem );
    }
    if ( *pNext == ';' )
    {
        *ppPos = pNext + 1;
        return Scl_LibertyBuildItem(p, ppPos, pEnd);
    }
exit:
    if ( p->pError == NULL )
    {
        p->pError = ABC_ALLOC( char, 1000 );
        snprintf( p->pError, 1000, "File \"%s\". Line %6ld. Failed to parse entry \"%s\".\n",
            p->pFileName, p->nLines, Scl_LibertyReadString(p, Key) );
    }
    return -1;
}

/**Function*************************************************************

  Synopsis    [File management.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Scl_LibertyFixFileName( char * pFileName )
{
    char * pHead;
    for ( pHead = pFileName; *pHead; pHead++ )
        if ( *pHead == '>' )
            *pHead = '\\';
}
long Scl_LibertyFileSize( char * pFileName )
{
    FILE * pFile;
    long nFileSize;
    pFile = fopen( pFileName, "rb" );
    if ( pFile == NULL )
    {
        printf( "Scl_LibertyFileSize(): The input file is unavailable (absent or open).\n" );
        return 0;
    }
    fseek( pFile, 0, SEEK_END );  
    nFileSize = ftell( pFile ); 
    fclose( pFile );
    return nFileSize;
}

static char * Io_LibLoadFileGz( char * pFileName, long * pnFileSize )
{
    const int READ_BLOCK_SIZE = 100000;
    gzFile pFile;
    char * pContents;
    long amtRead, readBlock, nFileSize = READ_BLOCK_SIZE, nCapacity = READ_BLOCK_SIZE;
    pFile = gzopen( pFileName, "rb" ); // if pFileName doesn't end in ".gz" then this acts as a passthrough to fopen
    pContents = ABC_ALLOC( char, nCapacity );
    readBlock = 0;
    while ((amtRead = gzread(pFile, pContents + readBlock * READ_BLOCK_SIZE, READ_BLOCK_SIZE)) == READ_BLOCK_SIZE) {
        //Abc_Print( 1,"%d: read %d bytes\n", readBlock, amtRead);
        nFileSize += READ_BLOCK_SIZE;
        if ( nFileSize > nCapacity ) {
            nCapacity *= 2;
            pContents = ABC_REALLOC(char, pContents, nCapacity);
        }
        ++readBlock;
    }
    //Abc_Print( 1,"%d: read %d bytes\n", readBlock, amtRead);
    assert( amtRead != -1 ); // indicates a zlib error
    nFileSize -= (READ_BLOCK_SIZE - amtRead);
    gzclose(pFile);
    *pnFileSize = nFileSize;
    return pContents;
}

char * Scl_LibertyFileContents( char * pFileName, long * nContents )
{
    char * pContents = NULL;
    //if file ends in ".gz" then use gzopen
    if ( !strncmp(pFileName+strlen(pFileName)-3,".gz", 3) )
    {
        FILE * pFile = fopen( pFileName, "rb" );
        //char * pContents;
        long RetValue = 0;
        pContents = Io_LibLoadFileGz(  pFileName, nContents );
        if(pContents == NULL) {
            printf( "Scl_LibertyFileContents(): The input file is unavailable (absent or open).\n" );
            return NULL;
        }
        else {
            RetValue = 1;
        }
        fclose( pFile );
    }
    // original .lib file
    else
    {
        FILE * pFile = fopen( pFileName, "rb" );
        pContents = ABC_ALLOC( char, *nContents+1 );
        long RetValue = 0;
        RetValue = fread( pContents, *nContents, 1, pFile );
        fclose( pFile );
        pContents[*nContents] = 0;
    }
    return pContents;
}
void Scl_LibertyStringDump( char * pFileName, Vec_Str_t * vStr )
{
    FILE * pFile = fopen( pFileName, "wb" );
    long RetValue = 0;
    if ( pFile == NULL )
    {
        printf( "Scl_LibertyStringDump(): The output file is unavailable.\n" );
        return;
    }
    RetValue = fwrite( Vec_StrArray(vStr), 1, Vec_StrSize(vStr), pFile );
    fclose( pFile );
}

/**Function*************************************************************

  Synopsis    [Starts the parsing manager.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Scl_Tree_t * Scl_LibertyStart( char * pFileName )
{
    Scl_Tree_t * p;
    long RetValue;
    // read the file into the buffer
    Scl_LibertyFixFileName( pFileName );
    RetValue = Scl_LibertyFileSize( pFileName );
    if ( RetValue == 0 )
        return NULL;
    // start the manager
    p = ABC_ALLOC( Scl_Tree_t, 1 );
    memset( p, 0, sizeof(Scl_Tree_t) );
    p->clkStart  = Abc_Clock();
    p->nContents = RetValue;
    p->pContents = Scl_LibertyFileContents( pFileName, &p->nContents );
    // other 
    p->pFileName = Abc_UtilStrsav( pFileName );
    p->nItermAlloc = 10 + Scl_LibertyCountItems( p->pContents, p->pContents+p->nContents );
    p->pItems = ABC_CALLOC( Scl_Item_t, p->nItermAlloc );
    p->nItems = 0;
    p->nLines = 1;
    p->vBuffer = Vec_StrStart( 10 );
    return p;
}
void Scl_LibertyStop( Scl_Tree_t * p, int fVerbose )
{
    if ( fVerbose )
    {
        printf( "Memory = %7.2f MB. ", 1.0 * (p->nContents + p->nItermAlloc * sizeof(Scl_Item_t))/(1<<20) );
        ABC_PRT( "Time", Abc_Clock() - p->clkStart );
    }
    Vec_StrFree( p->vBuffer );
    ABC_FREE( p->pFileName );
    ABC_FREE( p->pContents );
    ABC_FREE( p->pItems );
    ABC_FREE( p->pError );
    ABC_FREE( p );
}
Scl_Tree_t * Scl_LibertyParse( char * pFileName, int fVerbose )
{
    Scl_Tree_t * p;
    char * pPos;
    if ( (p = Scl_LibertyStart(pFileName)) == NULL )
        return NULL;
    pPos = p->pContents;
    Scl_LibertyWipeOutComments( p->pContents, p->pContents+p->nContents );
    if ( Scl_LibertyBuildItem( p, &pPos, p->pContents + p->nContents ) != 0 )
    {
        if ( p->pError ) printf( "%s", p->pError );
        printf( "Parsing failed.  " );
        Abc_PrintTime( 1, "Parsing time", Abc_Clock() - p->clkStart );
        // Keep a complete library if parsing failed only after its closing brace.
        // Child is -1 on a body error and -2 for a valid empty body.
        if ( p->nItems == 0 || Scl_LibertyRoot(p)->Child == -1 ||
             Scl_LibertyCompare(p, Scl_LibertyRoot(p)->Key, (char *)"library") )
        {
            Scl_LibertyStop( p, 0 );
            return NULL;
        }
    }
    else if ( fVerbose )
    {
        printf( "Parsing finished successfully.  " );
        Abc_PrintTime( 1, "Parsing time", Abc_Clock() - p->clkStart );
    }
    return p;
}

/**Function*************************************************************

  Synopsis    [Fetching attributes.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Scl_LibertyReadCellIsFlop( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pAttr;
    Scl_ItemForEachChild( p, pCell, pAttr )
        if ( !Scl_LibertyCompare(p, pAttr->Key, "ff") ||
             !Scl_LibertyCompare(p, pAttr->Key, "latch") )
            return 1;
    return 0;
}
int Scl_LibertyReadCellIsDontUse( Scl_Tree_t * p, Scl_Item_t * pCell, SC_DontUse dont_use )
{
    Scl_Item_t * pAttr;
    Scl_ItemForEachChild( p, pCell, pAttr )
    {
        if ( !Scl_LibertyCompare(p, pAttr->Key, "dont_use") &&
             !strcmp(Scl_LibertyReadString(p, pAttr->Head), "true") )
            return 1;
        const char * cell_name = Scl_LibertyReadString(p, pCell->Head);
        for (int i = 0; i < dont_use.size; i++) {
            if (Scl_LibertyGlobMatch(dont_use.dont_use_list[i], cell_name)) {
                return 1;
            }
        }
    }
    return 0;
}
char * Scl_LibertyReadCellArea( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pArea;
    Scl_ItemForEachChildName( p, pCell, pArea, "area" )
        return Scl_LibertyReadString(p, pArea->Head);
    return 0;
}
char * Scl_LibertyReadCellLeakage( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pItem, * pChild;
    Scl_ItemForEachChildName( p, pCell, pItem, "cell_leakage_power" )
        return Scl_LibertyReadString(p, pItem->Head);
    // look for another type
    Scl_ItemForEachChildName( p, pCell, pItem, "leakage_power" )
    {
        Scl_ItemForEachChildName( p, pItem, pChild, "when" )
            break;
        if ( pChild && !Scl_LibertyCompare(p, pChild->Key, "when") )
            continue;
        Scl_ItemForEachChildName( p, pItem, pChild, "value" )
            return Scl_LibertyReadString(p, pChild->Head);
    }
    return 0;
}
char * Scl_LibertyReadPinFormula( Scl_Tree_t * p, Scl_Item_t * pPin )
{
    Scl_Item_t * pFunc;
    Scl_ItemForEachChildName( p, pPin, pFunc, "function" )
    {
        char * pFormula = Scl_LibertyReadString(p, pFunc->Head), * pCopy, * pCur;
        int fOperand = 0;
        if ( !strchr(pFormula, '^') )
            return pFormula;
        // Liberty gives XOR precedence over AND.  Parenthesize XOR groups so
        // the formula keeps its meaning in GENLIB and in the serialized SCL.
        pCopy = Abc_UtilStrsav( pFormula );
        Vec_StrClear( p->vBuffer );
        Vec_StrPush( p->vBuffer, '(' );
        for ( pCur = pCopy; *pCur; )
        {
            char c = *pCur++;
            if ( strchr(" \t\r\n", c) )
                continue;
            if ( strchr("*&+|", c) )
            {
                Vec_StrPush( p->vBuffer, ')' );
                Vec_StrPush( p->vBuffer, c );
                Vec_StrPush( p->vBuffer, '(' );
                fOperand = 0;
            }
            else if ( c == '^' )
            {
                Vec_StrPush( p->vBuffer, c );
                fOperand = 0;
            }
            else if ( c == ')' )
            {
                Vec_StrPrintStr( p->vBuffer, "))" );
                fOperand = 1;
            }
            else if ( c == '\'' )
                Vec_StrPush( p->vBuffer, c );
            else
            {
                if ( fOperand ) // implicit AND between adjacent operands
                    Vec_StrPrintStr( p->vBuffer, ")*(" );
                if ( c == '(' )
                    Vec_StrPrintStr( p->vBuffer, "((" );
                else
                    Vec_StrPush( p->vBuffer, c );
                fOperand = (c != '(' && c != '!');
                if ( fOperand )
                    while ( *pCur && !strchr(" \t\r\n()!'^*&+|", *pCur) )
                        Vec_StrPush( p->vBuffer, *pCur++ );
            }
        }
        Vec_StrPrintStr( p->vBuffer, ")" );
        Vec_StrPush( p->vBuffer, '\0' );
        ABC_FREE( pCopy );
        return Vec_StrArray( p->vBuffer );
    }
    return NULL;
}
int Scl_LibertyReadCellIsThreeState( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pPin, * pItem;
    Scl_ItemForEachChildName( p, pCell, pPin, "pin" )
        Scl_ItemForEachChildName( p, pPin, pItem, "three_state" )
            return 1;
    return 0;
}
long Scl_LibertyReadCellOutputNum( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pPin;
    long Counter = 0;
    Scl_ItemForEachChildName( p, pCell, pPin, "pin" )
        if ( Scl_LibertyReadPinFormula(p, pPin) )
            Counter++;
    return Counter;
}

/**Function*************************************************************

  Synopsis    [Parses the standard cell library in Liberty format.]

  Description [Writes the resulting file in Genlib format.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Str_t * Scl_LibertyReadGenlibStr( Scl_Tree_t * p, int fVerbose, SC_DontUse dont_use )
{
    Vec_Str_t * vStr;
    Scl_Item_t * pCell, * pOutput, * pInput;
    char * pFormula;
    vStr = Vec_StrAlloc( 1000 );
    Vec_StrPrintStr( vStr, "GATE          _const0_  0.000000  z=CONST0;\n" );
    Vec_StrPrintStr( vStr, "GATE          _const1_  0.000000  z=CONST1;\n" );
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pCell, "cell" )
    {
        if ( Scl_LibertyReadCellIsFlop(p, pCell) )
        {
            if ( fVerbose )  printf( "Scl_LibertyReadGenlib() skipped sequential cell \"%s\".\n", Scl_LibertyReadString(p, pCell->Head) );
            continue;
        }
        if ( Scl_LibertyReadCellIsDontUse(p, pCell, dont_use) )
        {
            if ( fVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" due to dont_use attribute.\n", Scl_LibertyReadString(p, pCell->Head) );
            continue;
        }
        if ( Scl_LibertyReadCellIsThreeState(p, pCell) )
        {
            if ( fVerbose )  printf( "Scl_LibertyReadGenlib() skipped three-state cell \"%s\".\n", Scl_LibertyReadString(p, pCell->Head) );
            continue;
        }
        if ( Scl_LibertyReadCellOutputNum(p, pCell) == 0 )
        {
            if ( fVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" without logic function.\n", Scl_LibertyReadString(p, pCell->Head) );
            continue;
        }
        // iterate through output pins
        Scl_ItemForEachChildName( p, pCell, pOutput, "pin" )
        {
            if ( !(pFormula = Scl_LibertyReadPinFormula(p, pOutput)) ) 
                continue;
            if ( !strcmp(pFormula, "0") || !strcmp(pFormula, "1") )
            {
                if ( fVerbose ) printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" with constant formula \"%s\".\n", Scl_LibertyReadString(p, pCell->Head), pFormula );
                break;
            }
            Vec_StrPrintStr( vStr, "GATE " );
            Vec_StrPrintStr( vStr, Scl_LibertyReadString(p, pCell->Head) );
            Vec_StrPrintStr( vStr, " " );
            Vec_StrPrintStr( vStr, Scl_LibertyReadCellArea(p, pCell) );
            Vec_StrPrintStr( vStr, " " );
            Vec_StrPrintStr( vStr, Scl_LibertyReadString(p, pOutput->Head) );
            Vec_StrPrintStr( vStr, "=" );
            Vec_StrPrintStr( vStr, Scl_LibertyReadPinFormula(p, pOutput) );
            Vec_StrPrintStr( vStr, ";\n" );
            // iterate through input pins
            Scl_ItemForEachChildName( p, pCell, pInput, "pin" )
            {
                if ( Scl_LibertyReadPinFormula(p, pInput) == NULL )
                    continue;
                Vec_StrPrintStr( vStr, "  PIN " );
                Vec_StrPrintStr( vStr, Scl_LibertyReadString(p, pInput->Head) );
                Vec_StrPrintStr( vStr, " UNKNOWN  1  999  1.00  0.00  1.00  0.00\n" );
            }
        }
    }
    Vec_StrPrintStr( vStr, "\n.end\n" );
    Vec_StrPush( vStr, '\0' );
//    printf( "%s", Vec_StrArray(vStr) );
    return vStr;
}

/**Function*************************************************************

  Synopsis    [Enabling debug output.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
//#define SCL_DEBUG
#ifdef SCL_DEBUG
static inline void Vec_StrPutI_( Vec_Str_t * vOut, int Val )     {  printf( "%d ",  Val );        Vec_StrPutI( vOut, Val );  }
static inline void Vec_StrPutW_( Vec_Str_t * vOut, word Val )    {  printf( "%lu ", (long)Val );  Vec_StrPutW( vOut, Val );  }
static inline void Vec_StrPutF_( Vec_Str_t * vOut, float Val )   {  printf( "%f ",  Val );        Vec_StrPutF( vOut, Val );  }
static inline void Vec_StrPutS_( Vec_Str_t * vOut, char * Val )  {  printf( "%s ",  Val );        Vec_StrPutS( vOut, Val );  }
static inline void Vec_StrPut_( Vec_Str_t * vOut )               {  printf( "\n" ); }
#else
static inline void Vec_StrPutI_( Vec_Str_t * vOut, int Val )     { Vec_StrPutI( vOut, Val );  }
static inline void Vec_StrPutW_( Vec_Str_t * vOut, word Val )    { Vec_StrPutW( vOut, Val );  }
static inline void Vec_StrPutF_( Vec_Str_t * vOut, float Val )   { Vec_StrPutF( vOut, Val );  }
static inline void Vec_StrPutS_( Vec_Str_t * vOut, char * Val )  { Vec_StrPutS( vOut, Val );  }
static inline void Vec_StrPut_( Vec_Str_t * vOut )               { }
#endif

/**Function*************************************************************

  Synopsis    [Parsing Liberty into internal data representation.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
char * Scl_LibertyReadDefaultWireLoad( Scl_Tree_t * p )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "default_wire_load" )
        return Scl_LibertyReadString(p, pItem->Head);
    return "";
}
char * Scl_LibertyReadDefaultWireLoadSel( Scl_Tree_t * p )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "default_wire_load_selection" )
        return Scl_LibertyReadString(p, pItem->Head);
    return "";
}
float Scl_LibertyReadDefaultMaxTrans( Scl_Tree_t * p )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "default_max_transition" )
        return atof(Scl_LibertyReadString(p, pItem->Head));
    return 0;
}
int Scl_LibertyReadTimeUnit( Scl_Tree_t * p )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "time_unit" )
    {
        char * pUnit = Scl_LibertyReadString(p, pItem->Head);
        // 9=1ns, 10=100ps, 11=10ps, 12=1ps
        if ( !strcmp(pUnit, "1ns") )
            return 9;
        if ( !strcmp(pUnit, "100ps") )
            return 10;
        if ( !strcmp(pUnit, "10ps") )
            return 11;
        if ( !strcmp(pUnit, "1ps") )
            return 12;
        break;
    }
    printf( "Liberty parser cannot read \"time_unit\".  Assuming   time_unit : \"1ns\".\n" );
    return 9;
}
float Scl_LibertyReadNomVoltage( Scl_Tree_t * p )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "nom_voltage" )
        return atof(Scl_LibertyReadString(p, pItem->Head));
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "operating_conditions" )
    {
        Scl_Item_t * pChild;
        Scl_ItemForEachChildName( p, pItem, pChild, "voltage" )
            return atof(Scl_LibertyReadString(p, pChild->Head));
    }
    return 1.0;
}
void Scl_LibertyReadLoadUnit( Scl_Tree_t * p, Vec_Str_t * vOut )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "capacitive_load_unit" )
    {
        // expecting (1.00,ff) or (1, pf) ... 12 or 15 for 'pf' or 'ff'
        char * pHead   = Scl_LibertyReadString(p, pItem->Head);
        char * pSave   = NULL;
        float First    = atof(Abc_UtilStrtok(pHead, " \t\n\r\\\",", &pSave));
        char * pSecond = Abc_UtilStrtok(NULL, " \t\n\r\\\",", &pSave);
        if ( pSecond && (!strcmp(pSecond, "pf") || !strcmp(pSecond, "pF")) )
        {
            Vec_StrPutF_( vOut, First );
            Vec_StrPutI_( vOut, 12 );
        }
        else if ( pSecond && (!strcmp(pSecond, "ff") || !strcmp(pSecond, "fF")) )
        {
            Vec_StrPutF_( vOut, First );
            Vec_StrPutI_( vOut, 15 );
        }
        else break;
        return;
    }
    printf( "Liberty parser cannot read \"capacitive_load_unit\". Assuming   capacitive_load_unit(1, pf).\n" );
    Vec_StrPutF_( vOut, 1.0 );
    Vec_StrPutI_( vOut, 12 );
}
void Scl_LibertyReadWireLoad( Scl_Tree_t * p, Vec_Str_t * vOut )
{
    Scl_Item_t * pItem, * pChild;
    Vec_StrPutI_( vOut, Scl_LibertyItemNum(p, Scl_LibertyRoot(p), "wire_load") );
    Vec_StrPut_( vOut );
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "wire_load" )
    {
        Vec_StrPutS_( vOut, Scl_LibertyReadString(p, pItem->Head) );
        Scl_ItemForEachChildName( p, pItem, pChild, "capacitance" )
            Vec_StrPutF_( vOut, atof(Scl_LibertyReadString(p, pChild->Head)) );
        Scl_ItemForEachChildName( p, pItem, pChild, "slope" )
            Vec_StrPutF_( vOut, atof(Scl_LibertyReadString(p, pChild->Head)) );
        Vec_StrPut_( vOut );
        Vec_StrPutI_( vOut, Scl_LibertyItemNum(p, pItem, "fanout_length") );
        Vec_StrPut_( vOut );
        Scl_ItemForEachChildName( p, pItem, pChild, "fanout_length" )
        {
            char * pHead  = Scl_LibertyReadString(p, pChild->Head);
            char * pSave  = NULL;
            int    First  = atoi( Abc_UtilStrtok(pHead, " ,", &pSave) );
            float  Second = atof( Abc_UtilStrtok(NULL, " ", &pSave) );
            Vec_StrPutI_( vOut, First );
            Vec_StrPutF_( vOut, Second );
            Vec_StrPut_( vOut );
        }
        Vec_StrPut_( vOut );
    }
    Vec_StrPut_( vOut );
}
void Scl_LibertyReadWireLoadSelect( Scl_Tree_t * p, Vec_Str_t * vOut )
{
    Scl_Item_t * pItem, * pChild;
    Vec_StrPutI_( vOut, Scl_LibertyItemNum(p, Scl_LibertyRoot(p), "wire_load_selection") );
    Vec_StrPut_( vOut );
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pItem, "wire_load_selection" )
    {
        Vec_StrPutS_( vOut, Scl_LibertyReadString(p, pItem->Head) );
        Vec_StrPut_( vOut );
        Vec_StrPutI_( vOut, Scl_LibertyItemNum(p, pItem, "wire_load_from_area") );
        Vec_StrPut_( vOut );
        Scl_ItemForEachChildName( p, pItem, pChild, "wire_load_from_area" )
        {
            char * pHead  = Scl_LibertyReadString(p, pChild->Head);
            char * pSave  = NULL;
            float  First  = atof( Abc_UtilStrtok(pHead, " ,", &pSave) );
            float  Second = atof( Abc_UtilStrtok(NULL, " ,", &pSave) );
            char * pThird = Abc_UtilStrtok(NULL, " ", &pSave);
            if ( pThird[0] == '\"' )
                assert(pThird[strlen(pThird)-1] == '\"'), pThird[strlen(pThird)-1] = 0, pThird++;
            Vec_StrPutF_( vOut, First );
            Vec_StrPutF_( vOut, Second );
            Vec_StrPutS_( vOut, pThird );
            Vec_StrPut_( vOut );
        }
        Vec_StrPut_( vOut );
    }
    Vec_StrPut_( vOut );
}
int Scl_LibertyReadDeriveStrength( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, pCell, pItem, "drive_strength" )
        return atoi(Scl_LibertyReadString(p, pItem->Head));
    return 0;
}
int Scl_LibertyReadPinDirection( Scl_Tree_t * p, Scl_Item_t * pPin )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, pPin, pItem, "direction" )
    {
        char * pToken = Scl_LibertyReadString(p, pItem->Head);
        if ( !strcmp(pToken, "input") )
            return 0;
        if ( !strcmp(pToken, "output") )
            return 1;
        if ( !strcmp(pToken, "internal") )
            return 2;
        break;
    }
    return -1;
}
float Scl_LibertyReadPinCap( Scl_Tree_t * p, Scl_Item_t * pPin, char * pName )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, pPin, pItem, pName )
        return atof(Scl_LibertyReadString(p, pItem->Head));
    return 0;
}
static inline int Scl_LibertyHasPin( char * pPinList, const char * pNameIn )
{
    char * pTok, * pSave = NULL;
    for ( ; (pTok = Abc_UtilStrtok(pPinList, " \t\n\r", &pSave)); pPinList = NULL )
        if ( !strcmp(pTok, pNameIn) )
            return 1;
    return 0;
}
Scl_Item_t * Scl_LibertyReadPinTiming( Scl_Tree_t * p, Scl_Item_t * pPinOut, char * pNameIn )
{
    Scl_Item_t * pTiming, * pPinIn;
    Scl_ItemForEachChildName( p, pPinOut, pTiming, "timing" )
        Scl_ItemForEachChildName( p, pTiming, pPinIn, "related_pin" )
            if ( Scl_LibertyHasPin(Scl_LibertyReadString(p, pPinIn->Head), pNameIn) )
                return pTiming;
    return NULL;
}
Vec_Ptr_t * Scl_LibertyReadPinTimingAll( Scl_Tree_t * p, Scl_Item_t * pPinOut, char * pNameIn )
{
    Vec_Ptr_t * vTimings;
    Scl_Item_t * pTiming, * pPinIn;
    vTimings = Vec_PtrAlloc( 16 );
    Scl_ItemForEachChildName( p, pPinOut, pTiming, "timing" )
        Scl_ItemForEachChildName( p, pTiming, pPinIn, "related_pin" )
            if ( Scl_LibertyHasPin(Scl_LibertyReadString(p, pPinIn->Head), pNameIn) )
                Vec_PtrPush( vTimings, pTiming );
    return vTimings;
}
int Scl_LibertyReadTimingSense( Scl_Tree_t * p, Scl_Item_t * pPin )
{
    Scl_Item_t * pItem;
    Scl_ItemForEachChildName( p, pPin, pItem, "timing_sense" )
    {
        char * pToken = Scl_LibertyReadString(p, pItem->Head);
        if ( !strcmp(pToken, "positive_unate") )
            return sc_ts_Pos;
        if ( !strcmp(pToken, "negative_unate") )
            return sc_ts_Neg;
        if ( !strcmp(pToken, "non_unate") )
            return sc_ts_Non;
        break;
    }
    return sc_ts_Non;
}
Vec_Flt_t * Scl_LibertyReadFloatVec( char * pName )
{
    char * pToken, * pSave = NULL;
    Vec_Flt_t * vValues = Vec_FltAlloc( 100 );
    int fDot = strtod("0.5", NULL) == 0.5;
    for ( pToken = Abc_UtilStrtok(pName, " \t\n\r\\\",", &pSave); pToken; pToken = Abc_UtilStrtok(NULL, " \t\n\r\\\",", &pSave) )
        Vec_FltPush( vValues, Abc_DecRead(pToken, NULL, fDot) );
    return vValues;
}

void Scl_LibertyDumpTables( Vec_Str_t * vOut, Vec_Flt_t * vInd1, Vec_Flt_t * vInd2, Vec_Flt_t * vValues )
{
    int i; float Entry;
    // write entries
    Vec_StrPutI_( vOut, Vec_FltSize(vInd1) );
    Vec_FltForEachEntry( vInd1, Entry, i )
        Vec_StrPutF_( vOut, Entry );
    Vec_StrPut_( vOut );
    // write entries
    Vec_StrPutI_( vOut, Vec_FltSize(vInd2) );
    Vec_FltForEachEntry( vInd2, Entry, i )
        Vec_StrPutF_( vOut, Entry );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
    // write entries
    assert( Vec_FltSize(vInd1) * Vec_FltSize(vInd2) == Vec_FltSize(vValues) );
    Vec_FltForEachEntry( vValues, Entry, i )
    {
        Vec_StrPutF_( vOut, Entry );
        if ( i % Vec_FltSize(vInd2) == Vec_FltSize(vInd2)-1 )
            Vec_StrPut_( vOut );
    }
    // dump approximations
    Vec_StrPut_( vOut );
    for ( i = 0; i < 3; i++ )
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 4; i++ )
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 6; i++ )
        Vec_StrPutF_( vOut, 0 );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
}
void Scl_LibertyDumpEmptyTable( Vec_Str_t * vOut )
{
    int i;
    Vec_StrPutI_( vOut, 0 );
    Vec_StrPut_( vOut );
    Vec_StrPutI_( vOut, 0 );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
    for ( i = 0; i < 3; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 4; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 6; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
}
int Scl_LibertyScanTable( Scl_Tree_t * p, Vec_Ptr_t * vOut, Scl_Item_t * pTiming, char * pName, Vec_Ptr_t * vTemples )
{
    Vec_Flt_t * vIndex1 = NULL;
    Vec_Flt_t * vIndex2 = NULL;
    Vec_Flt_t * vValues = NULL;
    Vec_Flt_t * vInd1, * vInd2;
    Scl_Item_t * pItem, * pTable = NULL;
    char * pThis, * pTempl = NULL;
    int iPlace, i;
    float Entry;
    // find the table
    Scl_ItemForEachChildName( p, pTiming, pTable, pName )
        break;
    if ( pTable == NULL )
        return 0;
    // find the template
    pTempl = Scl_LibertyReadString(p, pTable->Head);
    if ( pTempl == NULL || pTempl[0] == 0 )
    {
        // read the numbers
        Scl_ItemForEachChild( p, pTable, pItem )
        {
            if ( !Scl_LibertyCompare(p, pItem->Key, "index_1") )
                assert(vIndex1 == NULL), vIndex1 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "index_2") )
                assert(vIndex2 == NULL), vIndex2 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "values") )
                assert(vValues == NULL), vValues = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
        }
        if ( vIndex1 == NULL || vIndex2 == NULL || vValues == NULL )
            { printf( "Incomplete table specification\n" ); return 0; }
        // dump the table
        vInd1 = vIndex1;
        vInd2 = vIndex2;
        // write entries
        Vec_PtrPush( vOut, vInd1 );
        Vec_PtrPush( vOut, vInd2 );
        Vec_PtrPush( vOut, vValues );
    }
    else if ( !strcmp(pTempl, "scalar") )
    {
        Scl_ItemForEachChild( p, pTable, pItem )
            if ( !Scl_LibertyCompare(p, pItem->Key, "values") )
            {
                assert(vValues == NULL);
                vValues = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
                assert( Vec_FltSize(vValues) == 1 );
                // write entries
                Vec_PtrPush( vOut, Vec_IntStart(1) );
                Vec_PtrPush( vOut, Vec_IntStart(1) );
                Vec_PtrPush( vOut, vValues );
                break;
            }
            else
            { printf( "Cannot read \"scalar\" template\n" ); return 0; }
    }
    else
    {
        // fetch the template
        iPlace = -1;
        Vec_PtrForEachEntry( char *, vTemples, pThis, i )
            if ( i % 4 == 0 && !strcmp(pTempl, pThis) )
            {  
                iPlace = i;
                break;
            }
        if ( iPlace == -1 )
            { printf( "Template cannot be found in the template library\n" ); return 0; }
        // read the numbers
        Scl_ItemForEachChild( p, pTable, pItem )
        {
            if ( !Scl_LibertyCompare(p, pItem->Key, "index_1") )
                assert(vIndex1 == NULL), vIndex1 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "index_2") )
                assert(vIndex2 == NULL), vIndex2 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "values") )
                assert(vValues == NULL), vValues = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
        }
        // check the template style
        vInd1 = (Vec_Flt_t *)Vec_PtrEntry( vTemples, iPlace + 2 ); // slew
        vInd2 = (Vec_Flt_t *)Vec_PtrEntry( vTemples, iPlace + 3 ); // load
        if ( vInd2 == NULL )
        {
            assert( !vIndex1 || Vec_FltSize(vIndex1) == Vec_FltSize(vInd1) );
            vInd1 = vIndex1 ? vIndex1 : vInd1;
            vInd2 = Vec_FltAlloc( 1 );
            Vec_FltPush( vInd2, 0 );
            assert( Vec_FltSize(vInd1) == Vec_FltSize(vValues) );
            // write entries
            Vec_PtrPush( vOut, Vec_FltDup(vInd1) );
            Vec_PtrPush( vOut, vInd2 );
            Vec_PtrPush( vOut, Vec_FltDup(vValues) );
        }
        else
        if ( Vec_PtrEntry(vTemples, iPlace + 1) == NULL ) // normal order (vIndex1 is slew; vIndex2 is load)
        {
            assert( !vIndex1 || Vec_FltSize(vIndex1) == Vec_FltSize(vInd1) );
            assert( !vIndex2 || Vec_FltSize(vIndex2) == Vec_FltSize(vInd2) );
            vInd1 = vIndex1 ? vIndex1 : vInd1;
            vInd2 = vIndex2 ? vIndex2 : vInd2;
            // write entries
            Vec_PtrPush( vOut, Vec_FltDup(vInd1) );
            Vec_PtrPush( vOut, Vec_FltDup(vInd2) );
            Vec_PtrPush( vOut, Vec_FltDup(vValues) );
        }
        else  // reverse order (vIndex2 is slew; vIndex1 is load)
        {
            Vec_Flt_t * vValues2 = Vec_FltAlloc( Vec_FltSize(vValues) );
            assert( !vIndex2 || Vec_FltSize(vIndex2) == Vec_FltSize(vInd1) );
            assert( !vIndex1 || Vec_FltSize(vIndex1) == Vec_FltSize(vInd2) );
            vInd1 = vIndex2 ? vIndex2 : vInd1;
            vInd2 = vIndex1 ? vIndex1 : vInd2;
            // write entries -- transpose
            assert( Vec_FltSize(vInd1) * Vec_FltSize(vInd2) == Vec_FltSize(vValues) );
            Vec_FltForEachEntry( vValues, Entry, i )
            {
                int x = i % Vec_FltSize(vInd2);
                int y = i / Vec_FltSize(vInd2);
                Entry = Vec_FltEntry( vValues, x * Vec_FltSize(vInd1) + y );
                Vec_FltPush( vValues2, Entry );
            }
            assert( Vec_FltSize(vValues) == Vec_FltSize(vValues2) );
            // write entries
            Vec_PtrPush( vOut, Vec_FltDup(vInd1) );
            Vec_PtrPush( vOut, Vec_FltDup(vInd2) );
            Vec_PtrPush( vOut, vValues2 );
        }
        Vec_FltFreeP( &vIndex1 );
        Vec_FltFreeP( &vIndex2 );
        Vec_FltFreeP( &vValues );
    }
    return 1;
}
int Scl_LibertyComputeWorstCase( Vec_Ptr_t * vTables, Vec_Flt_t ** pvInd0, Vec_Flt_t ** pvInd1, Vec_Flt_t ** pvValues )
{
    Vec_Flt_t * vInd0, * vInd1, * vValues;
    Vec_Flt_t * vind0, * vind1, * vvalues;
    int i, k, nTriples = Vec_PtrSize(vTables) / 3;
    float Entry;
    assert( Vec_PtrSize(vTables) > 0 && Vec_PtrSize(vTables) % 3 == 0 );
    if ( nTriples == 1 )
    {
        *pvInd0   = (Vec_Flt_t *)Vec_PtrEntry(vTables, 0);
        *pvInd1   = (Vec_Flt_t *)Vec_PtrEntry(vTables, 1);
        *pvValues = (Vec_Flt_t *)Vec_PtrEntry(vTables, 2);
        Vec_PtrShrink( vTables, 0 );
        return 1;
    }
    vInd0   = Vec_FltDup( (Vec_Flt_t *)Vec_PtrEntry(vTables, 0) );
    vInd1   = Vec_FltDup( (Vec_Flt_t *)Vec_PtrEntry(vTables, 1) );
    vValues = Vec_FltDup( (Vec_Flt_t *)Vec_PtrEntry(vTables, 2) );
    for ( i = 1; i < nTriples; i++ )
    {
        vind0   = (Vec_Flt_t *)Vec_PtrEntry(vTables, i*3+0);
        vind1   = (Vec_Flt_t *)Vec_PtrEntry(vTables, i*3+1);
        vvalues = (Vec_Flt_t *)Vec_PtrEntry(vTables, i*3+2);
        // check equality of indexes
        if ( !Vec_FltEqual(vind0, vInd0) )
            continue;//return 0;
        if ( !Vec_FltEqual(vind1, vInd1) )
            continue;//return 0;
//        Vec_FltForEachEntry( vvalues, Entry, k )
//            Vec_FltAddToEntry( vValues, k, Entry );
        Vec_FltForEachEntry( vvalues, Entry, k )
            if ( Vec_FltEntry(vValues, k) < Entry )
                Vec_FltWriteEntry( vValues, k, Entry );
    }
//    Vec_FltForEachEntry( vValues, Entry, k )
//        Vec_FltWriteEntry( vValues, k, Entry/nTriples );
    // return the result
    *pvInd0 = vInd0;
    *pvInd1 = vInd1;
    *pvValues = vValues;
    return 1;
}
Vec_Ptr_t * Scl_LibertyReadPinPowerAll( Scl_Tree_t * p, Scl_Item_t * pPinOut, char * pNameIn )
{
    Vec_Ptr_t * vPowers = Vec_PtrAlloc( 4 );
    Scl_Item_t * pPower, * pPinIn;
    Scl_ItemForEachChildName( p, pPinOut, pPower, "internal_power" )
    Scl_ItemForEachChildName( p, pPower, pPinIn, "related_pin" )
        if ( Scl_LibertyHasPin(Scl_LibertyReadString(p, pPinIn->Head), pNameIn) )
            Vec_PtrPush( vPowers, pPower );
    return vPowers;
}
void Scl_LibertyWritePowerTable( Scl_Tree_t * p, Vec_Str_t * vOut, Vec_Ptr_t * vPowers, char * pName1, char * pName2, Vec_Ptr_t * vTemples )
{
    Scl_Item_t * pPower;
    Vec_Ptr_t * vTables = Vec_PtrAlloc( 16 );
    Vec_Flt_t * vInd0, * vInd1, * vValues;
    int i;
    Vec_PtrForEachEntry( Scl_Item_t *, vPowers, pPower, i )
        if ( !Scl_LibertyScanTable( p, vTables, pPower, pName1, vTemples ) && pName2 )
            Scl_LibertyScanTable( p, vTables, pPower, pName2, vTemples );
    if ( Vec_PtrSize(vTables) == 0 )
    {
        Vec_PtrFree( vTables );
        Scl_LibertyDumpEmptyTable( vOut );
        return;
    }
    if ( !Scl_LibertyComputeWorstCase( vTables, &vInd0, &vInd1, &vValues ) )
    {
        Vec_VecFree( (Vec_Vec_t *)vTables );
        Scl_LibertyDumpEmptyTable( vOut );
        return;
    }
    Vec_VecFree( (Vec_Vec_t *)vTables );
    Scl_LibertyDumpTables( vOut, vInd0, vInd1, vValues );
    Vec_FltFree( vInd0 );
    Vec_FltFree( vInd1 );
    Vec_FltFree( vValues );
}

int Scl_LibertyReadTable( Scl_Tree_t * p, Vec_Str_t * vOut, Scl_Item_t * pTiming, char * pName, Vec_Ptr_t * vTemples )
{
    Vec_Flt_t * vIndex1 = NULL;
    Vec_Flt_t * vIndex2 = NULL;
    Vec_Flt_t * vValues = NULL;
    Vec_Flt_t * vInd1, * vInd2;
    Scl_Item_t * pItem, * pTable = NULL;
    char * pThis, * pTempl = NULL;
    int iPlace, i;
    float Entry;
    // find the table
    Scl_ItemForEachChildName( p, pTiming, pTable, pName )
        break;
    if ( pTable == NULL )
        return 0;
    // find the template
    pTempl = Scl_LibertyReadString(p, pTable->Head);
    if ( pTempl == NULL || pTempl[0] == 0 )
    {
        // read the numbers
        Scl_ItemForEachChild( p, pTable, pItem )
        {
            if ( !Scl_LibertyCompare(p, pItem->Key, "index_1") )
                assert(vIndex1 == NULL), vIndex1 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "index_2") )
                assert(vIndex2 == NULL), vIndex2 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "values") )
                assert(vValues == NULL), vValues = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
        }
        if ( vIndex1 == NULL || vIndex2 == NULL || vValues == NULL )
            { printf( "Incomplete table specification\n" ); return 0; }
        // dump the table
        vInd1 = vIndex1;
        vInd2 = vIndex2;
        // write entries
        Vec_StrPutI_( vOut, Vec_FltSize(vInd1) );
        Vec_FltForEachEntry( vInd1, Entry, i )
            Vec_StrPutF_( vOut, Entry );
        Vec_StrPut_( vOut );
        // write entries
        Vec_StrPutI_( vOut, Vec_FltSize(vInd2) );
        Vec_FltForEachEntry( vInd2, Entry, i )
            Vec_StrPutF_( vOut, Entry );
        Vec_StrPut_( vOut );
        Vec_StrPut_( vOut );
        // write entries
        assert( Vec_FltSize(vInd1) * Vec_FltSize(vInd2) == Vec_FltSize(vValues) );
        Vec_FltForEachEntry( vValues, Entry, i )
        {
            Vec_StrPutF_( vOut, Entry );
            if ( i % Vec_FltSize(vInd2) == Vec_FltSize(vInd2)-1 )
                Vec_StrPut_( vOut );
        }
    }
    else
    {
        // fetch the template
        iPlace = -1;
        Vec_PtrForEachEntry( char *, vTemples, pThis, i )
            if ( i % 4 == 0 && !strcmp(pTempl, pThis) )
            {  
                iPlace = i;
                break;
            }
        if ( iPlace == -1 )
            { printf( "Template cannot be found in the template library\n" ); return 0; }
        // read the numbers
        Scl_ItemForEachChild( p, pTable, pItem )
        {
            if ( !Scl_LibertyCompare(p, pItem->Key, "index_1") )
                assert(vIndex1 == NULL), vIndex1 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "index_2") )
                assert(vIndex2 == NULL), vIndex2 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "values") )
                assert(vValues == NULL), vValues = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
        }
        // check the template style
        vInd1 = (Vec_Flt_t *)Vec_PtrEntry( vTemples, iPlace + 2 ); // slew
        vInd2 = (Vec_Flt_t *)Vec_PtrEntry( vTemples, iPlace + 3 ); // load
        if ( Vec_PtrEntry(vTemples, iPlace + 1) == NULL ) // normal order (vIndex1 is slew; vIndex2 is load)
        {
            assert( !vIndex1 || Vec_FltSize(vIndex1) == Vec_FltSize(vInd1) );
            assert( !vIndex2 || Vec_FltSize(vIndex2) == Vec_FltSize(vInd2) );
            vInd1 = vIndex1 ? vIndex1 : vInd1;
            vInd2 = vIndex2 ? vIndex2 : vInd2;
            // write entries
            Vec_StrPutI_( vOut, Vec_FltSize(vInd1) );
            Vec_FltForEachEntry( vInd1, Entry, i )
                Vec_StrPutF_( vOut, Entry );
            Vec_StrPut_( vOut );
            // write entries
            Vec_StrPutI_( vOut, Vec_FltSize(vInd2) );
            Vec_FltForEachEntry( vInd2, Entry, i )
                Vec_StrPutF_( vOut, Entry );
            Vec_StrPut_( vOut );
            Vec_StrPut_( vOut );
            // write entries
            assert( Vec_FltSize(vInd1) * Vec_FltSize(vInd2) == Vec_FltSize(vValues) );
            Vec_FltForEachEntry( vValues, Entry, i )
            {
                Vec_StrPutF_( vOut, Entry );
                if ( i % Vec_FltSize(vInd2) == Vec_FltSize(vInd2)-1 )
                    Vec_StrPut_( vOut );
            }
        }
        else  // reverse order (vIndex2 is slew; vIndex1 is load)
        {
            assert( !vIndex2 || Vec_FltSize(vIndex2) == Vec_FltSize(vInd1) );
            assert( !vIndex1 || Vec_FltSize(vIndex1) == Vec_FltSize(vInd2) );
            vInd1 = vIndex2 ? vIndex2 : vInd1;
            vInd2 = vIndex1 ? vIndex1 : vInd2;
            // write entries
            Vec_StrPutI_( vOut, Vec_FltSize(vInd1) );
            Vec_FltForEachEntry( vInd1, Entry, i )
                Vec_StrPutF_( vOut, Entry );
            Vec_StrPut_( vOut );
            // write entries
            Vec_StrPutI_( vOut, Vec_FltSize(vInd2) );
            Vec_FltForEachEntry( vInd2, Entry, i )
                Vec_StrPutF_( vOut, Entry );
            Vec_StrPut_( vOut );
            Vec_StrPut_( vOut );
            // write entries -- transpose
            assert( Vec_FltSize(vInd1) * Vec_FltSize(vInd2) == Vec_FltSize(vValues) );
            Vec_FltForEachEntry( vValues, Entry, i )
            {
                int x = i % Vec_FltSize(vInd2);
                int y = i / Vec_FltSize(vInd2);
                Entry = Vec_FltEntry( vValues, x * Vec_FltSize(vInd1) + y );
                Vec_StrPutF_( vOut, Entry );
                if ( i % Vec_FltSize(vInd2) == Vec_FltSize(vInd2)-1 )
                    Vec_StrPut_( vOut );
            }
        }
    }
    Vec_StrPut_( vOut );
    for ( i = 0; i < 3; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 4; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    for ( i = 0; i < 6; i++ ) 
        Vec_StrPutF_( vOut, 0 );
    Vec_FltFreeP( &vIndex1 );
    Vec_FltFreeP( &vIndex2 );
    Vec_FltFreeP( &vValues );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
    return 1;
}
void Scl_LibertyPrintTemplates( Vec_Ptr_t * vRes )
{
    Vec_Flt_t * vArray; int i;
    assert( Vec_PtrSize(vRes) % 4 == 0 );
    printf( "There are %d slew/load templates\n", Vec_PtrSize(vRes) % 4 );
    Vec_PtrForEachEntry( Vec_Flt_t *, vRes, vArray, i )
    {
        if ( i % 4 == 0 )
            printf( "%s\n", (char *)vArray );
        else if ( i % 4 == 1 )
            printf( "%d\n", (int)(vArray != NULL) );
        else if ( i % 4 == 2 || i % 4 == 3 )
            Vec_FltPrint( vArray );
        if ( i % 4 == 3 )
            printf( "\n" );
    }
}
Vec_Ptr_t * Scl_LibertyReadTemplates( Scl_Tree_t * p )
{
    Vec_Ptr_t * vRes = NULL;
    Vec_Flt_t * vIndex1, * vIndex2;
    Scl_Item_t * pTempl, * pItem;
    char * pVar1, * pVar2;
    int fFlag0, fFlag1, fVar1Slew, fVar2Slew;
    vRes = Vec_PtrAlloc( 100 );
    Scl_ItemForEachChild( p, Scl_LibertyRoot(p), pTempl )
    {
        if ( Scl_LibertyCompare(p, pTempl->Key, "lu_table_template") && Scl_LibertyCompare(p, pTempl->Key, "power_lut_template") )
            continue;
        pVar1 = pVar2 = NULL;
        vIndex1 = vIndex2 = NULL;
        Scl_ItemForEachChild( p, pTempl, pItem )
        {
            if ( !Scl_LibertyCompare(p, pItem->Key, "index_1") )
                assert(vIndex1 == NULL), vIndex1 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "index_2") )
                assert(vIndex2 == NULL), vIndex2 = Scl_LibertyReadFloatVec( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "variable_1") )
                assert(pVar1 == NULL), pVar1 = Abc_UtilStrsav( Scl_LibertyReadString(p, pItem->Head) );
            else if ( !Scl_LibertyCompare(p, pItem->Key, "variable_2") )
                assert(pVar2 == NULL), pVar2 = Abc_UtilStrsav( Scl_LibertyReadString(p, pItem->Head) );
        }
        if ( pVar1 == NULL )
        {
            ABC_FREE( pVar1 );  
            ABC_FREE( pVar2 );
            Vec_FltFreeP( &vIndex1 );
            Vec_FltFreeP( &vIndex2 );
            continue;
        }
        assert( pVar1 != NULL );
        fVar1Slew = !strcmp(pVar1, "input_net_transition") || !strcmp(pVar1, "input_transition_time") || !strcmp(pVar1, "related_pin_transition");
        fVar2Slew = pVar2 && (!strcmp(pVar2, "input_net_transition") || !strcmp(pVar2, "input_transition_time") || !strcmp(pVar2, "related_pin_transition"));
        fFlag0 = fVar1Slew && (pVar2 == NULL || !strcmp(pVar2, "total_output_net_capacitance"));
        fFlag1 = fVar2Slew && !strcmp(pVar1, "total_output_net_capacitance");
        ABC_FREE( pVar1 );  
        ABC_FREE( pVar2 );
        if ( !fFlag0 && !fFlag1 )
        {
            Vec_FltFreeP( &vIndex1 );
            Vec_FltFreeP( &vIndex2 );
            continue;
        }
        Vec_PtrPush( vRes, Abc_UtilStrsav( Scl_LibertyReadString(p, pTempl->Head) ) );
        Vec_PtrPush( vRes, fFlag0 ? NULL : (void *)(ABC_PTRINT_T)1 );
        Vec_PtrPush( vRes, fFlag0 ? vIndex1 : vIndex2 );
        Vec_PtrPush( vRes, fFlag0 ? vIndex2 : vIndex1 );
    }
    if ( Vec_PtrSize(vRes) == 0 )
        Abc_Print( 0, "Templates are not defined.\n" );
    // print templates
//    printf( "Found %d templates\n", Vec_PtrSize(vRes)/4 );
//    Scl_LibertyPrintTemplates( vRes );
    return vRes;
}
Vec_Str_t * Scl_LibertyReadSclStr( Scl_Tree_t * p, int fVerbose, int fVeryVerbose, SC_DontUse dont_use, int fSkipMultiOuts )
{
    int fUseFirstTable = 0;
    Vec_Str_t * vOut;
    Vec_Ptr_t * vNameIns, * vTemples = NULL;
    Scl_Item_t * pCell, * pPin, * pTiming;
    Vec_Wrd_t * vTruth;
    char * pFormula, * pName;
    int i, k, Counter, nOutputs, nCells;
    int nSkipped[6] = {0};

    // read delay-table templates
    vTemples = Scl_LibertyReadTemplates( p );

    // start the library
    vOut = Vec_StrAlloc( 10000 );
    Vec_StrPutI_( vOut, ABC_SCL_CUR_VERSION );

    // top level information
    Vec_StrPut_( vOut );
    Vec_StrPutS_( vOut, Scl_LibertyReadString(p, Scl_LibertyRoot(p)->Head) );
    Vec_StrPutS_( vOut, Scl_LibertyReadDefaultWireLoad(p) );
    Vec_StrPutS_( vOut, Scl_LibertyReadDefaultWireLoadSel(p) );
    Vec_StrPutF_( vOut, Scl_LibertyReadDefaultMaxTrans(p) );
    Vec_StrPutI_( vOut, Scl_LibertyReadTimeUnit(p) );
    Scl_LibertyReadLoadUnit( p, vOut );
    Vec_StrPutF_( vOut, Scl_LibertyReadNomVoltage(p) );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );

    // read wire loads
    Scl_LibertyReadWireLoad( p, vOut );
    Scl_LibertyReadWireLoadSelect( p, vOut );

    // count cells
    nCells = 0;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pCell, "cell" )
    {
        if ( Scl_LibertyReadCellIsFlop(p, pCell) )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped sequential cell \"%s\".\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[0]++;
            continue;
        }
        if ( Scl_LibertyReadCellIsDontUse(p, pCell, dont_use) )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" due to dont_use attribute.\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[3]++;
            continue;
        }
        if ( Scl_LibertyReadCellIsThreeState(p, pCell) )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped three-state cell \"%s\".\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[1]++;
            continue;
        }
        if ( (Counter = Scl_LibertyReadCellOutputNum(p, pCell)) == 0 )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" without logic function.\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[2]++;
            continue;
        }
        if ( Counter > 2 )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" with more than two outputs.\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[4]++;
            continue;
        }
        if ( fSkipMultiOuts && Counter > 1 )
        {
            if ( fVeryVerbose )  printf( "Scl_LibertyReadGenlib() skipped cell \"%s\" with two outputs.\n", Scl_LibertyReadString(p, pCell->Head) );
            nSkipped[5]++;
            continue;
        }
        nCells++;
    }
    // read cells
    Vec_StrPutI_( vOut, nCells );
    Vec_StrPut_( vOut );
    Vec_StrPut_( vOut );
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pCell, "cell" )
    {
        if ( Scl_LibertyReadCellIsFlop(p, pCell) )
            continue;
        if ( Scl_LibertyReadCellIsDontUse(p, pCell, dont_use) )
            continue;
        if ( Scl_LibertyReadCellIsThreeState(p, pCell) )
            continue;
        if ( (Counter = Scl_LibertyReadCellOutputNum(p, pCell)) == 0 )
            continue;
        if ( Counter > 2 )
            continue;
        if ( fSkipMultiOuts && Counter > 1 )
            continue;
        // top level information
        Vec_StrPutS_( vOut, Scl_LibertyReadString(p, pCell->Head) );
        pName = Scl_LibertyReadCellArea(p, pCell);
        Vec_StrPutF_( vOut, pName ? atof(pName) : 1 );
        pName = Scl_LibertyReadCellLeakage(p, pCell);
        Vec_StrPutF_( vOut, pName ? atof(pName) : 0 );
        Vec_StrPutI_( vOut, Scl_LibertyReadDeriveStrength(p, pCell) );
        // pin count
        nOutputs = Scl_LibertyReadCellOutputNum( p, pCell );
        Vec_StrPutI_( vOut, Scl_LibertyItemNum(p, pCell, "pin") - nOutputs );
        Vec_StrPutI_( vOut, nOutputs );
        Vec_StrPut_( vOut );
        Vec_StrPut_( vOut );

        // input pins
        vNameIns = Vec_PtrAlloc( 16 );
        Scl_ItemForEachChildName( p, pCell, pPin, "pin" )
        {
            float CapOne, CapRise, CapFall;
            if ( Scl_LibertyReadPinFormula(p, pPin) != NULL ) // skip output pin
                continue;
            assert( Scl_LibertyReadPinDirection(p, pPin) == 0 || Scl_LibertyReadPinDirection(p, pPin) == 2);
            pName = Scl_LibertyReadString(p, pPin->Head);
            Vec_PtrPush( vNameIns, Abc_UtilStrsav(pName) );
            Vec_StrPutS_( vOut, pName );
            CapOne  = Scl_LibertyReadPinCap( p, pPin, "capacitance" );
            CapRise = Scl_LibertyReadPinCap( p, pPin, "rise_capacitance" );
            CapFall = Scl_LibertyReadPinCap( p, pPin, "fall_capacitance" );
            if ( CapRise == 0 )
                CapRise = CapOne;
            if ( CapFall == 0 )
                CapFall = CapOne;
            Vec_StrPutF_( vOut, CapRise );
            Vec_StrPutF_( vOut, CapFall );
            Vec_StrPut_( vOut );
        }
        Vec_StrPut_( vOut );
        // output pins
        Scl_ItemForEachChildName( p, pCell, pPin, "pin" )
        {
            if ( !Scl_LibertyReadPinFormula(p, pPin) ) // skip input pin
                continue;
            if (Scl_LibertyReadPinDirection(p, pPin) == 2) // skip internal pin
                continue;
            assert( Scl_LibertyReadPinDirection(p, pPin) == 1 );
            pName = Scl_LibertyReadString(p, pPin->Head);
            Vec_StrPutS_( vOut, pName );
            Vec_StrPutF_( vOut, Scl_LibertyReadPinCap( p, pPin, "max_capacitance" ) );
            Vec_StrPutF_( vOut, Scl_LibertyReadPinCap( p, pPin, "max_transition" ) );
            Vec_StrPutI_( vOut, Vec_PtrSize(vNameIns) );
            pFormula = Scl_LibertyReadPinFormula(p, pPin);
            Vec_StrPutS_( vOut, pFormula );
            // write truth table
            vTruth = Mio_ParseFormulaTruth( pFormula, (char **)Vec_PtrArray(vNameIns), Vec_PtrSize(vNameIns) );
            if ( vTruth == NULL )
                return NULL;
            for ( i = 0; i < Abc_Truth6WordNum(Vec_PtrSize(vNameIns)); i++ )
                Vec_StrPutW_( vOut, Vec_WrdEntry(vTruth, i) );
            Vec_WrdFree( vTruth );
            Vec_StrPut_( vOut );
            Vec_StrPut_( vOut );

            // write the delay tables
            if ( fUseFirstTable )
            {
                Vec_PtrForEachEntry( char *, vNameIns, pName, i )
                {
                    Vec_Ptr_t * vPowers;
                    pTiming = Scl_LibertyReadPinTiming( p, pPin, pName );
                    Vec_StrPutS_( vOut, pName );
                    Vec_StrPutI_( vOut, (int)(pTiming != NULL) );
                    if ( pTiming == NULL ) // output does not depend on input
                        continue;
                    Vec_StrPutI_( vOut, Scl_LibertyReadTimingSense(p, pTiming) );
                    Vec_StrPut_( vOut );
                    Vec_StrPut_( vOut );
                    // some cells only have 'rise' or 'fall' but not both - here we work around this
                    if ( !Scl_LibertyReadTable( p, vOut, pTiming, "cell_rise",           vTemples ) )
                        if ( !Scl_LibertyReadTable( p, vOut, pTiming, "cell_fall",       vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyReadTable( p, vOut, pTiming, "cell_fall",           vTemples ) )
                        if ( !Scl_LibertyReadTable( p, vOut, pTiming, "cell_rise",       vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyReadTable( p, vOut, pTiming, "rise_transition",     vTemples ) )
                        if ( !Scl_LibertyReadTable( p, vOut, pTiming, "fall_transition", vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyReadTable( p, vOut, pTiming, "fall_transition",     vTemples ) )
                        if ( !Scl_LibertyReadTable( p, vOut, pTiming, "rise_transition", vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }  
                    vPowers = Scl_LibertyReadPinPowerAll( p, pPin, pName );
                    Scl_LibertyWritePowerTable( p, vOut, vPowers, "rise_power", "power", vTemples );
                    Scl_LibertyWritePowerTable( p, vOut, vPowers, "fall_power", "power", vTemples );
                    Vec_PtrFree( vPowers );
                }
                continue;
            }

            // write the timing tables
            Vec_PtrForEachEntry( char *, vNameIns, pName, i )
            {
                Vec_Ptr_t * vTables[4];
                Vec_Ptr_t * vTimings, * vPowers;
                vTimings = Scl_LibertyReadPinTimingAll( p, pPin, pName );
                Vec_StrPutS_( vOut, pName );
                Vec_StrPutI_( vOut, (int)(Vec_PtrSize(vTimings) != 0) );
                if ( Vec_PtrSize(vTimings) == 0 ) // output does not depend on input
                {
                    Vec_PtrFree( vTimings );
                    continue;
                }
                Vec_StrPutI_( vOut, Scl_LibertyReadTimingSense(p, (Scl_Item_t *)Vec_PtrEntry(vTimings, 0)) );
                Vec_StrPut_( vOut );
                Vec_StrPut_( vOut );
                // collect the timing tables
                for ( k = 0; k < 4; k++ )
                    vTables[k] = Vec_PtrAlloc( 16 );
                Vec_PtrForEachEntry( Scl_Item_t *, vTimings, pTiming, k )
                {
                    // some cells only have 'rise' or 'fall' but not both - here we work around this
                    if ( !Scl_LibertyScanTable( p, vTables[0], pTiming, "cell_rise",           vTemples ) )
                        if ( !Scl_LibertyScanTable( p, vTables[0], pTiming, "cell_fall",       vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyScanTable( p, vTables[1], pTiming, "cell_fall",           vTemples ) )
                        if ( !Scl_LibertyScanTable( p, vTables[1], pTiming, "cell_rise",       vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyScanTable( p, vTables[2], pTiming, "rise_transition",     vTemples ) )
                        if ( !Scl_LibertyScanTable( p, vTables[2], pTiming, "fall_transition", vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }                              
                    if ( !Scl_LibertyScanTable( p, vTables[3], pTiming, "fall_transition",     vTemples ) )
                        if ( !Scl_LibertyScanTable( p, vTables[3], pTiming, "rise_transition", vTemples ) )
                                { printf( "Table cannot be found\n" ); return NULL; }  
                }
                Vec_PtrFree( vTimings );
                // compute worse case of the tables
                for ( k = 0; k < 4; k++ )
                {
                    Vec_Flt_t * vInd0, * vInd1, * vValues;
                    if ( !Scl_LibertyComputeWorstCase( vTables[k], &vInd0, &vInd1, &vValues ) )
                        { printf( "Table indexes have different values\n" ); return NULL; }  
                    Vec_VecFree( (Vec_Vec_t *)vTables[k] );
                    Scl_LibertyDumpTables( vOut, vInd0, vInd1, vValues );
                    Vec_FltFree( vInd0 );
                    Vec_FltFree( vInd1 );
                    Vec_FltFree( vValues );
                }
                vPowers = Scl_LibertyReadPinPowerAll( p, pPin, pName );
                Scl_LibertyWritePowerTable( p, vOut, vPowers, "rise_power", "power", vTemples );
                Scl_LibertyWritePowerTable( p, vOut, vPowers, "fall_power", "power", vTemples );
                Vec_PtrFree( vPowers );
            }
        }
        Vec_StrPut_( vOut );
        Vec_PtrFreeFree( vNameIns );
    }
    // free templates
    if ( vTemples )
    {
        Vec_Flt_t * vArray;
        assert( Vec_PtrSize(vTemples) % 4 == 0 );
        Vec_PtrForEachEntry( Vec_Flt_t *, vTemples, vArray, i )
        {
            if ( vArray == NULL )
                continue;
            if ( i % 4 == 0 )
                ABC_FREE( vArray );
            else if ( i % 4 == 2 || i % 4 == 3 )
                Vec_FltFree( vArray );
        }
        Vec_PtrFree( vTemples );
    }
    if ( fVerbose )
    {
        printf( "Library \"%s\" from \"%s\" has %d cells ", 
            Scl_LibertyReadString(p, Scl_LibertyRoot(p)->Head), p->pFileName, nCells );
        printf( "(%d skipped: %d seq; %d tri-state; %d no func; %d dont_use; %d with 2 outputs; %d with 3+ outputs).  ", 
            nSkipped[0]+nSkipped[1]+nSkipped[2]+nSkipped[3]+nSkipped[4]+nSkipped[5], 
            nSkipped[0],nSkipped[1],nSkipped[2],nSkipped[3],nSkipped[5],nSkipped[4] );
        Abc_PrintTime( 1, "Time", Abc_Clock() - p->clkStart );
    }
    return vOut;
}
SC_Lib * Abc_SclReadLiberty( char * pFileName, int fVerbose, int fVeryVerbose, SC_DontUse dont_use, int fSkipMultiOuts )
{
    SC_Lib * pLib;
    Scl_Tree_t * p;
    Vec_Str_t * vStr;
    Mio_SeqLib_t * pSeq = NULL;
    p = Scl_LibertyParse( pFileName, fVeryVerbose );
    if ( p == NULL )
        return NULL;
//    Scl_LibertyParseDump( p, "temp_.lib" );
    // collect relevant data
    vStr = Scl_LibertyReadSclStr( p, fVerbose, fVeryVerbose, dont_use, fSkipMultiOuts );
    if ( vStr != NULL )
        pSeq = Scl_LibertyReadSeq( p, dont_use );
    Scl_LibertyStop( p, fVeryVerbose );
    if ( vStr == NULL )
        return NULL;
    // construct SCL data-structure
    pLib = Abc_SclReadFromStr( vStr );
    if ( pLib == NULL )
    {
        Mio_SeqFree( pSeq );
        return NULL;
    }
    pLib->pSeq = pSeq;
    pLib->pFileName = Abc_UtilStrsav( pFileName );
    Abc_SclLibNormalize( pLib );
    Vec_StrFree( vStr );
//    printf( "Average slew = %.2f ps\n", Abc_SclComputeAverageSlew(pLib) );
    return pLib;
}

/**Function*************************************************************

  Synopsis    [Copies a Liberty string, removing one pair of enclosing quotes.]

  Description [Unlike Scl_LibertyReadString(), accepts an unbalanced quote
  and returns such a string unchanged, so malformed input cannot abort.]

  SideEffects [The result is allocated.]

  SeeAlso     []

***********************************************************************/
static char * Scl_LibertySeqCopy( Scl_Tree_t * p, Scl_Pair_t Pair )
{
    char * pBeg = p->pContents + Pair.Beg, * pRes;
    long nSize = Pair.End > Pair.Beg ? Pair.End - Pair.Beg : 0;
    if ( nSize >= 2 && pBeg[0] == '\"' && pBeg[nSize-1] == '\"' )
    {
        pBeg++;
        nSize -= 2;
    }
    pRes = ABC_ALLOC( char, nSize + 1 );
    memcpy( pRes, pBeg, (size_t)nSize );
    pRes[nSize] = 0;
    return pRes;
}

/**Function*************************************************************

  Synopsis    [Copies the value of the first attribute with the given key.]

  Description [Returns an empty string if there is no such attribute.]

  SideEffects [The result is allocated.]

  SeeAlso     []

***********************************************************************/
static char * Scl_LibertySeqAttr( Scl_Tree_t * p, Scl_Item_t * pGroup, char * pKey )
{
    Scl_Item_t * pAttr;
    Scl_ItemForEachChildName( p, pGroup, pAttr, pKey )
        return Scl_LibertySeqCopy( p, pAttr->Head );
    return Abc_UtilStrsav( (char *)"" );
}

/**Function*************************************************************

  Synopsis    [Splits a binary sum or product at the top level.]

  Description [Removes white space and parentheses enclosing the whole
  expression. For a sum, splits at the first top-level '+' or '|'. For a
  product, splits at the first top-level '*', '&' or white space between
  two operands (implicit AND). Returns 0 if there is no split point or the
  parentheses are unbalanced; the first term is set in any case.]

  SideEffects [Modifies the string in place.]

  SeeAlso     []

***********************************************************************/
static int Scl_LibertySeqSplit( char * pText, int fSum, char ** ppTerms )
{
    const char * pSpace = " \t\r\n";
    char * s, * t, * pEnd;
    int Depth;
    while ( 1 )
    {
        pText += strspn( pText, pSpace );
        pEnd = pText + strlen( pText );
        while ( pEnd > pText && strchr(pSpace, pEnd[-1]) )
            *--pEnd = 0;
        if ( *pText != '(' )
            break;
        Depth = 0;
        for ( s = pText; *s; s++ )
        {
            if ( *s == '(' )
                Depth++;
            else if ( *s == ')' && --Depth == 0 )
                break;
        }
        if ( *s == 0 || s[1] != 0 )
            break;
        *s = 0;
        pText++;
    }
    ppTerms[0] = pText;
    Depth = 0;
    for ( s = pText; *s; s++ )
    {
        if ( *s == '(' )
            Depth++;
        else if ( *s == ')' && --Depth < 0 )
            return 0;
        if ( Depth )
            continue;
        if ( !fSum && strchr(pSpace, *s) )
        {
            // white space is an AND only between two operands
            t = s + strspn( s, pSpace );
            if ( s == pText || s[-1] == '!' || *t == '*' || *t == '&' || *t == '\'' )
            {
                s = t - 1;
                continue;
            }
        }
        else if ( !strchr(fSum ? "+|" : "*&", *s) )
            continue;
        *s = 0;
        ppTerms[1] = s + 1;
        return 1;
    }
    return 0;
}

// scan signal types of input pins
enum { SCL_SEQ_NONE, SCL_SEQ_SCAN_IN, SCL_SEQ_SCAN_IN_INV, SCL_SEQ_SCAN_EN, SCL_SEQ_SCAN_EN_INV };

// Cells beyond these sizes are not described. The pins are compared with each other
// and the expressions are scanned repeatedly, which is quadratic in these numbers.
#define SCL_SEQ_PIN_MAX   256   // pins of a described cell
#define SCL_SEQ_EXPR_MAX 1024   // characters of a data or clock expression

/**Function*************************************************************

  Synopsis    [Finds the pin with the given name in the test_cell groups.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Scl_Item_t * Scl_LibertySeqTestPin( Scl_Tree_t * p, Scl_Item_t * pCell, char * pName )
{
    Scl_Item_t * pTest, * pPin;
    Scl_ItemForEachChildName( p, pCell, pTest, (char *)"test_cell" )
        Scl_ItemForEachChildName( p, pTest, pPin, (char *)"pin" )
        {
            char * pThis = Scl_LibertySeqCopy( p, pPin->Head );
            int fFound = !strcmp( pThis, pName );
            ABC_FREE( pThis );
            if ( fFound )
                return pPin;
        }
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Returns the scan signal type of an input pin.]

  Description [Uses the signal_type of the pin. If the pin has none, uses
  the signal_type of the pin with the same name in the test_cell group.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Scl_LibertySeqType( Scl_Tree_t * p, Scl_Item_t * pCell, Scl_Item_t * pPin, char * pName )
{
    char * pType;
    int Type = SCL_SEQ_NONE;
    if ( !Scl_LibertyItemNum(p, pPin, (char *)"signal_type") )
        pPin = Scl_LibertySeqTestPin( p, pCell, pName );
    if ( pPin == NULL )
        return SCL_SEQ_NONE;
    pType = Scl_LibertySeqAttr( p, pPin, (char *)"signal_type" );
    if ( !strcmp(pType, "test_scan_in") )
        Type = SCL_SEQ_SCAN_IN;
    else if ( !strcmp(pType, "test_scan_in_inverted") )
        Type = SCL_SEQ_SCAN_IN_INV;
    else if ( !strcmp(pType, "test_scan_enable") )
        Type = SCL_SEQ_SCAN_EN;
    else if ( !strcmp(pType, "test_scan_enable_inverted") )
        Type = SCL_SEQ_SCAN_EN_INV;
    ABC_FREE( pType );
    return Type;
}

/**Function*************************************************************

  Synopsis    [Assigns the roles of a multiplexer in front of the state.]

  Description [The next state is Sel ? One : Zero for three different
  input pins. The select becomes SE, one leg SI and the other leg D, so
  that the next state is (SE ^ fNegScan) ? SI : D. The cell is a scan cell
  (fScan) only if the library identifies scan: either by the signal types
  test_scan_enable(_inverted) of the select and test_scan_in of a leg, or,
  without any signal types and test_cell group, by the pin names SE, SI
  and D with SE = 1 selecting SI. Otherwise the leg selected by 1 is SI.
  Signal types that do not fit the multiplexer give an error.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static const char * Scl_LibertySeqMux( Mio_Seq_t * p, int Sel, int One, int Zero, Vec_Str_t * vTypes, int fTestCell )
{
    const char * pMismatch = "scan signal types do not match the next-state multiplexer";
    int i, ScanIn, TypeSel = Vec_StrEntry( vTypes, Sel ), nScanIn = 0, nScanEn = 0;
    char Type;
    Vec_StrForEachEntry( vTypes, Type, i )
    {
        nScanIn += Type == SCL_SEQ_SCAN_IN || Type == SCL_SEQ_SCAN_IN_INV;
        nScanEn += Type == SCL_SEQ_SCAN_EN || Type == SCL_SEQ_SCAN_EN_INV;
    }
    if ( nScanIn == 0 && nScanEn == 0 )
    {
        ScanIn = One;
        p->fScan = !fTestCell && !strcmp((char *)Vec_PtrEntry(&p->vPins, Sel), "SE") &&
            !strcmp((char *)Vec_PtrEntry(&p->vPins, One), "SI") && !strcmp((char *)Vec_PtrEntry(&p->vPins, Zero), "D");
    }
    else
    {
        if ( nScanIn != 1 || nScanEn != 1 || (TypeSel != SCL_SEQ_SCAN_EN && TypeSel != SCL_SEQ_SCAN_EN_INV) )
            return pMismatch;
        if ( Vec_StrEntry(vTypes, One) == SCL_SEQ_SCAN_IN || Vec_StrEntry(vTypes, One) == SCL_SEQ_SCAN_IN_INV )
            ScanIn = One;
        else if ( Vec_StrEntry(vTypes, Zero) == SCL_SEQ_SCAN_IN || Vec_StrEntry(vTypes, Zero) == SCL_SEQ_SCAN_IN_INV )
            ScanIn = Zero;
        else
            return pMismatch;
        if ( Vec_StrEntry(vTypes, ScanIn) == SCL_SEQ_SCAN_IN_INV )
            return "inverted scan input is not supported";
        if ( (ScanIn == Zero) != (TypeSel == SCL_SEQ_SCAN_EN_INV) )
            return "scan enable polarity contradicts the next-state multiplexer";
        p->fScan = 1;
    }
    p->fNegScan = (ScanIn == Zero);
    Vec_StrWriteEntry( &p->vRoles, Sel, MIO_SEQ_SE );
    Vec_StrWriteEntry( &p->vRoles, ScanIn, MIO_SEQ_SI );
    Vec_StrWriteEntry( &p->vRoles, ScanIn == One ? Zero : One, MIO_SEQ_D );
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Checks that a literal is the state.]

  Description [The state is the first state name or the complement of
  the second one.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Scl_LibertySeqIsQ( char * pLit, int fNeg, char * pQ, char * pQN )
{
    if ( fNeg )
        return pQN && !strcmp( pLit, pQN );
    return pQ && !strcmp( pLit, pQ );
}

/**Function*************************************************************

  Synopsis    [Assigns the pin roles from the functional data expression.]

  Description [Accepts a single literal of an input pin (D or !D), the
  hold form with feedback from the state (EN ? D : Q or EN ? Q : D, with
  D possibly complemented), and a multiplexer of two input pins (see
  Scl_LibertySeqMux). The select appears in both products with opposite
  polarities; products and literals may come in any order. Returns NULL
  on success and the reason otherwise. Never guesses a data pin.]

  SideEffects [Modifies the expression in place.]

  SeeAlso     []

***********************************************************************/
static const char * Scl_LibertySeqData( Mio_Seq_t * p, char * pFunc, char * pQ, char * pQN, Vec_Str_t * vTypes, int fTestCell )
{
    const char * pUnsupported = "unsupported or ambiguous functional data expression";
    char * pTerms[2], * pLits[4], * pName;
    int Neg[4], i, k, iPin;
    if ( !Scl_LibertySeqSplit(pFunc, 1, pTerms) )
    {
        pName = Mio_SeqParseLit( pTerms[0], &p->fNegData );
        iPin = Mio_SeqFindPin( p, pName );
        if ( iPin < 0 || Vec_StrEntry(&p->vRoles, iPin) != MIO_SEQ_IN )
            return pUnsupported;
        Vec_StrWriteEntry( &p->vRoles, iPin, MIO_SEQ_D );
        return NULL;
    }
    if ( !Scl_LibertySeqSplit(pTerms[0], 0, pLits) || !Scl_LibertySeqSplit(pTerms[1], 0, pLits+2) )
        return pUnsupported;
    for ( i = 0; i < 4; i++ )
        pLits[i] = Mio_SeqParseLit( pLits[i], Neg+i );
    for ( i = 0; i < 2; i++ )
    for ( k = 2; k < 4; k++ )
    {
        int One, Zero, Sel, Data, Hold, PinOne, PinZero;
        if ( Neg[i] == Neg[k] || strcmp(pLits[i], pLits[k]) )
            continue;
        // the other literals of the products selected by 1 and by 0
        One  = (Neg[i] ? k : i) ^ 1;
        Zero = (Neg[i] ? i : k) ^ 1;
        Sel  = Mio_SeqFindPin( p, pLits[i] );
        if ( Sel < 0 || Vec_StrEntry(&p->vRoles, Sel) != MIO_SEQ_IN )
            continue;
        // the hold form: the other product selects the state
        for ( Hold = 0; Hold < 2; Hold++ )
        {
            int h = Hold ? One : Zero, d = Hold ? Zero : One;
            if ( !Scl_LibertySeqIsQ(pLits[h], Neg[h], pQ, pQN) )
                continue;
            Data = Mio_SeqFindPin( p, pLits[d] );
            if ( Data < 0 || Data == Sel || Vec_StrEntry(&p->vRoles, Data) != MIO_SEQ_IN )
                return pUnsupported;
            Vec_StrWriteEntry( &p->vRoles, Sel, MIO_SEQ_EN );
            Vec_StrWriteEntry( &p->vRoles, Data, MIO_SEQ_D );
            p->fNegEnable = Hold;
            p->fNegData = Neg[d];
            return NULL;
        }
        // the multiplexer form: two other uncomplemented input pins
        PinOne  = Mio_SeqFindPin( p, pLits[One] );
        PinZero = Mio_SeqFindPin( p, pLits[Zero] );
        if ( Neg[One] || Neg[Zero] || PinOne < 0 || PinZero < 0 || PinOne == Sel || PinZero == Sel || PinOne == PinZero ||
             Vec_StrEntry(&p->vRoles, PinOne) != MIO_SEQ_IN || Vec_StrEntry(&p->vRoles, PinZero) != MIO_SEQ_IN )
            continue;
        return Scl_LibertySeqMux( p, Sel, PinOne, PinZero, vTypes, fTestCell );
    }
    return pUnsupported;
}

/**Function*************************************************************

  Synopsis    [Records the first reason why a cell cannot be imported.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Scl_LibertySeqFail( Mio_Seq_t * p, const char * pReason )
{
    if ( p->pError == NULL )
        p->pError = pReason;
}

/**Function*************************************************************

  Synopsis    [Describes a cell with a state group.]

  Description [Records the external pins with their roles. A cell with
  one scalar ff or latch group gets a usable description if the model is
  supported. Other models (statetable, ff_bank, latch_bank, several state
  groups, bus pins and so on) get a description with the reason.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Scl_LibertySeqCell( Scl_Tree_t * p, Scl_Item_t * pCell, char * pCellName, Mio_SeqLib_t ** pp )
{
    Scl_Item_t * pGroup, * pPin, * pState = NULL;
    Mio_Seq_t * pSeq = Mio_SeqCreate( pCellName );
    Vec_Str_t * vTypes;
    char * pNames, * pQ, * pQN, * pSave = NULL;
    char * pFunc, * pEvent, * pClock, * pKeyData, * pKeyClock;
    int fNeg = 0, nGroups = 0, nBanks = 0, nTables = 0;
    Scl_ItemForEachChild( p, pCell, pGroup )
    {
        if ( !Scl_LibertyCompare(p, pGroup->Key, (char *)"ff") || !Scl_LibertyCompare(p, pGroup->Key, (char *)"latch") )
        {
            pState = pGroup;
            nGroups++;
        }
        else if ( !Scl_LibertyCompare(p, pGroup->Key, (char *)"ff_bank") || !Scl_LibertyCompare(p, pGroup->Key, (char *)"latch_bank") )
            nBanks++;
        else if ( !Scl_LibertyCompare(p, pGroup->Key, (char *)"statetable") )
            nTables++;
    }
    if ( nBanks )
        pSeq->pError = "multi-bit ff_bank or latch_bank cells are not supported";
    else if ( nTables && !nGroups )
        pSeq->pError = "statetable cells are not supported";
    else if ( nGroups + nTables != 1 )
        pSeq->pError = "cells with several state groups are not supported";
    else if ( Scl_LibertyItemNum(p, pCell, (char *)"bus") || Scl_LibertyItemNum(p, pCell, (char *)"bundle") )
        pSeq->pError = "cells with bus or bundle pins are not supported";
    else if ( Scl_LibertyItemNum(p, pCell, (char *)"pin") > SCL_SEQ_PIN_MAX )
        pSeq->pError = "cells with more than 256 pins are not supported";
    if ( pSeq->pError )
    {
        Mio_SeqInsert( pp, pSeq );
        return;
    }
    pSeq->fLatch = !Scl_LibertyCompare( p, pState->Key, (char *)"latch" );
    pSeq->fAsync = Scl_LibertyItemNum(p, pState, (char *)"clear") || Scl_LibertyItemNum(p, pState, (char *)"preset");
    // each state name may have its own quotes
    pNames = Scl_LibertySeqCopy( p, pState->Head );
    pQ  = Abc_UtilStrtok( pNames, "\" \t\r\n,", &pSave );
    pQN = Abc_UtilStrtok( NULL, "\" \t\r\n,", &pSave );
    if ( !pQ || Abc_UtilStrtok(NULL, "\" \t\r\n,", &pSave) || (pQN && !strcmp(pQ, pQN)) )
        Scl_LibertySeqFail( pSeq, "ambiguous state names" );
    pKeyData  = (char *)(pSeq->fLatch ? "data_in" : "next_state");
    pKeyClock = (char *)(pSeq->fLatch ? "enable" : "clocked_on");
    pSeq->pData   = Scl_LibertySeqAttr( p, pState, pKeyData );
    pSeq->pClock  = Scl_LibertySeqAttr( p, pState, pKeyClock );
    pSeq->pClear  = Scl_LibertySeqAttr( p, pState, (char *)"clear" );
    pSeq->pPreset = Scl_LibertySeqAttr( p, pState, (char *)"preset" );
    if ( strlen(pSeq->pData) > SCL_SEQ_EXPR_MAX || strlen(pSeq->pClock) > SCL_SEQ_EXPR_MAX )
    {
        // keep the texts short enough for the scans below
        pSeq->pData[0] = pSeq->pClock[0] = 0;
        Scl_LibertySeqFail( pSeq, "the data or clock expression is too long" );
    }
    pFunc  = Abc_UtilStrsav( pSeq->pData );
    pEvent = Abc_UtilStrsav( pSeq->pClock );
    pClock = Mio_SeqParseLit( pEvent, &pSeq->fNegClock );
    if ( Scl_LibertyItemNum(p, pState, pKeyData) != 1 || Scl_LibertyItemNum(p, pState, pKeyClock) != 1 )
        Scl_LibertySeqFail( pSeq, "unsupported data or clock expression" );
    if ( Scl_LibertyItemNum(p, pState, (char *)"clocked_on_also") || Scl_LibertyItemNum(p, pState, (char *)"enable_also") ||
         Scl_LibertyItemNum(p, pState, (char *)"data_in_also") )
        Scl_LibertySeqFail( pSeq, "clocked_on_also, enable_also and data_in_also are not supported" );
    vTypes = Vec_StrAlloc( 8 );
    Scl_ItemForEachChildName( p, pCell, pPin, (char *)"pin" )
    {
        char * pName = Scl_LibertySeqCopy( p, pPin->Head );
        char * pDir = Scl_LibertySeqAttr( p, pPin, (char *)"direction" );
        int Role = MIO_SEQ_IN, Type = SCL_SEQ_NONE;
        if ( !strcmp(pDir, "input") )
        {
            if ( !strcmp(pName, pClock) )
                Role = MIO_SEQ_CLK;
            Type = Scl_LibertySeqType( p, pCell, pPin, pName );
        }
        else if ( !strcmp(pDir, "output") )
        {
            char * pOut = Scl_LibertySeqAttr( p, pPin, (char *)"function" );
            char * pLit = strlen(pOut) <= SCL_SEQ_EXPR_MAX ? Mio_SeqParseLit( pOut, &fNeg ) : NULL;
            if ( pLit == NULL )
                Scl_LibertySeqFail( pSeq, "an output expression is too long" );
            else if ( pQ && !strcmp(pLit, pQ) )
                Role = fNeg ? MIO_SEQ_QN : MIO_SEQ_Q;
            else if ( pQN && !strcmp(pLit, pQN) )
                Role = fNeg ? MIO_SEQ_Q : MIO_SEQ_QN;
            else
                Scl_LibertySeqFail( pSeq, "output is not a state literal" );
            ABC_FREE( pOut );
        }
        else
            Scl_LibertySeqFail( pSeq, "unsupported sequential pin direction" );
        if ( Scl_LibertyItemNum(p, pPin, (char *)"direction") != 1 || Scl_LibertyItemNum(p, pPin, (char *)"function") > 1 )
            Scl_LibertySeqFail( pSeq, "ambiguous sequential pin" );
        if ( Scl_LibertyItemNum(p, pPin, (char *)"three_state") )
            Scl_LibertySeqFail( pSeq, "three-state output" );
        if ( (pQ && !strcmp(pName, pQ)) || (pQN && !strcmp(pName, pQN)) )
            Scl_LibertySeqFail( pSeq, "a state name is also a pin name" );
        Mio_SeqAddPin( pSeq, pName, Role );
        Vec_StrPush( vTypes, (char)Type );
        ABC_FREE( pName );
        ABC_FREE( pDir );
    }
    if ( !pSeq->pError && Vec_StrCountEntry(&pSeq->vRoles, MIO_SEQ_CLK) != 1 )
        pSeq->pError = "the clock or enable is not a single input pin";
    if ( !pSeq->pError )
        pSeq->pError = Scl_LibertySeqData( pSeq, pFunc, pQ, pQN, vTypes, Scl_LibertyItemNum(p, pCell, (char *)"test_cell") > 0 );
    Mio_SeqInsert( pp, pSeq );
    Vec_StrFree( vTypes );
    ABC_FREE( pNames );
    ABC_FREE( pFunc );
    ABC_FREE( pEvent );
}

/**Function*************************************************************

  Synopsis    [Checks for a cell with state groups of any kind.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Scl_LibertySeqIsState( Scl_Tree_t * p, Scl_Item_t * pCell )
{
    Scl_Item_t * pAttr;
    Scl_ItemForEachChild( p, pCell, pAttr )
        if ( !Scl_LibertyCompare(p, pAttr->Key, (char *)"ff") ||
             !Scl_LibertyCompare(p, pAttr->Key, (char *)"latch") ||
             !Scl_LibertyCompare(p, pAttr->Key, (char *)"statetable") ||
             !Scl_LibertyCompare(p, pAttr->Key, (char *)"ff_bank") ||
             !Scl_LibertyCompare(p, pAttr->Key, (char *)"latch_bank") )
            return 1;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Returns the constant of a pin of a tie cell.]

  Description [A pin of a tie cell is an output with the function "0" or
  "1". Returns 0 for other pins, 1 for constant 0, 2 for constant 1, and
  -1 for an output whose function is too long to be read.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Scl_LibertySeqConstPin( Scl_Tree_t * p, Scl_Item_t * pPin )
{
    char * pDir, * pFunc, * pLit;
    int fNeg, Value = 0;
    if ( Scl_LibertyItemNum(p, pPin, (char *)"direction") != 1 || Scl_LibertyItemNum(p, pPin, (char *)"function") != 1 || Scl_LibertyItemNum(p, pPin, (char *)"three_state") )
        return 0;
    pDir  = Scl_LibertySeqAttr( p, pPin, (char *)"direction" );
    pFunc = Scl_LibertySeqAttr( p, pPin, (char *)"function" );
    if ( !strcmp(pDir, "output") && strlen(pFunc) > SCL_SEQ_EXPR_MAX )
        Value = -1;
    else if ( !strcmp(pDir, "output") )
    {
        pLit = Mio_SeqParseLit( pFunc, &fNeg );
        if ( !strcmp(pLit, "0") || !strcmp(pLit, "1") )
            Value = 1 + ((pLit[0] == '1') ^ fNeg);
    }
    ABC_FREE( pDir );
    ABC_FREE( pFunc );
    return Value;
}

/**Function*************************************************************

  Synopsis    [Describes a tie cell.]

  Description [All pins of a tie cell are outputs with constant functions.
  The constant of the first pin is that of the description and of every
  pin with the role Q; pins with the other constant get the role QN.
  Returns NULL for other cells, and a description with an error for a
  cell that is too large.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Mio_Seq_t * Scl_LibertySeqConst( Scl_Tree_t * p, Scl_Item_t * pCell, char * pCellName )
{
    Mio_Seq_t * pTie;
    Scl_Item_t * pPin;
    int nPins = Scl_LibertyItemNum( p, pCell, (char *)"pin" ), Value = 0, fLong = 0;
    if ( nPins == 0 || Scl_LibertyItemNum(p, pCell, (char *)"bus") || Scl_LibertyItemNum(p, pCell, (char *)"bundle") )
        return NULL;
    Scl_ItemForEachChildName( p, pCell, pPin, (char *)"pin" )
    {
        int ValuePin = Scl_LibertySeqConstPin( p, pPin );
        if ( ValuePin == 0 )
            return NULL;
        fLong |= ValuePin < 0;
    }
    pTie = Mio_SeqCreate( pCellName );
    // a cell beyond the limits is refused with the reason
    if ( nPins > SCL_SEQ_PIN_MAX )
        pTie->pError = "cells with more than 256 pins are not supported";
    else if ( fLong )
        pTie->pError = "an output expression is too long";
    if ( pTie->pError )
        return pTie;
    Scl_ItemForEachChildName( p, pCell, pPin, (char *)"pin" )
    {
        char * pPinName = Scl_LibertySeqCopy( p, pPin->Head );
        int ValuePin = Scl_LibertySeqConstPin( p, pPin );
        if ( Value == 0 )
            Value = ValuePin;
        Mio_SeqAddPin( pTie, pPinName, ValuePin == Value ? MIO_SEQ_Q : MIO_SEQ_QN );
        ABC_FREE( pPinName );
    }
    pTie->fConst = Value;
    pTie->pData = Abc_UtilStrsav( (char *)(Value == 1 ? "0" : "1") );
    return pTie;
}

/**Function*************************************************************

  Synopsis    [Checks the user's exclusion list.]

  Description [Unlike Scl_LibertyReadCellIsDontUse(), ignores the Liberty
  attribute dont_use, which restricts mapping but not netlist import.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Scl_LibertyReadCellIsExcluded( char * pName, SC_DontUse dont_use )
{
    int i;
    for ( i = 0; i < dont_use.size; i++ )
        if ( Scl_LibertyGlobMatch(dont_use.dont_use_list[i], pName) )
            return 1;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Collects the import-only descriptions of a Liberty library.]

  Description [Describes the cells with state groups of any kind and the
  tie cells. These cells are not gates of the Mio library derived from
  the SCL library, whose contents does not change. Skips the cells in the
  user's exclusion list. Returns NULL if there is nothing to describe.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Mio_SeqLib_t * Scl_LibertyReadSeq( Scl_Tree_t * p, SC_DontUse dont_use )
{
    Mio_SeqLib_t * pSeq = NULL;
    Scl_Item_t * pCell;
    Scl_ItemForEachChildName( p, Scl_LibertyRoot(p), pCell, (char *)"cell" )
    {
        char * pName = Scl_LibertySeqCopy( p, pCell->Head );
        Mio_Seq_t * pTie;
        if ( !Scl_LibertyReadCellIsExcluded(pName, dont_use) )
        {
            if ( Scl_LibertySeqIsState(p, pCell) )
                Scl_LibertySeqCell( p, pCell, pName, &pSeq );
            else if ( (pTie = Scl_LibertySeqConst(p, pCell, pName)) )
                Mio_SeqInsert( &pSeq, pTie );
        }
        ABC_FREE( pName );
    }
    return pSeq;
}

/**Function*************************************************************

  Synopsis    [Experiments with Liberty parsing.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Scl_LibertyTest()
{
    char * pFileName = "bwrc.lib";
    int fVerbose = 1;
    int fVeryVerbose = 0;
    Scl_Tree_t * p;
    Vec_Str_t * vStr;
//    return;
    p = Scl_LibertyParse( pFileName, fVeryVerbose );
    if ( p == NULL )
        return;
//    Scl_LibertyParseDump( p, "temp_.lib" );
    SC_DontUse dont_use = {0};
    vStr = Scl_LibertyReadSclStr( p, fVerbose, fVeryVerbose, dont_use, 0);
    Scl_LibertyStringDump( "test_scl.lib", vStr );
    Vec_StrFree( vStr );
    Scl_LibertyStop( p, fVerbose );
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
