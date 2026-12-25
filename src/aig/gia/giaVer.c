/**CFile****************************************************************

  FileName    [giaVer.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Writing Verilog from a GIA.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 24, 2026.]

***********************************************************************/

#include "gia.h"
#include "misc/extra/extra.h"
#include "map/mio/mio.h"
#include "base/main/main.h"
#include "misc/util/utilNam.h"
#include "misc/util/utilTruth.h"
#include <ctype.h>
#include <limits.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Gia_VerBit_t_ Gia_VerBit_t;
struct Gia_VerBit_t_
{
    int             Name;       // scalar name or bus name
    int             Port;       // external name, different from Name with -pb
    int             Base;       // candidate bus name
    int             Index;      // bit index, or -1 for a scalar
    int             Width;      // number of bits in this port
};

// A MUX assignment has the most fields (name, assignment, and three literals).
enum { GIA_VER_FIELDS = 5, GIA_VER_BATCH = 64, GIA_VER_BYTES = 65536 };

typedef struct Gia_VerGrid_t_ Gia_VerGrid_t;
struct Gia_VerGrid_t_
{
    Vec_Str_t       Data;       // consecutive statements in their original order
    Vec_Int_t       Sizes;      // lengths of the fields of each statement
    Vec_Str_t       Line;       // one formatted line
    int             Widths[GIA_VER_FIELDS];
    int             nFields;
    int             Indent;
    int             fRight;     // right-justify operands after the first field
    const char *    pDecl;      // optional prefix of a wire or reg list
};

typedef struct Gia_Ver_t_ Gia_Ver_t;
struct Gia_Ver_t_
{
    Gia_Man_t *     pGia;
    FILE *          pFile;
    Vec_Str_t *     vText;      // one complete statement
    Gia_VerGrid_t   Grid;
    int             Stops[GIA_VER_FIELDS];
    int             nStops;
    int             nWidth;     // maximum line length, including indentation
    int             nMinWidth;  // width needed by an indivisible token
    int             fStrict;    // an explicit -W also limits individual tokens
    int             fAlign;     // align corresponding fields across rows
    int             nDigits;    // &write_ver object numbering, or 0 for direct port references
    int             Ports;      // automatic, scalar, buffered or grouped
    int             fSeparate;  // classic scalar port list and separate declarations
    int             nState;     // registers in the interface module of sequential -p
    int             Style;
    Vec_Bit_t *     vTempIds;   // IDs which may collide with supplied names
    Vec_Bit_t *     vBuffers;   // positive phases used by structural logic
    Vec_Bit_t *     vInverts;   // shared inverters in scalar primitive Verilog
    Vec_Wrd_t       Truths;     // validated truth tables in LUT order
    Mio_Cell2_t *   pCells;     // active cell library in mapper order
    int             nCells;
    int             Clk, Rst;   // optional control port names
    Abc_Nam_t *     pNames;
    int             iFirstName; // earlier names are keywords
    Gia_VerBit_t *  pIns;
    Gia_VerBit_t *  pOuts;
    int *           pNodes;     // optional internal names, indexed by object ID
    char *          pModule;
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Reserves Verilog and SystemVerilog keywords for escaping.]

***********************************************************************/
static void Gia_VerKeywords( Gia_Ver_t * p )
{
    const char * pWords =
        "accept_on alias always always_comb always_ff always_latch and assert assign assume automatic "
        "before begin bind bins binsof bit break buf bufif0 bufif1 byte case casex casez cell chandle "
        "checker class clocking cmos config const constraint context continue cover covergroup coverpoint "
        "cross deassign default defparam design disable dist do edge else end endcase endchecker endclass "
        "endclocking endconfig endfunction endgenerate endgroup endinterface endmodule endpackage endprimitive "
        "endprogram endproperty endspecify endsequence endtable endtask enum event eventually expect export "
        "extends extern final first_match for force foreach forever fork forkjoin function generate genvar "
        "global highz0 highz1 if iff ifnone ignore_bins illegal_bins implements implies import incdir include "
        "initial inout input inside instance int integer interconnect interface intersect join join_any join_none "
        "large let liblist library local localparam logic longint macromodule matches medium modport module "
        "nand negedge nettype new nexttime nmos nor noshowcancelled not notif0 notif1 null or output package "
        "packed parameter pmos posedge primitive priority program property protected pull0 pull1 pulldown pullup "
        "pulsestyle_ondetect pulsestyle_onevent pure rand randc randcase randsequence rcmos real realtime ref "
        "reg reject_on release repeat restrict return rnmos rpmos rtran rtranif0 rtranif1 s_always s_eventually "
        "s_nexttime s_until s_until_with scalared sequence shortint shortreal showcancelled signed small soft solve "
        "specify specparam static string strong strong0 strong1 struct super supply0 supply1 sync_accept_on "
        "sync_reject_on table tagged task this throughout time timeprecision timeunit tran tranif0 tranif1 "
        "tri tri0 tri1 triand trior trireg type typedef union unique unique0 unsigned until until_with untyped "
        "use uwire var vectored virtual void wait wait_order wand weak weak0 weak1 while wildcard wire with "
        "within wor xnor xor ";
    char * pBeg, * pEnd;
    for ( pBeg = (char *)pWords; *pBeg; pBeg = pEnd + 1 )
    {
        pEnd = strchr( pBeg, ' ' );
        Abc_NamStrFindOrAddLim( p->pNames, pBeg, pEnd, NULL );
    }
    p->iFirstName = Abc_NamObjNumMax( p->pNames );
}

/**Function*************************************************************

  Synopsis    [Checks whether an identifier requires Verilog escaping.]

***********************************************************************/
static int Gia_VerEscape( Gia_Ver_t * p, char * pStr )
{
    char * q;
    int Name;
    if ( isdigit((unsigned char)*pStr) || *pStr == '$' )
        return 1;
    for ( q = pStr; *q; q++ )
        if ( !isalnum((unsigned char)*q) && *q != '_' && *q != '$' )
            return 1;
    Name = Abc_NamStrFind( p->pNames, pStr );
    return Name && Name < p->iFirstName;
}

/**Function*************************************************************

  Synopsis    [Prints an identifier and terminates escaped names with a space.]

***********************************************************************/
static void Gia_VerIdent( Gia_Ver_t * p, char * pStr )
{
    int fEscape = Gia_VerEscape( p, pStr );
    if ( fEscape )
        Vec_StrPush( p->vText, '\\' );
    Vec_StrPrintStr( p->vText, pStr );
    if ( fEscape )
        Vec_StrPush( p->vText, ' ' );
}

/**Function*************************************************************

  Synopsis    [Prints an identifier from the name table.]

***********************************************************************/
static void Gia_VerName( Gia_Ver_t * p, int Name )
{
    Gia_VerIdent( p, Abc_NamStr(p->pNames, Name) );
}

/**Function*************************************************************

  Synopsis    [Reserves a supplied name, if present and unique.]

  Description [A negative count marks an occupied name. A positive count
  records the number of indexed pins with this base across both directions.]

***********************************************************************/
static int Gia_VerReserve( Gia_Ver_t * p, Vec_Int_t * vCounts, Vec_Ptr_t * vNames, int i, Gia_VerBit_t * pBit )
{
    char * pStr, * pEnd, * q;
    int Name, Index = 0;
    if ( !vNames || i >= Vec_PtrSize(vNames) || !(pStr = (char *)Vec_PtrEntry(vNames, i)) )
        return 0;
    if ( *pStr == '\\' )
        pStr++;
    pEnd = pStr + strlen(pStr);
    while ( pEnd > pStr && isspace((unsigned char)pEnd[-1]) )
        pEnd--;
    if ( pEnd == pStr )
        return 0;
    for ( q = pStr; q < pEnd; q++ )
        if ( (unsigned char)*q <= ' ' || (unsigned char)*q > '~' || *q == '`' )
            return 0;
    // Check only the affected temporary IDs. Cell instances use literals.
    q = pStr + (!strncmp(pStr, "inv", 3) ? 3 : strchr("nabu", *pStr) ? 1 : 0);
    if ( q > pStr && q < pEnd && isdigit((unsigned char)*q) )
    {
        unsigned Id = 0, Limit = (p->pCells ? 2u : 1u) * Gia_ManObjNum(p->pGia);
        while ( q < pEnd && isdigit((unsigned char)*q) )
            Id = 10 * Id + (*q++ - '0');
        if ( Id < Limit && (q == pEnd || *q == '[') )
        {
            if ( !p->vTempIds )
                p->vTempIds = Vec_BitStart( Limit );
            Vec_BitWriteEntry( p->vTempIds, Id, 1 );
        }
    }
    Name = Abc_NamStrFindOrAddLim( p->pNames, pStr, pEnd, NULL );
    if ( Vec_IntGetEntry(vCounts, Name) < 0 )
        Name = 0;
    else
        Vec_IntWriteEntry( vCounts, Name, -1 );
    if ( pBit == NULL || pEnd[-1] != ']' )
        return Name;
    for ( q = pEnd - 1; q > pStr && isdigit((unsigned char)q[-1]); q-- ) {}
    if ( q <= pStr+1 || q[-1] != '[' || q == pEnd-1 || (*q == '0' && q+1 < pEnd-1) )
        return Name;
    pEnd = q - 1;
    for ( ; *q != ']'; q++ )
    {
        if ( Index > (INT_MAX - (*q - '0')) / 10 )
            return Name;
        Index = 10 * Index + (*q - '0');
    }
    // Keep the bit scalar when one past the highest index overflows an int.
    if ( Index == INT_MAX )
        return Name;
    pBit->Index = Index;
    pBit->Base = Abc_NamStrFindOrAddLim( p->pNames, pStr, pEnd, NULL );
    if ( Vec_IntGetEntry(vCounts, pBit->Base) >= 0 )
        Vec_IntAddToEntry( vCounts, pBit->Base, 1 );
    return Name;
}

/**Function*************************************************************

  Synopsis    [Generates an unused name without displacing a supplied one.]

***********************************************************************/
static int Gia_VerFresh( Gia_Ver_t * p, const char * pBase )
{
    char Buffer[64];
    int i, Name, fFound;
    Name = Abc_NamStrFindOrAdd( p->pNames, (char *)pBase, &fFound );
    for ( i = 1; fFound; i++ )
    {
        snprintf( Buffer, sizeof(Buffer), "%s_%d", pBase, i );
        Name = Abc_NamStrFindOrAdd( p->pNames, Buffer, &fFound );
    }
    return Name;
}

/**Function*************************************************************

  Synopsis    [Packs only complete, adjacent, unit-stride runs of bits.]

***********************************************************************/
static void Gia_VerGroup( Gia_Ver_t * p, Vec_Int_t * vCounts, Gia_VerBit_t * pBits, int nBits, int fOut )
{
    int i, k, Step, Width, nDigits = Abc_MinInt( 10, Abc_Base10Log(nBits) );
    int fClassic = p->Ports != GIA_VER_AUTO;
    if ( p->Ports == GIA_VER_GROUPED && p->Style != GIA_VER_NAND &&
         !(fOut ? p->pGia->vNamesOut : p->pGia->vNamesIn) && nBits )
    {
        int Name = Gia_VerFresh( p, fOut ? "_o_" : "_i_" );
        for ( i = 0; i < nBits; i++ )
            pBits[i].Name = Name, pBits[i].Index = i, pBits[i].Width = nBits;
        return;
    }
    for ( i = 0; i < nBits; i++ )
    {
        Gia_VerBit_t * b = pBits + i;
        char Buffer[32];
        if ( !b->Name )
        {
            if ( fClassic )
                snprintf( Buffer, sizeof(Buffer), fOut ? "z%0*dz" : "x%0*dx", nDigits, i );
            else
                snprintf( Buffer, sizeof(Buffer), fOut ? "po%0*d" : "pi%0*d", Abc_MaxInt(2, nDigits), i );
            b->Name = Gia_VerFresh( p, Buffer );
        }
        if ( p->Ports == GIA_VER_BUFFERED )
        {
            snprintf( Buffer, sizeof(Buffer), fOut ? "y%0*dy" : "a%0*da", nDigits, i );
            b->Port = Gia_VerFresh( p, Buffer );
        }
        b->Width = 1;
        // A unique bit zero is a scalar port in bit-blasted RTL. Keep
        // its base name for named connections unless -p requested bits.
        if ( b->Base && b->Index == 0 && Vec_IntEntry(vCounts, b->Base) == 1 )
            b->Name = b->Base;
        if ( !b->Base || (Width = Vec_IntEntry(vCounts, b->Base)) < 2 || Width > nBits-i )
            continue;
        Vec_IntWriteEntry( vCounts, b->Base, -1 );
        Step = b[1].Index > b->Index ? 1 : -1;
        for ( k = 1; k < Width; k++ )
            if ( b[k].Base != b->Base || b[k].Index - b[k-1].Index != Step )
                break;
        if ( k != Width )
            continue;
        for ( k = 0; k < Width; k++ )
        {
            b[k].Name = b->Base;
            b[k].Width = Width;
        }
        i += Width - 1;
    }
}

/**Function*************************************************************

  Synopsis    [Checks for a top-level name that would shadow a mapped cell.]

***********************************************************************/
static int Gia_VerModuleClash( Gia_Ver_t * p )
{
    int i;
    if ( p->Style != GIA_VER_MAPPED )
        return 0;
    if ( !p->pCells )
        return !strncmp(p->pModule, "LUT", 3) && p->pModule[3] >= '2' &&
               p->pModule[3] <= '6' && !p->pModule[4];
    for ( i = 0; i < p->nCells; i++ )
    {
        Mio_Gate_t * pGate = (Mio_Gate_t *)p->pCells[i].pMioGate;
        if ( pGate && !strcmp(p->pModule, Mio_GateReadName(pGate)) )
            return 1;
    }
    return 0;
}

/**Function*************************************************************

  Synopsis    [Derives the port layout shared by all styles of output.]

***********************************************************************/
static void Gia_VerPrepare( Gia_Ver_t * p, int fUsePi )
{
    Gia_Man_t * pGia = p->pGia;
    Vec_Int_t * vCounts = Vec_IntAlloc( 256 );
    Gia_Obj_t * pObj;
    int i, nPis = Gia_ManPiNum(pGia), nPos = Gia_ManPoNum(pGia);
    int fScalar = p->Ports == GIA_VER_SCALAR || p->Ports == GIA_VER_BUFFERED;
    int fNodes = pGia->vNamesNode && Vec_PtrSize(pGia->vNamesNode) == Gia_ManObjNum(pGia);
    char * pName = pGia->pName && *pGia->pName ? Extra_FileNameWithoutPath(pGia->pName) : NULL;
    int nChars;
    if ( !pName || !*pName )
        pName = (char *)"top";
    nChars = strlen(pName);
    p->pNames = Abc_NamStart( 512, 12 );
    Gia_VerKeywords( p );
    p->pModule = ABC_ALLOC( char, nChars + 2 + (p->Ports == GIA_VER_GROUPED ? 8 : 0) );
    for ( i = 0; i < nChars; i++ )
        p->pModule[i] = isalnum((unsigned char)pName[i]) ? pName[i] : '_';
    p->pModule[i] = 0;
    if ( isdigit((unsigned char)*p->pModule) || Abc_NamStrFind(p->pNames, p->pModule) )
    {
        memmove( p->pModule+1, p->pModule, nChars+1 );
        p->pModule[0] = '_';
        nChars++;
    }
    if ( p->Ports == GIA_VER_GROUPED )
        strcpy( p->pModule + nChars, "_wrapper" );
    while ( Gia_VerModuleClash(p) )
    {
        p->pModule = ABC_REALLOC( char, p->pModule, nChars + 2 );
        p->pModule[nChars++] = '_';
        p->pModule[nChars] = 0;
    }
    p->pIns = ABC_CALLOC( Gia_VerBit_t, nPis );
    p->pOuts = ABC_CALLOC( Gia_VerBit_t, nPos );
    for ( i = 0; i < nPis; i++ )
        p->pIns[i].Name = Gia_VerReserve( p, vCounts, pGia->vNamesIn, i, fScalar ? NULL : p->pIns+i );
    for ( i = 0; i < nPos; i++ )
        p->pOuts[i].Name = Gia_VerReserve( p, vCounts, pGia->vNamesOut, i, fScalar ? NULL : p->pOuts+i );
    if ( fNodes || (Gia_ManRegNum(pGia) && pGia->vNamesIn) )
    {
        p->pNodes = ABC_CALLOC( int, Gia_ManObjNum(pGia) );
        Gia_ManForEachRo( pGia, pObj, i )
            p->pNodes[Gia_ObjId(pGia,pObj)] = Gia_VerReserve( p, vCounts, pGia->vNamesIn, nPis+i, NULL );
        if ( fNodes )
        {
            Gia_ManForEachAnd( pGia, pObj, i )
                p->pNodes[i] = Gia_VerReserve( p, vCounts, pGia->vNamesNode, i, NULL );
        }
    }
    Gia_VerGroup( p, vCounts, p->pIns, nPis, 0 );
    Gia_VerGroup( p, vCounts, p->pOuts, nPos, 1 );
    for ( i = 0; i < nPis; i++ )
        if ( !p->pIns[i].Port )
            p->pIns[i].Port = p->pIns[i].Name;
    for ( i = 0; i < nPos; i++ )
        if ( !p->pOuts[i].Port )
            p->pOuts[i].Port = p->pOuts[i].Name;
    if ( Gia_ManRegNum(pGia) && !fUsePi )
    {
        p->Clk = Gia_VerFresh( p, "clk" );
        p->Rst = Gia_VerFresh( p, "rst" );
    }
    Vec_IntFree( vCounts );
}

/**Function*************************************************************

  Synopsis    [Releases the per-writer formatting buffers.]

***********************************************************************/
static void Gia_VerGridFree( Gia_VerGrid_t * p )
{
    Vec_StrErase( &p->Data );
    Vec_IntErase( &p->Sizes );
    Vec_StrErase( &p->Line );
}

/**Function*************************************************************

  Synopsis    [Fits up to four numbered nodes per row as in &write_ver.]

***********************************************************************/
static inline int Gia_VerColumns( Gia_Ver_t * p, int Limit, int Width, int nFields )
{
    int nCols = 1 + (Limit - Width) / (Width + 2);
    return p->nDigits && nFields > 1 ? Abc_MinInt( 4, nCols ) : nCols;
}

/**Function*************************************************************

  Synopsis    [Finishes one compact line or a batch of aligned statements.]

  Description [A wire or reg list repeats its declaration on each line.
  Ordinary statements are separated by two spaces. Only interior fields
  receive padding, so no line has trailing spaces.]

***********************************************************************/
static void Gia_VerFlush( Gia_Ver_t * p )
{
    Gia_VerGrid_t * g = &p->Grid;
    Vec_Str_t * vLine = &g->Line;
    char * pData = Vec_StrArray(&g->Data);
    int i, k, Width = 0, Lead = 0, nCols, nItems, Limit = p->nWidth - g->Indent;
    if ( !Vec_StrSize(&g->Data) )
        return;
    if ( !p->fAlign )
    {
        if ( g->pDecl )
            Vec_StrPush( &g->Data, ';' );
        else
            while ( Vec_StrSize(&g->Data) && Vec_StrEntryLast(&g->Data) == ' ' )
                Vec_StrPop( &g->Data );
        Vec_StrPush( &g->Data, '\n' );
        fwrite( Vec_StrArray(&g->Data), 1, Vec_StrSize(&g->Data), p->pFile );
        Vec_StrClear( &g->Data );
        return;
    }
    nItems = Vec_IntSize(&g->Sizes) / g->nFields;
    if ( g->pDecl )
        Limit -= (int)strlen(g->pDecl) + 1;
    for ( k = 0; k < g->nFields; k++ )
        Width += g->Widths[k];
    assert( Width <= Limit );
    // Indent continuation rows under the first scalar port name.
    if ( g->nFields == 1 && !g->pDecl && nItems > 1 )
    {
        int First = Vec_IntEntry( &g->Sizes, 0 ), Max = 0;
        if ( First > 6 && pData[6] != '[' && !memcmp(pData, "input ", 6) )
            Lead = 6;
        if ( First > 7 && pData[7] != '[' && !memcmp(pData, "output ", 7) )
            Lead = 7;
        for ( i = 1; i < nItems; i++ )
            Max = Abc_MaxInt( Max, Vec_IntEntry(&g->Sizes, i) );
        if ( Max > Limit - Lead )
            Lead = 0;
        Width = Abc_MaxInt( Max, First - Lead );
        Limit -= Lead;
    }
    nCols = Gia_VerColumns( p, Limit, Width, g->nFields );
    // A list that fits on a single line needs no vertical alignment.
    if ( g->nFields == 1 && Vec_StrSize(&g->Data) + 2*(nItems-1) <= Limit + Lead )
        nCols = nItems;
    for ( i = 0; i < nItems; i++ )
    {
        int fLast = i+1 == nItems || (i+1) % nCols == 0;
        if ( i % nCols == 0 )
        {
            Vec_StrFill( vLine, g->Indent + (i ? Lead : 0), ' ' );
            if ( g->pDecl )
                Vec_StrPrintStr( vLine, g->pDecl );
        }
        for ( k = 0; k < g->nFields; k++ )
        {
            int n = Vec_IntEntry( &g->Sizes, i*g->nFields+k );
            int Pad = g->Widths[k] - n;
            int fRight = k > 0 && g->fRight;
            if ( g->nFields == 1 )
                Pad = nCols >= nItems ? 0 : Width + (i ? 0 : Lead) - n;
            if ( fRight )
                Vec_StrFillExtra( vLine, Vec_StrSize(vLine) + Pad, ' ' );
            Vec_StrPushBuffer( vLine, pData, n );
            pData += n;
            if ( g->pDecl && k+1 == g->nFields )
                Vec_StrPush( vLine, fLast ? ';' : ',' );
            if ( !fRight && (!fLast || k+1 < g->nFields) )
                Vec_StrFillExtra( vLine, Vec_StrSize(vLine) + Pad, ' ' );
        }
        if ( fLast )
        {
            while ( Vec_StrSize(vLine) && Vec_StrEntryLast(vLine) == ' ' )
                Vec_StrPop( vLine );
            assert( Vec_StrSize(vLine) <= p->nWidth );
            Vec_StrPush( vLine, '\n' );
            fwrite( Vec_StrArray(vLine), 1, Vec_StrSize(vLine), p->pFile );
        }
        else
            Vec_StrPrintStr( vLine, g->pDecl ? " " : "  " );
    }
    Vec_StrClear( &g->Data );
    Vec_IntClear( &g->Sizes );
    memset( g->Widths, 0, sizeof(g->Widths) );
}

/**Function*************************************************************

  Synopsis    [Splits a long pin connection at punctuation between tokens.]

  Description [Escaped identifiers can themselves contain punctuation.
  An indivisible token longer than the limit is reported to the caller.]

***********************************************************************/
static int Gia_VerBreak( char * pText, int n, int nWidth )
{
    int i = 0, Start;
    while ( i < n && pText[i] != ' ' )
    {
        Start = i;
        if ( pText[i] == '\\' )
            while ( i < n && pText[i] != ' ' )
                i++;
        else
        {
            while ( i < n && (isalnum((unsigned char)pText[i]) ||
                    pText[i] == '_' || pText[i] == '$' || pText[i] == '\'') )
                i++;
            if ( i == Start )
                i++;
        }
        if ( i > nWidth )
            return Start ? Start : i;
    }
    return i;
}

/**Function*************************************************************

  Synopsis    [Writes one line, wrapping long statements at safe boundaries.]

***********************************************************************/
static void Gia_VerWrap( Gia_Ver_t * p, Vec_Str_t * vText, int Indent )
{
    char * pText = Vec_StrArray(vText);
    int n = Vec_StrSize(vText);
    while ( n )
    {
        int Space = Indent, Size = n;
        if ( n > p->nWidth - Space )
        {
            for ( Size = p->nWidth - Space; Size && pText[Size] != ' '; Size-- ) {}
            if ( !Size )
            {
                Size = Gia_VerBreak( pText, n, p->nWidth );
                Space = Abc_MaxInt( 0, Abc_MinInt(Space, p->nWidth - Size) );
                p->nMinWidth = Abc_MaxInt( p->nMinWidth, Size );
            }
        }
        while ( Size > 0 && pText[Size-1] == ' ' )
            Size--;
        if ( p->pFile && Size )
            fprintf( p->pFile, "%*s%.*s\n", Space, "", Size, pText );
        pText += Size;
        n -= Size;
        while ( n && *pText == ' ' )
            pText++, n--;
        Indent = 4;
    }
}

/**Function*************************************************************

  Synopsis    [Marks a field boundary without parsing Verilog or escaped names.]

***********************************************************************/
static void Gia_VerTab( Gia_Ver_t * p )
{
    if ( !p->fAlign )
        return;
    assert( p->nStops < GIA_VER_FIELDS - 1 );
    p->Stops[p->nStops++] = Vec_StrSize(p->vText);
}

/**Function*************************************************************

  Synopsis    [Separates the two sides of a continuous or clocked assignment.]

***********************************************************************/
static void Gia_VerOperator( Gia_Ver_t * p, const char * pOp )
{
    Gia_VerTab( p );
    Vec_StrPrintStr( p->vText, pOp );
    Gia_VerTab( p );
}

/**Function*************************************************************

  Synopsis    [Packs a complete statement or queues it for column alignment.]

  Description [Limit lookahead on large designs. When the widest fields
  would exceed the line limit, start a fresh group. An oversized individual
  statement uses the ordinary line wrapper without alignment padding.]

***********************************************************************/
static void Gia_VerEmit( Gia_Ver_t * p, int Indent, int fRight )
{
    Gia_VerGrid_t * g = &p->Grid;
    int i, Width = 0, Size = Vec_StrSize(p->vText), Limit = p->nWidth - Indent;
    int nFields = p->nStops + 1, nItems = Vec_IntSize(&g->Sizes) / nFields;
    p->Stops[p->nStops] = Size;
    p->nStops = 0;
    if ( g->pDecl )
        Limit -= (int)strlen(g->pDecl) + 1;
    if ( Size > Limit || Size > GIA_VER_BYTES )
    {
        Gia_VerFlush( p );
        if ( g->pDecl )
        {
            Vec_StrClear( &g->Line );
            Vec_StrPrintStr( &g->Line, g->pDecl );
            Vec_StrPushBuffer( &g->Line, Vec_StrArray(p->vText), Size );
            Vec_StrPush( &g->Line, ';' );
            Gia_VerWrap( p, &g->Line, Indent );
        }
        else
            Gia_VerWrap( p, p->vText, Indent );
        Vec_StrClear( p->vText );
        return;
    }
    // The hierarchy preflight needs only the lengths of unbreakable tokens.
    if ( !p->pFile )
    {
        Vec_StrClear( p->vText );
        return;
    }
    // Compact output only needs the current line. Reserve the final
    // semicolon on declaration lines and bound storage for very large -W.
    if ( !p->fAlign )
    {
        int n = Vec_StrSize(&g->Data);
        if ( n && (g->Indent != Indent || n + 2 + Size + (g->pDecl != NULL) > Abc_MinInt(p->nWidth, GIA_VER_BYTES)) )
            Gia_VerFlush( p );
        if ( !Vec_StrSize(&g->Data) )
        {
            g->Indent = Indent;
            Vec_StrFill( &g->Data, Indent, ' ' );
            if ( g->pDecl )
                Vec_StrPrintStr( &g->Data, g->pDecl );
        }
        else
            Vec_StrPushTwo( &g->Data, g->pDecl ? ',' : ' ', ' ' );
        Vec_StrPushBuffer( &g->Data, Vec_StrArray(p->vText), Size );
        Vec_StrClear( p->vText );
        return;
    }
    for ( i = nFields-1; i > 0; i-- )
        p->Stops[i] -= p->Stops[i-1];
    for ( i = 0; i < nFields; i++ )
        Width += Abc_MaxInt( g->Widths[i], p->Stops[i] );
    // Finish a batch at a row boundary. Keep an unusually long operand
    // from forcing large gaps throughout the surrounding expressions.
    if ( g->nFields != nFields || g->Indent != Indent || g->fRight != fRight ||
         Width > Limit || Vec_StrSize(&g->Data) + Size > GIA_VER_BYTES ||
         (fRight && Width > 4*(Vec_StrSize(&g->Data) + Size) / (3*(nItems+1))) ||
         (nItems >= GIA_VER_BATCH && (nFields > 1 || g->pDecl) &&
          nItems % Gia_VerColumns(p, Limit, Width, nFields) == 0) )
        Gia_VerFlush( p );
    g->nFields = nFields;
    g->Indent = Indent;
    g->fRight = fRight;
    for ( i = 0; i < nFields; i++ )
    {
        g->Widths[i] = Abc_MaxInt( g->Widths[i], p->Stops[i] );
        Vec_IntPush( &g->Sizes, p->Stops[i] );
    }
    Vec_StrPushBuffer( &g->Data, Vec_StrArray(p->vText), Size );
    Vec_StrClear( p->vText );
}

/**Function*************************************************************

  Synopsis    [Writes an item on a line of its own.]

***********************************************************************/
static void Gia_VerLine( Gia_Ver_t * p, int Indent, const char * pEnd )
{
    Gia_VerFlush( p );
    Vec_StrPrintStr( p->vText, pEnd );
    Gia_VerWrap( p, p->vText, Indent );
    Vec_StrClear( p->vText );
}

/**Function*************************************************************

  Synopsis    [Prints the reference to one port bit.]

***********************************************************************/
static void Gia_VerBit( Gia_Ver_t * p, Gia_VerBit_t * b )
{
    Gia_VerName( p, b->Name );
    if ( b->Width > 1 )
        Vec_StrPrintF( p->vText, "[%d]", b->Index );
}

/**Function*************************************************************

  Synopsis    [Names temporary wires without storing one string per node.]

***********************************************************************/
static void Gia_VerTemp( Gia_Ver_t * p, const char * pPrefix, int Id )
{
    char Buffer[64];
    int i = 0, nDigits = Abc_MaxInt( 1, Abc_MinInt(10, p->nDigits) );
    if ( !p->vTempIds || !Vec_BitEntry(p->vTempIds, Id) )
    {
        Vec_StrPrintStr( p->vText, pPrefix );
        Vec_StrPrintNumStar( p->vText, Id, nDigits );
        return;
    }
    snprintf( Buffer, sizeof(Buffer), "%s%0*d", pPrefix, nDigits, Id );
    while ( Abc_NamStrFind(p->pNames, Buffer) )
        snprintf( Buffer, sizeof(Buffer), "%s%0*d_%d", pPrefix, nDigits, Id, ++i );
    Vec_StrPrintStr( p->vText, Buffer );
}

/**Function*************************************************************

  Synopsis    [Prints a port, register or internal wire by object ID.]

***********************************************************************/
static void Gia_VerObj( Gia_Ver_t * p, int Id )
{
    Gia_Obj_t * pObj = Gia_ManObj(p->pGia, Id);
    if ( !p->nDigits && Gia_ObjIsPi(p->pGia, pObj) && !(p->vBuffers && Vec_BitEntry(p->vBuffers, Id)) )
        Gia_VerBit( p, p->pIns + Gia_ObjCioId(pObj) );
    else if ( p->pNodes && p->pNodes[Id] )
        Gia_VerName( p, p->pNodes[Id] );
    else
        Gia_VerTemp( p, "n", Id );
}

/**Function*************************************************************

  Synopsis    [Prints a literal in the phase used by the selected mapping.]

***********************************************************************/
static void Gia_VerLit( Gia_Ver_t * p, int Lit )
{
    int Id = Abc_Lit2Var(Lit), fCompl = Abc_LitIsCompl(Lit);
    if ( p->nDigits )
    {
        // GiaHie_PrintObjLit reserves the same column for both phases.
        Vec_StrPush( p->vText, fCompl ? '~' : ' ' );
        Gia_VerObj( p, Id );
        return;
    }
    if ( !Id )
    {
        Vec_StrPrintStr( p->vText, fCompl ? "1'b1" : "1'b0" );
        return;
    }
    if ( fCompl && (p->pCells || (p->vInverts && Vec_BitEntry(p->vInverts, Id))) )
    {
        Gia_VerTemp( p, "inv", Id );
        return;
    }
    if ( p->Style == GIA_VER_NAND && Gia_ObjIsAnd(Gia_ManObj(p->pGia, Id)) )
        fCompl ^= 1;
    if ( fCompl )
        Vec_StrPush( p->vText, '~' );
    Gia_VerObj( p, Id );
}

/**Function*************************************************************

  Synopsis    [Prints port declarations or the wrapper's positional connections.]

  Description [Pin zero of a group always connects to the rightmost bit.
  The same order is used for descending and ascending Verilog ranges.]

***********************************************************************/
static void Gia_VerPorts( Gia_Ver_t * p, int fOut, int fWrapper )
{
    Gia_VerBit_t * pBits = fOut ? p->pOuts : p->pIns;
    int nBits = fOut ? Gia_ManPoNum(p->pGia) : Gia_ManPiNum(p->pGia);
    int i, fComma = !fOut && Gia_ManPoNum(p->pGia);
    char c = fOut ? 'o' : 'i';
    for ( i = 0; i < nBits; i += pBits[i].Width )
    {
        Gia_VerBit_t * b = pBits + i;
        int Last = i + b->Width - 1;
        if ( fWrapper )
        {
            if ( i >= nBits - p->nState )
                Vec_StrPrintF( p->vText, "%c%c[%d]", c, c, i - (nBits - p->nState) );
            else if ( Last > i )
                Vec_StrPrintF( p->vText, "%c[%d:%d]", c, Last, i );
            else
                Vec_StrPrintF( p->vText, "%c[%d]", c, i );
        }
        else
        {
            if ( !p->fSeparate && (i == 0 || Last > i || pBits[i-1].Width > 1) )
                Vec_StrPrintStr( p->vText, fOut ? "output " : "input " );
            if ( Last > i )
                Vec_StrPrintF( p->vText, "[%d:%d] ", pBits[Last].Index, b->Index );
            Gia_VerName( p, b->Port );
        }
        if ( Last+1 < nBits || fComma )
            Vec_StrPush( p->vText, ',' );
        if ( p->nDigits && !fWrapper && b->Width > 1 )
            Gia_VerLine( p, 2, "" );
        else
            Gia_VerEmit( p, fWrapper ? 4 : 2, 0 );
    }
    Gia_VerFlush( p );
}

/**Function*************************************************************

  Synopsis    [Groups names in one declaration per line. NULL finishes the list.]

***********************************************************************/
static void Gia_VerDeclare( Gia_Ver_t * p, const char * pType )
{
    if ( !pType )
    {
        Gia_VerFlush( p );
        p->Grid.pDecl = NULL;
        return;
    }
    p->Grid.pDecl = pType;
    Gia_VerEmit( p, 2, 0 );
}

/**Function*************************************************************

  Synopsis    [Writes separate port declarations for the ABC structural reader.]

***********************************************************************/
static void Gia_VerScalarPorts( Gia_Ver_t * p )
{
    int i;
    if ( p->Clk )
    {
        Gia_VerName( p, p->Clk );
        Gia_VerDeclare( p, "input " );
        Gia_VerName( p, p->Rst );
        Gia_VerDeclare( p, "input " );
    }
    for ( i = 0; i < Gia_ManPiNum(p->pGia); i++ )
    {
        Gia_VerName( p, p->pIns[i].Port );
        Gia_VerDeclare( p, "input " );
    }
    Gia_VerDeclare( p, NULL );
    for ( i = 0; i < Gia_ManPoNum(p->pGia); i++ )
    {
        Gia_VerName( p, p->pOuts[i].Port );
        Gia_VerDeclare( p, "output " );
    }
    Gia_VerDeclare( p, NULL );
}

/**Function*************************************************************

  Synopsis    [Writes the module header or the packed interface wrapper.]

***********************************************************************/
static void Gia_VerInterface( Gia_Ver_t * p, int fWrapper )
{
    int nIns = Gia_ManPiNum(p->pGia), nOuts = Gia_ManPoNum(p->pGia);
    int fSeparate = p->fSeparate && !fWrapper;
    if ( fWrapper )
        nIns -= p->nState, nOuts -= p->nState;
    Vec_StrPrintStr( p->vText, "module " );
    Vec_StrPrintStr( p->vText, p->pModule );
    Gia_VerLine( p, 0, fWrapper ? "_wrapper (" : " (" );
    if ( p->Clk )
    {
        if ( !fSeparate )
            Vec_StrPrintStr( p->vText, "input " );
        Gia_VerName( p, p->Clk );
        if ( p->nDigits && !fWrapper )
        {
            Gia_VerLine( p, 2, "," );
            Vec_StrPrintStr( p->vText, "input " );
        }
        else
            Vec_StrPrintStr( p->vText, fSeparate ? ", " : ", input " );
        Gia_VerName( p, p->Rst );
        Gia_VerLine( p, 2, nIns || nOuts ? "," : "" );
    }
    if ( fWrapper )
    {
        if ( nIns )
            Vec_StrPrintF( p->vText, "input [%d:0] i%s", nIns-1, nOuts ? "," : "" );
        if ( nOuts )
            Vec_StrPrintF( p->vText, "%soutput [%d:0] o", nIns ? " " : "", nOuts-1 );
        Gia_VerLine( p, 2, "" );
        Gia_VerLine( p, 0, ");" );
        if ( p->nState )
        {
            Vec_StrPrintF( p->vText, "reg [%d:0] ii", p->nState - 1 );
            Gia_VerLine( p, 2, ";" );
            Vec_StrPrintF( p->vText, "wire [%d:0] oo", p->nState - 1 );
            Gia_VerLine( p, 2, ";" );
            Gia_VerLine( p, 2, "always @(posedge i[0])" );
            Gia_VerLine( p, 4, "ii <= oo;" );
        }
        Vec_StrPrintStr( p->vText, p->pModule );
        Gia_VerLine( p, 2, " dut (" );
        if ( p->Clk )
        {
            Gia_VerName( p, p->Clk );
            Vec_StrPrintStr( p->vText, ", " );
            Gia_VerName( p, p->Rst );
            Gia_VerLine( p, 4, nIns || nOuts ? "," : "" );
        }
    }
    Gia_VerPorts( p, 0, fWrapper );
    Gia_VerPorts( p, 1, fWrapper );
    Gia_VerLine( p, fWrapper ? 2 : 0, ");" );
    if ( fSeparate )
        Gia_VerScalarPorts( p );
    if ( fWrapper )
        Gia_VerLine( p, 0, "endmodule" );
    fputc( '\n', p->pFile );
}

/**Function*************************************************************

  Synopsis    [Writes a CI or CO range in declaration or concatenation order.]

  Description [Adapted from GiaHie_WriteObjRange in abcHieGia.c. Use
  the actual object IDs even when CIs and COs are not consecutive.]

***********************************************************************/
static void Gia_VerWriteObjRange( Gia_Ver_t * p, int iStart, int iStop, int fReverse, int fCis )
{
    int i;
    for ( i = 0; i < iStop - iStart; i++ )
    {
        int Idx = fReverse ? iStop - 1 - i : iStart + i;
        int Id = fCis ? Gia_ManCiIdToId(p->pGia, Idx) : Gia_ManCoIdToId(p->pGia, Idx);
        if ( i )
            Vec_StrPrintStr( p->vText, ", " );
        Gia_VerObj( p, Id );
    }
}

/**Function*************************************************************

  Synopsis    [Connects the named ports to their numbered wires.]

  Description [The input and output assignments of &write_ver use the
  same two lists in opposite directions. A bus is connected as a whole,
  with its rightmost bit at the first object in the range. A flat list
  of scalar ports uses one concatenation in reverse order on both sides.]

***********************************************************************/
static void Gia_VerWritePortRange( Gia_Ver_t * p, Gia_VerBit_t * pBits, int iStart, int iStop )
{
    int i;
    for ( i = iStop - 1; i >= iStart; i -= pBits[i].Width )
    {
        if ( i < iStop - 1 )
            Vec_StrPrintStr( p->vText, ", " );
        Gia_VerName( p, pBits[i].Name );
    }
}
static void Gia_VerPortAssigns( Gia_Ver_t * p, int fOut )
{
    Gia_VerBit_t * pBits = fOut ? p->pOuts : p->pIns;
    int i, Next, nBits = fOut ? Gia_ManPoNum(p->pGia) : Gia_ManPiNum(p->pGia);
    int fFlat = nBits > 2;
    for ( i = 0; i < nBits && fFlat; i++ )
        fFlat = pBits[i].Width == 1;
    for ( i = 0; i < nBits; i = Next )
    {
        int fConcat = fFlat || pBits[i].Width > 1;
        Next = fFlat ? nBits : i + pBits[i].Width;
        Vec_StrPrintStr( p->vText, fConcat ? "assign { " : "assign " );
        if ( fOut )
            Gia_VerWritePortRange( p, pBits, i, Next );
        else
            Gia_VerWriteObjRange( p, i, Next, 1, 1 );
        if ( fConcat )
        {
            Gia_VerLine( p, 2, " } =" );
            Vec_StrPrintStr( p->vText, "{ " );
        }
        else
            Vec_StrPrintStr( p->vText, " = " );
        if ( fOut )
            Gia_VerWriteObjRange( p, i, Next, 1, 0 );
        else
            Gia_VerWritePortRange( p, pBits, i, Next );
        Gia_VerLine( p, fConcat ? 4 : 2, fConcat ? " };" : ";" );
    }
}

/**Function*************************************************************

  Synopsis    [Checks whether the constant object needs a wire.]

***********************************************************************/
static int Gia_VerConstUsed( Gia_Man_t * p )
{
    Gia_Obj_t * pObj;
    int i;
    Gia_ManForEachAnd( p, pObj, i )
        if ( Gia_ObjFaninId0(pObj, i) == 0 || Gia_ObjFaninId1(pObj, i) == 0 ||
             (Gia_ObjIsMux(p, pObj) && Gia_ObjFaninId2(p, i) == 0) )
            return 1;
    Gia_ManForEachCo( p, pObj, i )
        if ( Gia_ObjIsConst0(Gia_ObjFanin0(pObj)) )
            return 1;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Writes the interface sections of GiaHie_DumpInterfaceAssigns.]

***********************************************************************/
static void Gia_VerInterfaceAssigns( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    if ( Gia_ManPiNum(g) )
    {
        Vec_StrPrintStr( p->vText, "wire " );
        Gia_VerWriteObjRange( p, 0, Gia_ManPiNum(g), 0, 1 );
        Gia_VerLine( p, 2, ";" );
        fputc( '\n', p->pFile );
        Gia_VerPortAssigns( p, 0 );
        fputc( '\n', p->pFile );
    }
    if ( Gia_ManCoNum(g) )
    {
        Vec_StrPrintStr( p->vText, "wire " );
        Gia_VerWriteObjRange( p, 0, Gia_ManCoNum(g), 0, 0 );
        Gia_VerLine( p, 2, ";" );
        fputc( '\n', p->pFile );
        Gia_VerPortAssigns( p, 1 );
        if ( Gia_ManPoNum(g) )
            fputc( '\n', p->pFile );
    }
    if ( Gia_ManRegNum(g) )
    {
        Vec_StrPrintStr( p->vText, "reg  " );
        Gia_VerWriteObjRange( p, Gia_ManPiNum(g), Gia_ManCiNum(g), 0, 1 );
        Gia_VerLine( p, 2, ";" );
        fputc( '\n', p->pFile );
    }
    if ( Gia_VerConstUsed(g) )
    {
        Vec_StrPrintStr( p->vText, "wire " );
        Gia_VerObj( p, 0 );
        Gia_VerLine( p, 2, " = 1'b0;" );
        fputc( '\n', p->pFile );
    }
}

/**Function*************************************************************

  Synopsis    [Writes one AND, XOR or MUX as an assignment.]

***********************************************************************/
static void Gia_VerAssign( Gia_Ver_t * p, Gia_Obj_t * pObj, int Id )
{
    int Lit0 = Gia_ObjFaninLit0(pObj, Id), Lit1 = Gia_ObjFaninLit1(pObj, Id);
    Vec_StrPrintStr( p->vText, p->fSeparate ? "assign " : "wire " );
    Gia_VerObj( p, Id );
    Gia_VerOperator( p, " = " );
    if ( Gia_ObjIsMux(p->pGia, pObj) )
    {
        Gia_VerLit( p, Gia_ObjFaninLit2(p->pGia, Id) );
        Vec_StrPrintStr( p->vText, " ? " );
        Gia_VerTab( p );
        Gia_VerLit( p, Lit1 );
        Vec_StrPrintStr( p->vText, " : " );
        Gia_VerTab( p );
        Gia_VerLit( p, Lit0 );
    }
    else
    {
        Gia_VerLit( p, Lit0 );
        Vec_StrPrintStr( p->vText, Gia_ObjIsXor(pObj) ? " ^ " : " & " );
        Gia_VerTab( p );
        Gia_VerLit( p, Lit1 );
    }
    Vec_StrPush( p->vText, ';' );
    Gia_VerEmit( p, 2, 1 );
}

/**Function*************************************************************

  Synopsis    [Writes a two-input gate or a product term of a MUX.]

***********************************************************************/
static void Gia_VerGate( Gia_Ver_t * p, const char * pType, const char * pPrefix, int Id, int Lit0, int Lit1 )
{
    Vec_StrPrintStr( p->vText, pType );
    Vec_StrPrintStr( p->vText, " ( " );
    Gia_VerTab( p );
    if ( pPrefix )
        Gia_VerTemp( p, pPrefix, Id );
    else
        Gia_VerObj( p, Id );
    Vec_StrPrintStr( p->vText, ", " );
    Gia_VerTab( p );
    Gia_VerLit( p, Lit0 );
    Vec_StrPrintStr( p->vText, ", " );
    Gia_VerTab( p );
    Gia_VerLit( p, Lit1 );
    Vec_StrPrintStr( p->vText, " );" );
    Gia_VerEmit( p, 2, 1 );
}

/**Function*************************************************************

  Synopsis    [Emits native nodes without changing the GIA or its mapping.]

  Description [In NAND mode each internal wire represents the negative
  phase. A MUX is implemented by selecting complemented data inputs.]

***********************************************************************/
static void Gia_VerGates( Gia_Ver_t * p, Gia_Obj_t * pObj, int Id )
{
    int Lit0 = Gia_ObjFaninLit0(pObj, Id), Lit1 = Gia_ObjFaninLit1(pObj, Id);
    int fNand = p->Style == GIA_VER_NAND;
    int fMux = Gia_ObjIsMux(p->pGia, pObj);
    if ( fMux || (fNand && Gia_ObjIsXor(pObj)) )
    {
        int Sel = fMux ? Gia_ObjFaninLit2(p->pGia, Id) : Lit1;
        if ( !fMux )
            Lit1 = Abc_LitNot(Lit0);
        Gia_VerGate( p, fNand ? "nand" : "and", "a", Id, Sel, Lit1 ^ fNand );
        Gia_VerGate( p, fNand ? "nand" : "and", "b", Id, Abc_LitNot(Sel), Lit0 ^ fNand );
        Vec_StrPrintStr( p->vText, fNand ? "nand ( " : "or ( " );
        Gia_VerTab( p );
        Gia_VerObj( p, Id );
        Vec_StrPrintStr( p->vText, ", " );
        Gia_VerTab( p );
        Gia_VerTemp( p, "a", Id );
        Vec_StrPrintStr( p->vText, ", " );
        Gia_VerTab( p );
        Gia_VerTemp( p, "b", Id );
        Vec_StrPrintStr( p->vText, " );" );
        Gia_VerEmit( p, 2, 1 );
    }
    else
        Gia_VerGate( p, fNand ? "nand" : Gia_ObjIsXor(pObj) ? "xor" : "and", NULL, Id, Lit0, Lit1 );
}

/**Function*************************************************************

  Synopsis    [Marks the phases used by gates, MUX selects and outputs.]

***********************************************************************/
static Vec_Bit_t * Gia_VerFindPhase( Gia_Man_t * g, int fCompl )
{
    Vec_Bit_t * vUsed = Vec_BitStart( Gia_ManObjNum(g) );
    Gia_Obj_t * pObj;
    int i;
    Gia_ManForEachAnd( g, pObj, i )
    {
        if ( Gia_ObjFaninC0(pObj) == fCompl )
            Vec_BitWriteEntry( vUsed, Gia_ObjFaninId0(pObj, i), 1 );
        if ( Gia_ObjFaninC1(pObj) == fCompl )
            Vec_BitWriteEntry( vUsed, Gia_ObjFaninId1(pObj, i), 1 );
        if ( Gia_ObjIsMux(g, pObj) )
            Vec_BitWriteEntry( vUsed, Gia_ObjFaninId2(g, i), 1 );
    }
    Gia_ManForEachCo( g, pObj, i )
        if ( Gia_ObjFaninC0(pObj) == fCompl )
            Vec_BitWriteEntry( vUsed, Gia_ObjFaninId0p(g, pObj), 1 );
    return vUsed;
}

/**Function*************************************************************

  Synopsis    [Drives the used PI buffers and shared inverters of -p.]

***********************************************************************/
static void Gia_VerPhases( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    int i, Id;
    Gia_ManForEachPi( g, pObj, i )
    {
        Id = Gia_ObjId(g, pObj);
        if ( Vec_BitEntry(p->vBuffers, Id) )
        {
            Gia_VerObj( p, Id );
            Gia_VerDeclare( p, "wire " );
        }
    }
    for ( i = 1; i < Gia_ManObjNum(p->pGia); i++ )
        if ( Vec_BitEntry(p->vInverts, i) )
        {
            Gia_VerTemp( p, "inv", i );
            Gia_VerDeclare( p, "wire " );
        }
    Gia_VerDeclare( p, NULL );
    Gia_ManForEachPi( g, pObj, i )
    {
        Id = Gia_ObjId(g, pObj);
        if ( !Vec_BitEntry(p->vBuffers, Id) )
            continue;
        Vec_StrPrintStr( p->vText, "buf ( " );
        Gia_VerObj( p, Id );
        Vec_StrPrintStr( p->vText, ", " );
        Gia_VerBit( p, p->pIns+i );
        Vec_StrPrintStr( p->vText, " );" );
        Gia_VerEmit( p, 2, 1 );
    }
    for ( i = 1; i < Gia_ManObjNum(p->pGia); i++ )
        if ( Vec_BitEntry(p->vInverts, i) )
        {
            Vec_StrPrintStr( p->vText, "not ( " );
            Gia_VerTab( p );
            Gia_VerTemp( p, "inv", i );
            Vec_StrPrintStr( p->vText, ", " );
            Gia_VerTab( p );
            pObj = Gia_ManObj( g, i );
            if ( Gia_ObjIsPi(g, pObj) )
                Gia_VerBit( p, p->pIns+Gia_ObjCioId(pObj) );
            else
                Gia_VerObj( p, i );
            Vec_StrPrintStr( p->vText, " );" );
            Gia_VerEmit( p, 2, 1 );
        }
}

/**Function*************************************************************

  Synopsis    [Declares only driven nets, including both phases of a cell.]

***********************************************************************/
static void Gia_VerWires( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    int i;
    if ( p->pCells )
    {
        Gia_ManForEachCell( g, i )
        {
            Gia_VerLit( p, i );
            Gia_VerDeclare( p, "wire " );
        }
    }
    else
    {
        Gia_ManForEachAnd( g, pObj, i )
        {
            if ( p->Style == GIA_VER_MAPPED && !Gia_ObjIsLut(g, i) )
                continue;
            Gia_VerObj( p, i );
            if ( p->Style != GIA_VER_MAPPED && p->Style != GIA_VER_ASSIGN && (Gia_ObjIsMux(g, pObj) ||
                (p->Style == GIA_VER_NAND && Gia_ObjIsXor(pObj))) )
            {
                Gia_VerDeclare( p, "wire " );
                Gia_VerTemp( p, "a", i );
                Gia_VerDeclare( p, "wire " );
                Gia_VerTemp( p, "b", i );
            }
            Gia_VerDeclare( p, "wire " );
        }
    }
    Gia_VerDeclare( p, NULL );
}

/**Function*************************************************************

  Synopsis    [Connects the outputs and clocks all registers together.]

***********************************************************************/
static void Gia_VerOutputs( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj, * pRo;
    int i, nOutputs = p->nDigits ? Gia_ManCoNum(g) : Gia_ManPoNum(g);
    Gia_VerFlush( p );
    for ( i = 0; i < nOutputs; i++ )
    {
        int Lit = Gia_ObjFaninLit0p(g, Gia_ManCo(g, i));
        if ( p->nDigits )
        {
            Vec_StrPrintStr( p->vText, "assign " );
            Gia_VerObj( p, Gia_ManCoIdToId(g, i) );
            Vec_StrPrintStr( p->vText, " = " );
            Gia_VerLit( p, Lit );
            Gia_VerLine( p, 2, ";" );
            continue;
        }
        if ( p->Style == GIA_VER_GATES )
        {
            int fNot = !p->vInverts && Abc_LitIsCompl(Lit);
            Vec_StrPrintStr( p->vText, fNot ? "not ( " : "buf ( " );
            Gia_VerTab( p );
            Gia_VerBit( p, p->pOuts+i );
            Vec_StrPrintStr( p->vText, ", " );
            Gia_VerTab( p );
            Gia_VerLit( p, Lit ^ fNot );
            Vec_StrPrintStr( p->vText, " );" );
        }
        else
        {
            Vec_StrPrintStr( p->vText, "assign " );
            Gia_VerBit( p, p->pOuts+i );
            Gia_VerOperator( p, " = " );
            Gia_VerLit( p, Lit );
            Vec_StrPush( p->vText, ';' );
        }
        Gia_VerEmit( p, 2, 1 );
    }
    Gia_VerFlush( p );
    if ( p->nDigits && nOutputs )
        fputc( '\n', p->pFile );
    if ( !Gia_ManRegNum(g) )
        return;
    Vec_StrPrintStr( p->vText, "always @(posedge " );
    if ( p->Clk )
        Gia_VerName( p, p->Clk );
    else
        Gia_VerObj( p, Gia_ManCiIdToId(g, 0) );
    Gia_VerLine( p, 2, ") begin" );
    Gia_ManForEachRiRo( g, pObj, pRo, i )
    {
        Gia_VerObj( p, Gia_ObjId(g, pRo) );
        if ( p->nDigits )
        {
            Vec_StrPrintStr( p->vText, " <= " );
            Gia_VerObj( p, Gia_ObjId(g, pObj) );
            Gia_VerLine( p, 6, ";" );
            continue;
        }
        Gia_VerOperator( p, " <= " );
        Gia_VerLit( p, Gia_ObjFaninLit0p(g, pObj) );
        Vec_StrPush( p->vText, ';' );
        Gia_VerEmit( p, 4, 1 );
    }
    Gia_VerLine( p, 2, "end" );
    if ( p->nDigits )
        fputc( '\n', p->pFile );
}

/**Function*************************************************************

  Synopsis    [Checks that a literal is driven by the mapped cover.]

***********************************************************************/
static int Gia_VerHasDriver( Gia_Man_t * g, int Lit )
{
    return Lit < 2 || Gia_ObjIsCell(g, Lit) ||
        (!Abc_LitIsCompl(Lit) && Gia_ObjIsCi(Gia_ManObj(g, Abc_Lit2Var(Lit))));
}

/**Function*************************************************************

  Synopsis    [Checks cell indices and physical pin connections before opening the file.]

***********************************************************************/
static int Gia_VerCheckCells( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    int i, Lit, Fan, nLits = 2 * Gia_ManObjNum(g);
    int nSize = Vec_IntSize(g->vCellMapping);
    if ( !Abc_FrameReadGlobalFrame() || !Abc_FrameReadLibGen() )
        return 0;
    p->pCells = Mio_CollectRootsNewDefault2( 6, &p->nCells, 0 );
    if ( !p->pCells || p->nCells < 4 || nSize < nLits )
        return 0;
    Gia_ManForEachCell( g, Lit )
    {
        int Id = Abc_Lit2Var(Lit), Off = Vec_IntEntry(g->vCellMapping, Lit);
        int Gate, Size;
        pObj = Gia_ManObj( g, Id );
        if ( Gia_ObjIsCo(pObj) || (Gia_ObjIsCi(pObj) && !Abc_LitIsCompl(Lit)) )
            return 0;
        if ( Gia_ObjIsCellInv(g, Lit) )
        {
            if ( Gia_ObjIsCellInv(g, Lit^1) || !Gia_VerHasDriver(g, Lit^1) )
                return 0;
            continue;
        }
        if ( Gia_ObjIsCellBuf(g, Lit) )
        {
            if ( !Gia_ObjIsBuf(pObj) || Abc_LitIsCompl(Lit) || !Gia_VerHasDriver(g, Gia_ObjFaninLit0(pObj, Id)) )
                return 0;
            continue;
        }
        if ( Off < nLits || Off >= nSize || !Gia_ObjIsAnd(pObj) )
            return 0;
        Size = Gia_ObjCellSize( g, Lit );
        if ( Size < 0 || Size > 6 || Off > nSize - 2 - Size )
            return 0;
        Gate = Gia_ObjCellId( g, Lit );
        if ( Gate < 0 || Gate >= p->nCells || (int)p->pCells[Gate].nFanins != Size )
            return 0;
        Gia_CellForEachFanin( g, Lit, Fan, i )
            if ( Fan < 0 || Abc_Lit2Var(Fan) >= Id || !Gia_VerHasDriver(g, Fan) )
                return 0;
    }
    Gia_ManForEachCo( g, pObj, i )
        if ( !Gia_VerHasDriver(g, Gia_ObjFaninLit0p(g, pObj)) )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Returns the library index of an ordinary cell or a special gate.]

***********************************************************************/
static int Gia_VerCellId( Gia_Man_t * g, int Lit )
{
    return Gia_ObjIsCellInv(g, Lit) ? 3 : Gia_ObjIsCellBuf(g, Lit) ? 2 : Gia_ObjCellId(g, Lit);
}

/**Function*************************************************************

  Synopsis    [Begins a named pin connection.]

***********************************************************************/
static void Gia_VerPin( Gia_Ver_t * p, char * pName )
{
    Vec_StrPrintStr( p->vText, " ." );
    Gia_VerIdent( p, pName );
    Vec_StrPush( p->vText, '(' );
}

/**Function*************************************************************

  Synopsis    [Identifies the synthetic constant cells added by the Liberty reader.]

***********************************************************************/
static int Gia_VerIsConst( Mio_Gate_t * pGate )
{
    return !Mio_GateReadPinNum(pGate) &&
        (!strcmp(Mio_GateReadName(pGate), "_const0_") || !strcmp(Mio_GateReadName(pGate), "_const1_"));
}

/**Function*************************************************************

  Synopsis    [Writes physical cells using the mapper's pin order and phases.]

***********************************************************************/
static void Gia_VerCells( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    int Lit, k;
    Gia_ManForEachCell( g, Lit )
    {
        int fInv = Gia_ObjIsCellInv(g, Lit);
        int fBuf = Gia_ObjIsCellBuf(g, Lit);
        int Gate = Gia_VerCellId( g, Lit );
        Mio_Gate_t * pGate = (Mio_Gate_t *)p->pCells[Gate].pMioGate;
        if ( Gia_VerIsConst(pGate) )
        {
            Vec_StrPrintStr( p->vText, "assign " );
            Gia_VerLit( p, Lit );
            Gia_VerOperator( p, " = " );
            Vec_StrPrintStr( p->vText, Mio_GateReadTruth(pGate) ? "1'b1;" : "1'b0;" );
            Gia_VerEmit( p, 2, 1 );
            continue;
        }
        Gia_VerIdent( p, Mio_GateReadName(pGate) );
        Gia_VerTab( p );
        Vec_StrPush( p->vText, ' ' );
        Gia_VerTemp( p, "u", Lit );
        Gia_VerTab( p );
        Vec_StrPrintStr( p->vText, " (" );
        for ( k = 0; k < (int)p->pCells[Gate].nFanins; k++ )
        {
            int Fan = fInv ? Lit ^ 1 : fBuf ? Gia_ObjFaninLit0p(g, Gia_ManObj(g, Lit>>1)) : Gia_ObjCellFanin(g, Lit, k);
            Gia_VerPin( p, Mio_GateReadPinName(pGate, k) );
            Gia_VerLit( p, Fan );
            Vec_StrPrintStr( p->vText, ")," );
        }
        Gia_VerPin( p, Mio_GateReadOutName(pGate) );
        Gia_VerLit( p, Lit );
        Vec_StrPrintStr( p->vText, ") );" );
        Gia_VerEmit( p, 2, 0 );
    }
}

/**Function*************************************************************

  Synopsis    [Evaluates one node for 64 input patterns or a LUT truth table.]

***********************************************************************/
static word Gia_VerEval( Gia_Man_t * g, Gia_Obj_t * pObj, int Id, word * pTruth )
{
    word t0 = pTruth[Gia_ObjFaninId0(pObj, Id)];
    word t1 = pTruth[Gia_ObjFaninId1(pObj, Id)];
    if ( Gia_ObjFaninC0(pObj) ) t0 = ~t0;
    if ( Gia_ObjFaninC1(pObj) ) t1 = ~t1;
    if ( Gia_ObjIsMux(g, pObj) )
    {
        word t2 = pTruth[Gia_ObjFaninId2(g, Id)];
        if ( Gia_ObjFaninC2(g, pObj) ) t2 = ~t2;
        return (t2 & t1) | (~t2 & t0);
    }
    return Gia_ObjIsXor(pObj) ? t0 ^ t1 : t0 & t1;
}

/**Function*************************************************************

  Synopsis    [Detects incompatible cell functions with the same pin count.]

  Description [A cell may exploit correlations between its input signals.
  Check the physical pins on actual CI patterns, not independent cut leaves.
  This is exhaustive up to six CIs and a deterministic sample otherwise.
  The mapping records gate indices but no library identity.]

***********************************************************************/
static int Gia_VerCheckCellFunctions( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    word * pTruth = ABC_ALLOC( word, Gia_ManObjNum(g) );
    word Seed = ABC_CONST(0x9e3779b97f4a7c15);
    int i, k, Fan, fOk = 1;
    pTruth[0] = 0;
    Gia_ManForEachCi( g, pObj, i )
    {
        // A local generator leaves ABC's simulation state unchanged.
        Seed ^= Seed << 13;
        Seed ^= Seed >> 7;
        Seed ^= Seed << 17;
        pTruth[Gia_ObjId(g, pObj)] = i < 6 ? s_Truths6[i] : Seed;
    }
    Gia_ManForEachAnd( g, pObj, i )
        pTruth[i] = Gia_VerEval( g, pObj, i, pTruth );
    Gia_ManForEachCell( g, i )
    {
        word Pins[6], Result = pTruth[Abc_Lit2Var(i)];
        if ( Gia_ObjIsCellInv(g, i) || Gia_ObjIsCellBuf(g, i) )
            continue;
        Gia_CellForEachFanin( g, i, Fan, k )
        {
            word Value = pTruth[Abc_Lit2Var(Fan)];
            Pins[k] = Abc_LitIsCompl(Fan) ? ~Value : Value;
        }
        if ( Abc_TtEvalLut6(Pins, p->pCells[Gia_ObjCellId(g, i)].uTruth, k) != (Abc_LitIsCompl(i) ? ~Result : Result) )
        {
            fOk = 0;
            break;
        }
    }
    ABC_FREE( pTruth );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Evaluates a cut and rejects paths reaching an unmarked input.]

  Description [The stack is local to the writer and reused for every cut.
  The traversal includes the select input of a native MUX. A malformed
  cover can expose an arbitrarily deep cone, so avoid recursion.]

***********************************************************************/
static int Gia_VerCutTruth( Gia_Man_t * g, int Root, int * pMarks, word * pTruth, Vec_Int_t * vStack )
{
    Vec_IntClear( vStack );
    Vec_IntPush( vStack, Root );
    pMarks[0] = Root;
    while ( Vec_IntSize(vStack) )
    {
        int Id = Vec_IntEntryLast(vStack), i0, i1, i2;
        Gia_Obj_t * pObj = Gia_ManObj(g, Id);
        if ( !Gia_ObjIsAnd(pObj) )
            return 0;
        i0 = Gia_ObjFaninId0( pObj, Id );
        i1 = Gia_ObjFaninId1( pObj, Id );
        i2 = Gia_ObjIsMux(g, pObj) ? Gia_ObjFaninId2(g, Id) : 0;
        if ( pMarks[i0] != Root )
            Vec_IntPush( vStack, i0 );
        else if ( pMarks[i1] != Root )
            Vec_IntPush( vStack, i1 );
        else if ( pMarks[i2] != Root )
            Vec_IntPush( vStack, i2 );
        else
        {
            pTruth[Id] = Gia_VerEval( g, pObj, Id, pTruth );
            pMarks[Id] = Root;
            Vec_IntPop( vStack );
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Checks LUT drivers and derives all truth tables before writing.]

  Description [Every cut leaf must be a constant, a CI or an earlier LUT.
  Traversing the cone also checks that the leaves cover every path, including
  MUX selects. Retain the computed functions so emission needs no traversal.]

***********************************************************************/
static int Gia_VerCheckLuts( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    int i, k, Fan, fOk = 0, nObjs = Gia_ManObjNum(g), nSize = Vec_IntSize(g->vMapping);
    int * pMarks;
    word * pTruth;
    Vec_Int_t * vStack;
    if ( nSize < nObjs )
        return 0;
    Gia_ManForEachCo( g, pObj, i )
    {
        Fan = Gia_ObjFaninId0p( g, pObj );
        if ( Fan && !Gia_ObjIsCi(Gia_ManObj(g, Fan)) && !Gia_ObjIsLut(g, Fan) )
            return 0;
    }
    pMarks = ABC_CALLOC( int, nObjs );
    pTruth = ABC_ALLOC( word, nObjs );
    vStack = Vec_IntAlloc( 32 );
    pTruth[0] = 0;
    Gia_ManForEachLut( g, i )
    {
        int Off = Vec_IntEntry( g->vMapping, i ), Size;
        if ( Off < nObjs || Off >= nSize || !Gia_ObjIsAnd(Gia_ManObj(g, i)) )
            goto cleanup;
        Size = Gia_ObjLutSize( g, i );
        if ( Size < 0 || Size > 6 || Off > nSize - 2 - Size )
            goto cleanup;
        Gia_LutForEachFanin( g, i, Fan, k )
        {
            if ( !Fan )
                continue;
            if ( Fan < 0 || Fan >= i || (!Gia_ObjIsCi(Gia_ManObj(g, Fan)) && !Gia_ObjIsLut(g, Fan)) )
                goto cleanup;
            pMarks[Fan] = i;
            pTruth[Fan] = s_Truths6[k];
        }
        if ( !Gia_VerCutTruth(g, i, pMarks, pTruth, vStack) )
            goto cleanup;
        Vec_WrdPush( &p->Truths, pTruth[i] );
    }
    fOk = 1;
cleanup:
    Vec_IntFree( vStack );
    ABC_FREE( pMarks );
    ABC_FREE( pTruth );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Provides optional simulation models for LUT2 through LUT6.]

***********************************************************************/
static void Gia_VerLutModels( Gia_Ver_t * p )
{
    int n, k;
    if ( p->nWidth >= 18 )
        Gia_VerLine( p, 0, "`timescale 1ns/1ps" );
    Gia_VerLine( p, 0, "`ifdef LUTSPECS" );
    for ( n = 2; n <= 6; n++ )
    {
        Vec_StrPrintF( p->vText, "module LUT%d #( parameter INIT = %d'h0 ) ( output O, input I0", n, 1<<n );
        for ( k = 1; k < n; k++ )
            Vec_StrPrintF( p->vText, ", I%d", k );
        Gia_VerLine( p, 0, " );" );
        Vec_StrPrintStr( p->vText, "assign O = INIT[ {" );
        for ( k = n-1; k >= 0; k-- )
            Vec_StrPrintF( p->vText, "I%d%s", k, k ? ", " : "" );
        Gia_VerLine( p, 2, "} ];" );
        Gia_VerLine( p, 0, "endmodule" );
    }
    Gia_VerLine( p, 0, "`endif" );
    fputc( '\n', p->pFile );
}

/**Function*************************************************************

  Synopsis    [Writes the existing LUT mapping, padding short cuts with zeros.]

***********************************************************************/
static void Gia_VerLuts( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    int i, k, iLut = 0;
    Gia_ManForEachLut( g, i )
    {
        int Size = Gia_ObjLutSize(g, i), n = Abc_MaxInt(2, Size);
        word Truth = Vec_WrdEntry( &p->Truths, iLut++ );
        if ( n < 6 )
            Truth &= ((word)1 << (1 << n)) - 1;
        Vec_StrPrintF( p->vText, "(* DONT_TOUCH = \"yes\" *) LUT%d #( .INIT( ", n );
        if ( n == 6 && p->nWidth < 20 )
            Vec_StrPrintF( p->vText, "{ 32'h%08x, 32'h%08x }", (unsigned)(Truth >> 32), (unsigned)Truth );
        else
            Vec_StrPrintF( p->vText, "%d'h%0*llx", 1 << n, 1 << (n-2), (unsigned long long)Truth );
        Vec_StrPrintStr( p->vText, " ) ) " );
        Gia_VerTab( p );
        Gia_VerTemp( p, "u", i );
        Gia_VerTab( p );
        Vec_StrPrintStr( p->vText, " (" );
        for ( k = 0; k < n; k++ )
        {
            Vec_StrPrintF( p->vText, " .I%d(", k );
            Gia_VerLit( p, k < Size ? Abc_Var2Lit(Gia_ObjLutFanin(g, i, k), 0) : 0 );
            Vec_StrPrintStr( p->vText, ")," );
        }
        Vec_StrPrintStr( p->vText, " .O(" );
        Gia_VerObj( p, i );
        Vec_StrPrintStr( p->vText, ") );" );
        Gia_VerEmit( p, 2, 0 );
    }
}

/**Function*************************************************************

  Synopsis    [Connects the extra external ports of -pb to the named nets.]

***********************************************************************/
static void Gia_VerBuffers( Gia_Ver_t * p, int fOut )
{
    Gia_VerBit_t * pBits = fOut ? p->pOuts : p->pIns;
    int i, n = fOut ? Gia_ManPoNum(p->pGia) : Gia_ManPiNum(p->pGia);
    int fGate = p->Style == GIA_VER_GATES;
    for ( i = 0; i < n; i++ )
    {
        Gia_VerName( p, pBits[i].Name );
        Gia_VerDeclare( p, "wire " );
    }
    Gia_VerDeclare( p, NULL );
    for ( i = 0; i < n; i++ )
    {
        Vec_StrPrintStr( p->vText, fGate ? "buf ( " : "assign " );
        Gia_VerName( p, fOut ? pBits[i].Port : pBits[i].Name );
        Gia_VerOperator( p, fGate ? ", " : " = " );
        Gia_VerName( p, fOut ? pBits[i].Name : pBits[i].Port );
        Vec_StrPrintStr( p->vText, fGate ? " );" : ";" );
        Gia_VerEmit( p, 2, 1 );
    }
    Gia_VerFlush( p );
}

/**Function*************************************************************

  Synopsis    [Writes the body of one combinational or sequential module.]

***********************************************************************/
static void Gia_VerModule( Gia_Ver_t * p )
{
    Gia_Man_t * g = p->pGia;
    Gia_Obj_t * pObj;
    int i;
    Gia_VerInterface( p, 0 );
    if ( p->Ports == GIA_VER_BUFFERED )
    {
        Gia_VerBuffers( p, 0 );
        Gia_VerBuffers( p, 1 );
    }
    if ( p->nDigits )
        Gia_VerInterfaceAssigns( p );
    else
    {
        Gia_ManForEachRo( g, pObj, i )
        {
            Gia_VerObj( p, Gia_ObjId(g, pObj) );
            Gia_VerDeclare( p, "reg " );
        }
        Gia_VerDeclare( p, NULL );
    }
    if ( p->Style != GIA_VER_ASSIGN || p->fSeparate )
        Gia_VerWires( p );
    if ( p->vInverts )
        Gia_VerPhases( p );
    if ( p->pCells )
        Gia_VerCells( p );
    else if ( p->Style == GIA_VER_MAPPED )
        Gia_VerLuts( p );
    else
    {
        Gia_ManForEachAnd( g, pObj, i )
        {
            if ( p->Style == GIA_VER_ASSIGN )
                Gia_VerAssign( p, pObj, i );
            else
                Gia_VerGates( p, pObj, i );
        }
    }
    Gia_VerFlush( p );
    if ( Gia_ManAndNum(g) )
        fputc( '\n', p->pFile );
    Gia_VerOutputs( p );
    Gia_VerLine( p, 0, "endmodule" );
    if ( p->nDigits )
        fputc( '\n', p->pFile );
}

/**Function*************************************************************

  Synopsis    [Records the width needed for one indivisible identifier.]

***********************************************************************/
static void Gia_VerMeasure( Gia_Ver_t * p, char * pName )
{
    int n = strlen(pName);
    if ( n >= p->nWidth )
        p->nMinWidth = Abc_MaxInt( p->nMinWidth, n + Gia_VerEscape(p, pName) );
}

/**Function*************************************************************

  Synopsis    [Checks the requested width before truncating the output file.]

***********************************************************************/
static void Gia_VerMeasureNames( Gia_Ver_t * p, int fWrapper )
{
    Gia_Man_t * g = p->pGia;
    int i, k;
    p->nMinWidth = strlen(p->pModule) + (fWrapper ? 8 : 0);
    for ( i = 0; i < Gia_ManPiNum(g); i += p->pIns[i].Width )
        Gia_VerMeasure( p, Abc_NamStr(p->pNames, p->pIns[i].Name) );
    for ( i = 0; i < Gia_ManPoNum(g); i += p->pOuts[i].Width )
        Gia_VerMeasure( p, Abc_NamStr(p->pNames, p->pOuts[i].Name) );
    if ( p->pNodes )
        for ( i = 1; i < Gia_ManObjNum(g); i++ )
            if ( p->pNodes[i] && (p->Style != GIA_VER_MAPPED || Gia_ObjIsCi(Gia_ManObj(g, i)) ||
                 (p->pCells ? Gia_ObjIsCell(g, 2*i) : Gia_ObjIsLut(g, i))) )
                Gia_VerMeasure( p, Abc_NamStr(p->pNames, p->pNodes[i]) );
    if ( p->pCells )
    {
        Vec_Bit_t * vUsed = Vec_BitStart( p->nCells );
        Gia_ManForEachCell( g, i )
            Vec_BitWriteEntry( vUsed, Gia_VerCellId(g, i), 1 );
        for ( i = 0; i < p->nCells; i++ )
        {
            Mio_Gate_t * pGate = (Mio_Gate_t *)p->pCells[i].pMioGate;
            if ( !Vec_BitEntry(vUsed, i) )
                continue;
            Gia_VerMeasure( p, Mio_GateReadName(pGate) );
            Gia_VerMeasure( p, Mio_GateReadOutName(pGate) );
            for ( k = 0; k < (int)p->pCells[i].nFanins; k++ )
                Gia_VerMeasure( p, Mio_GateReadPinName(pGate, k) );
        }
        Vec_BitFree( vUsed );
    }
}

/**Function*************************************************************

  Synopsis    [Opens the destination after checking all indivisible names.]

***********************************************************************/
static int Gia_VerOpen( Gia_Ver_t * p, char * pFileName )
{
    if ( p->fStrict && p->nMinWidth > p->nWidth )
    {
        Abc_Print( -1, "A Verilog identifier exceeds the line width. Use -W %d or larger.\n", p->nMinWidth );
        return 0;
    }
    p->pFile = fopen( pFileName, "wb" );
    if ( !p->pFile )
        Abc_Print( -1, "Cannot open output file \"%s\".\n", pFileName );
    return p->pFile != NULL;
}

/**Function*************************************************************

  Synopsis    [Reports errors detected while writing or flushing the stream.]

***********************************************************************/
static int Gia_VerClose( Gia_Ver_t * p, char * pFileName )
{
    int fOk = !ferror(p->pFile);
    if ( fclose(p->pFile) || !fOk || (p->fStrict && p->nMinWidth > p->nWidth) )
    {
        Abc_Print( -1, "Failed to write Verilog file \"%s\".\n", pFileName );
        return 0;
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Writes a GIA without modifying its register count or mapping.]

  Description [Optionally returns the module name for the hierarchy generator.]

***********************************************************************/
static int Gia_VerWrite( Gia_Man_t * g, char * pFileName, int Style, int Ports, int fWrapper, int fUsePi, int fAlign, int nWidth, char ** ppModule )
{
    Gia_Ver_t Man, * p = &Man;
    Gia_Man_t View;
    int fOk = 0;
    memset( p, 0, sizeof(Man) );
    p->Ports = Ports;
    p->fSeparate = (Ports == GIA_VER_SCALAR || Ports == GIA_VER_BUFFERED) && (Style == GIA_VER_GATES || Style == GIA_VER_DIRECT);
    // As in Gia_ManDumpInterface2, expose the ROs/RIs of the gate module
    // to the packed wrapper. Only the local view is combinational.
    if ( p->fSeparate && !fUsePi && Gia_ManRegNum(g) && Gia_ManPiNum(g) )
    {
        p->nState = Gia_ManRegNum(g);
        View = *g;
        View.nRegs = 0;
        g = &View;
        fWrapper = 1;
    }
    p->pGia = g;
    p->Style = Style == GIA_VER_DIRECT ? GIA_VER_ASSIGN : Style;
    p->nDigits = Style == GIA_VER_ASSIGN ? Abc_Base10Log( Gia_ManObjNum(g) ) : 0;
    p->fAlign = fAlign || p->nDigits;
    p->fStrict = nWidth != 0;
    p->nWidth = nWidth ? nWidth : GIA_VER_WIDTH;
    if ( p->nWidth < GIA_VER_WIDTH_MIN || Style < GIA_VER_ASSIGN || Style > GIA_VER_DIRECT ||
         Ports < GIA_VER_AUTO || Ports > GIA_VER_GROUPED || (Ports == GIA_VER_BUFFERED && !p->fSeparate) )
        return 0;
    if ( fUsePi && (!Gia_ManRegNum(g) || !Gia_ManPiNum(g)) )
    {
        Abc_Print( -1, "Using PI 0 as clock requires a sequential AIG with at least one input.\n" );
        return 0;
    }
    if ( Style == GIA_VER_MAPPED )
    {
        if ( Gia_ManHasCellMapping(g) )
        {
            if ( !Gia_VerCheckCells(p) || !Gia_VerCheckCellFunctions(p) )
            {
                Abc_Print( -1, "Cannot resolve the cell mapping. Load the library used for mapping.\n" );
                ABC_FREE( p->pCells );
                return 0;
            }
        }
        else if ( !Gia_ManHasMapping(g) )
        {
            Abc_Print( -1, "Mapped Verilog requires a cell or LUT mapping. Run \"&nf2\" or \"&if -K 6\" first.\n" );
            return 0;
        }
        else if ( !Gia_VerCheckLuts(p) )
        {
            Abc_Print( -1, "Invalid LUT mapping. Each LUT must have at most 6 inputs and cover its entire logic cone.\n" );
            Vec_WrdErase( &p->Truths );
            return 0;
        }
    }
    p->vText = Vec_StrAlloc( 128 );
    Gia_VerPrepare( p, fUsePi );
    if ( Ports != GIA_VER_AUTO && Style == GIA_VER_GATES )
    {
        p->vBuffers = Gia_VerFindPhase( g, 0 );
        p->vInverts = Gia_VerFindPhase( g, 1 );
    }
    if ( p->fStrict )
        Gia_VerMeasureNames( p, fWrapper );
    if ( !Gia_VerOpen(p, pFileName) )
        goto cleanup;
    if ( Style == GIA_VER_MAPPED && !p->pCells )
        Gia_VerLutModels( p );
    if ( fWrapper )
        Gia_VerInterface( p, 1 );
    Gia_VerModule( p );
    fOk = Gia_VerClose( p, pFileName );
    if ( fOk && ppModule )
        *ppModule = Abc_UtilStrsav(p->pModule);
cleanup:
    ABC_FREE( p->pModule );
    ABC_FREE( p->pIns );
    ABC_FREE( p->pOuts );
    ABC_FREE( p->pNodes );
    Vec_BitFreeP( &p->vTempIds );
    Vec_BitFreeP( &p->vBuffers );
    Vec_BitFreeP( &p->vInverts );
    Vec_WrdErase( &p->Truths );
    ABC_FREE( p->pCells );
    Gia_VerGridFree( &p->Grid );
    Vec_StrFree( p->vText );
    Abc_NamStop( p->pNames );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Writes numbered or direct expressions, gates or an existing mapping.]

***********************************************************************/
int Gia_ManWriteVerilog( Gia_Man_t * p, char * pFileName, int Style, int Ports, int fWrapper, int fUsePi, int fAlign, int nWidth )
{
    return Gia_VerWrite( p, pFileName, Style, Ports, fWrapper, fUsePi, fAlign, nWidth, NULL );
}

/**Function*************************************************************

  Synopsis    [Writes the ports, child instances and cells of one mapped module.]

  Description [The inserted netlist has scalar nets and one output per cell.
  Child ports follow the same PI/PO order as the module declarations.]

***********************************************************************/
static void Gia_VerHieModule( Gia_Ver_t * p, Abc_Ntk_t * pNtk )
{
    Abc_Obj_t * pObj, * pNet, * pTerm;
    int i, k;
    Vec_StrPrintStr( p->vText, "module " );
    Gia_VerIdent( p, Abc_NtkName(pNtk) );
    Gia_VerLine( p, 0, " (" );
    Abc_NtkForEachPi( pNtk, pObj, i )
    {
        if ( !i )
            Vec_StrPrintStr( p->vText, "input " );
        Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanout0(pObj)) );
        if ( i+1 < Abc_NtkPiNum(pNtk) || Abc_NtkPoNum(pNtk) )
            Vec_StrPush( p->vText, ',' );
        Gia_VerEmit( p, 2, 0 );
    }
    Gia_VerFlush( p );
    Abc_NtkForEachPo( pNtk, pObj, i )
    {
        if ( !i )
            Vec_StrPrintStr( p->vText, "output " );
        Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanin0(pObj)) );
        if ( i+1 < Abc_NtkPoNum(pNtk) )
            Vec_StrPush( p->vText, ',' );
        Gia_VerEmit( p, 2, 0 );
    }
    Gia_VerLine( p, 0, ");" );
    Abc_NtkForEachNet( pNtk, pNet, i )
    {
        if ( !Abc_ObjFaninNum(pNet) || Abc_ObjIsPi(Abc_ObjFanin0(pNet)) )
            continue;
        Abc_ObjForEachFanout( pNet, pTerm, k )
            if ( Abc_ObjIsPo(pTerm) )
                break;
        if ( k < Abc_ObjFanoutNum(pNet) )
            continue;
        Gia_VerIdent( p, Abc_ObjName(pNet) );
        Gia_VerDeclare( p, "wire " );
    }
    Gia_VerDeclare( p, NULL );
    Abc_NtkForEachBox( pNtk, pObj, i )
    {
        Gia_VerIdent( p, Abc_NtkName(Abc_ObjModel(pObj)) );
        Gia_VerTab( p );
        Vec_StrPush( p->vText, ' ' );
        Gia_VerIdent( p, Abc_ObjName(pObj) );
        Gia_VerTab( p );
        Vec_StrPrintStr( p->vText, " ( " );
        Abc_ObjForEachFanin( pObj, pTerm, k )
        {
            Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanin0(pTerm)) );
            if ( k+1 < Abc_ObjFaninNum(pObj) || Abc_ObjFanoutNum(pObj) )
                Vec_StrPrintStr( p->vText, ", " );
        }
        Abc_ObjForEachFanout( pObj, pTerm, k )
        {
            Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanout0(pTerm)) );
            if ( k+1 < Abc_ObjFanoutNum(pObj) )
                Vec_StrPrintStr( p->vText, ", " );
        }
        Vec_StrPrintStr( p->vText, " );" );
        Gia_VerEmit( p, 2, 0 );
    }
    Gia_VerFlush( p );
    Abc_NtkForEachNode( pNtk, pObj, i )
    {
        Mio_Gate_t * pGate = (Mio_Gate_t *)pObj->pData;
        if ( Gia_VerIsConst(pGate) )
        {
            Vec_StrPrintStr( p->vText, "assign " );
            Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanout0(pObj)) );
            Gia_VerOperator( p, " = " );
            Vec_StrPrintStr( p->vText, Mio_GateReadTruth(pGate) ? "1'b1;" : "1'b0;" );
            Gia_VerEmit( p, 2, 1 );
            continue;
        }
        Gia_VerIdent( p, Mio_GateReadName(pGate) );
        Gia_VerTab( p );
        Vec_StrPush( p->vText, ' ' );
        Gia_VerIdent( p, Abc_ObjName(pObj) );
        Gia_VerTab( p );
        Vec_StrPrintStr( p->vText, " (" );
        Abc_ObjForEachFanin( pObj, pNet, k )
        {
            Gia_VerPin( p, Mio_GateReadPinName(pGate, k) );
            Gia_VerIdent( p, Abc_ObjName(pNet) );
            Vec_StrPrintStr( p->vText, ")," );
        }
        Gia_VerPin( p, Mio_GateReadOutName(pGate) );
        Gia_VerIdent( p, Abc_ObjName(Abc_ObjFanout0(pObj)) );
        Vec_StrPrintStr( p->vText, ") );" );
        Gia_VerEmit( p, 2, 0 );
    }
    Gia_VerLine( p, 0, "endmodule" );
}

/**Function*************************************************************

  Synopsis    [Writes the reconstructed hierarchy with the same line formatter.]

***********************************************************************/
int Abc_NtkWriteVerilogGia( Abc_Ntk_t * pNtk, char * pFileName, int fAlign, int nWidth )
{
    Gia_Ver_t Man, * p = &Man;
    Abc_Ntk_t * pModel;
    int i, Pass, fOk = 0;
    memset( p, 0, sizeof(Man) );
    p->fAlign = fAlign;
    p->fStrict = nWidth != 0;
    p->nWidth = nWidth ? nWidth : GIA_VER_WIDTH;
    if ( p->nWidth < GIA_VER_WIDTH_MIN || !Abc_NtkIsMappedNetlist(pNtk) )
        return 0;
    p->pNames = Abc_NamStart( 512, 12 );
    Gia_VerKeywords( p );
    p->vText = Vec_StrAlloc( 128 );
    // Check the formatted widths before opening the file.
    for ( Pass = !p->fStrict; Pass < 2; Pass++ )
    {
        if ( Pass && !Gia_VerOpen(p, pFileName) )
            break;
        Gia_VerHieModule( p, pNtk );
        if ( pNtk->pDesign )
        {
            Vec_PtrForEachEntry( Abc_Ntk_t *, pNtk->pDesign->vModules, pModel, i )
            {
                if ( pModel == pNtk )
                    continue;
                if ( p->pFile )
                    fputc( '\n', p->pFile );
                Gia_VerHieModule( p, pModel );
            }
        }
        if ( p->pFile )
            fOk = Gia_VerClose( p, pFileName );
    }
    Gia_VerGridFree( &p->Grid );
    Vec_StrFree( p->vText );
    Abc_NamStop( p->pNames );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Generates a chain of AIGs using the packed interface.]

***********************************************************************/
void Gia_GenSandwich( char ** pFNames, int nFNames, char * pFileName )
{
    Gia_Man_t * pGias[16] = {NULL};
    char * pModules[16] = {NULL};
    FILE * pFile;
    int i;
    if ( nFNames < 1 || nFNames > 16 )
    {
        Abc_Print( -1, "Expected between 1 and 16 AIG files.\n" );
        return;
    }
    for ( i = 0; i < nFNames; i++ )
    {
        pGias[i] = Gia_AigerRead( pFNames[i], 0, 0, 0 );
        if ( pGias[i] == NULL )
        {
            Abc_Print( -1, "Failed to read an AIG from file \"%s\".\n", pFNames[i] );
            goto cleanup;
        }
        if ( Gia_ManRegNum(pGias[i]) || !Gia_ManPiNum(pGias[i]) || !Gia_ManPoNum(pGias[i]) )
        {
            Abc_Print( -1, "Expected a combinational AIG with inputs and outputs in \"%s\".\n", pFNames[i] );
            goto cleanup;
        }
        if ( i && Gia_ManPoNum(pGias[i-1]) < Gia_ManPiNum(pGias[i]) )
        {
            Abc_Print( -1, "AIG in file \"%s\" has fewer outputs than inputs of AIG in file \"%s\".\n", pFNames[i-1], pFNames[i] );
            goto cleanup;
        }
    }
    for ( i = 0; i < nFNames; i++ )
    {
        char * pName = Extra_FileNameGenericAppend( pGias[i]->pSpec, ".v" );
        if ( !Gia_VerWrite(pGias[i], pName, GIA_VER_GATES, 0, 1, 0, 0, 0, pModules+i) )
            goto cleanup;
        printf( "Dumped Verilog file \"%s\"\n", pName );
    }
    pFile = fopen( pFileName, "wb" );
    if ( !pFile )
    {
        Abc_Print( -1, "Cannot open output file \"%s\".\n", pFileName );
        goto cleanup;
    }
    for ( i = 0; i < nFNames; i++ )
        fprintf( pFile, "`include \"%s\"\n", Extra_FileNameGenericAppend(pGias[i]->pSpec, ".v") );
    fprintf( pFile, "\nmodule sandwich ( in, out );\n" );
    fprintf( pFile, "  input  [%3d:0] in;\n", Gia_ManPiNum(pGias[0])-1 );
    fprintf( pFile, "  output [%3d:0] out;\n", Gia_ManPoNum(pGias[nFNames-1])-1 );
    fprintf( pFile, "  wire [%3d:0] tmp0 = in;\n", Gia_ManPiNum(pGias[0])-1 );
    for ( i = 0; i < nFNames; i++ )
    {
        fprintf( pFile, "  wire [%3d:0] tmp%d;  ", Gia_ManPoNum(pGias[i])-1, i+1 );
        fprintf( pFile, "%s_wrapper i%d ( tmp%d, tmp%d );\n", pModules[i], i+1, i, i+1 );
    }
    fprintf( pFile, "  assign out = tmp%d;\nendmodule\n", nFNames );
    fclose( pFile );
    printf( "Dumped hierarchical design into file \"%s\"\n", pFileName );
cleanup:
    for ( i = 0; i < nFNames; i++ )
    {
        Gia_ManStopP( &pGias[i] );
        ABC_FREE( pModules[i] );
    }
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
