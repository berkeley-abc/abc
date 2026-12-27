/**CFile****************************************************************

  FileName    [snGen.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Expands mini-Verilog and arithmetic blocks into SystemVerilog.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 26, 2026.]

  Revision    [$Id: snGen.c,v 1.00 2026/12/26 00:00:00 alanmi Exp $]

***********************************************************************/
#include "snRead.h"
#include "misc/util/utilNam.h"
#include <ctype.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

#define SN_GEN_MAX_WIDTH 65536
#define SN_GEN_MAX_BLOCK 1024
#define SN_GEN_COLS       120
#define SN_GEN_LINES      100
#define SN_GEN_LABEL       40
#define SN_GEN_EXPR        48

typedef struct Sn_GenBox_t_
{
    char      Label[SN_GEN_LABEL+1];
    char      Expr[SN_GEN_EXPR+1];
    char      Kind;
    Vec_Int_t Inputs;
    int       Level;
    int       X;
    int       Half;
    int       fUsed;
} Sn_GenBox_t;

typedef struct Sn_GenRow_t_
{
    Vec_Int_t Cells;
    int       Width;
    int       Gap;
} Sn_GenRow_t;

typedef struct Sn_GenDecl_t_
{
    char        Kind;
    int         Name;
    int         Width;
    int         fSigned;
    int         fImplicit;
    char *      pRhs;
} Sn_GenDecl_t;

typedef struct Sn_Gen_t_
{
    Abc_Nam_t * pNames;
    sn_vec_t    Decls;
    char *      pModule;
    int         fOutput;
    int         fClock;
} Sn_Gen_t;

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Labels a bus by signedness and width. Scalars need no suffix.]

***********************************************************************/
static void Sn_GenType( char * pType, int Width, int fSigned )
{
    if ( Width == 1 )
        *pType = 0;
    else
        sprintf( pType, ":%c%d", fSigned ? 's' : 'u', Width );
}

/**Function*************************************************************

  Synopsis    [Writes one horizontal line without trailing spaces.]

***********************************************************************/
static void Sn_GenLine( Vec_Str_t * v, char * pLine, int W )
{
    assert( W <= SN_GEN_COLS );
    while ( W && pLine[W-1] == ' ' )
        W--;
    pLine[W] = 0;
    Vec_StrAppend( v, pLine );
    Vec_StrPush( v, '\n' );
}

/**Function*************************************************************

  Synopsis    [Centers a short label at a pin.]

***********************************************************************/
static void Sn_GenCenter( char * pLine, int X, const char * pLabel )
{
    int Len = (int)strlen(pLabel);
    assert( X >= Len/2 && X + (Len+1)/2 <= SN_GEN_COLS );
    memcpy( pLine+X-Len/2, pLabel, Len );
}

/**Function*************************************************************

  Synopsis    [Draws bits Hi-1 through Lo of the actual ripple chain.]

  Description [The carry runs from right to left. A named carry connects
               panels. Fit the pin spacing to the widest bit index.]

***********************************************************************/
static void Sn_GenPanel( Vec_Str_t * v, int N, int Lo, int Hi, int Digits )
{
    char Rows[10][SN_GEN_COLS+1], Name[32];
    int i, j, k, X, H = 4 + Digits, Pitch = 2*H+5+Digits;
    int W = 3*H+15 + Pitch*(Hi-Lo-1);
    int Cin = W-6;
    assert( W <= SN_GEN_COLS );
    memset( Rows, ' ', sizeof(Rows) );
    for ( j = 2; j <= 7; j++ )
        Rows[j][0] = Rows[j][W-1] = '|';
    for ( j = 2; j <= 7; j += 5 )
    {
        memset( Rows[j], '-', W );
        Rows[j][0] = Rows[j][W-1] = '+';
    }
    memcpy( Rows[2]+1, " rca ", 5 );
    if ( Hi == N )
        strcpy( Name, "cout" );
    else
        sprintf( Name, "c%d", Hi );
    Sn_GenCenter( Rows[0], 7, Name );
    Rows[1][7] = '^';
    Rows[2][7] = Rows[5][7] = '+';
    Rows[3][7] = Rows[4][7] = '|';
    Rows[5][8] = Rows[5][9] = '-';
    for ( i = Hi-1, X = 10+H; i >= Lo; i--, X += Pitch )
    {
        sprintf( Name, "s[%d]", i );
        Sn_GenCenter( Rows[0], X, Name );
        Rows[1][X] = '^';
        Rows[2][X] = '+';
        Rows[3][X] = '|';
        for ( j = 4; j <= 6; j += 2 )
        {
            Rows[j][X-H] = Rows[j][X+H] = '+';
            memset( Rows[j]+X-H+1, '-', 2*H-1 );
        }
        Rows[4][X] = '+';
        Rows[5][X-H] = Rows[5][X+H] = '|';
        sprintf( Name, "FA%d", i );
        Sn_GenCenter( Rows[5], X, Name );
        if ( i > Lo )
        {
            sprintf( Name, "c%d", i );
            memset( Rows[5]+X+H+1, '-', Pitch-2*H-1 );
            memcpy( Rows[5]+X+H+3, Name, strlen(Name) );
        }
        else
        {
            memset( Rows[5]+X+H+1, '-', Cin-X-H-1 );
            Rows[5][Cin] = '+';
        }
        Rows[5][X+H+1] = '<';
        for ( k = -1; k <= 1; k += 2 )
        {
            int Pin = X + k*(H-2);
            Rows[6][Pin] = Rows[7][Pin] = '+';
            Rows[8][Pin] = '|';
            sprintf( Name, "%c[%d]", k < 0 ? 'a' : 'b', i );
            Sn_GenCenter( Rows[9], Pin, Name );
        }
    }
    Rows[6][Cin] = Rows[8][Cin] = '|';
    Rows[7][Cin] = '+';
    if ( Lo )
        sprintf( Name, "c%d", Lo );
    else
        strcpy( Name, "cin" );
    Sn_GenCenter( Rows[9], Cin, Name );
    for ( j = 0; j < 10; j++ )
        Sn_GenLine( v, Rows[j], W );
}

/**Function*************************************************************

  Synopsis    [Preserves both ends of a long chain and identifies the gap.]

***********************************************************************/
static void Sn_GenDrawRipple( Vec_Str_t * v, int N )
{
    int Digits = N <= 10 ? 1 : N <= 100 ? 2 : N <= 1000 ? 3 : 4;
    int H = 4 + Digits;
    int Step = 1 + (SN_GEN_COLS - (3*H+15)) / (2*H+5+Digits);
    int Pages = (N + Step-1) / Step, Max = SN_GEN_LINES/11, i;
    for ( i = 0; i < Pages; i++ )
    {
        int Lo, Hi;
        if ( Pages > Max && i == Max/2 )
        {
            int First = (Max-Max/2)*Step, End = (Pages-i)*Step;
            Vec_StrPrintF( v, "    ... FA%d through FA%d omitted (c%d to c%d) ...\n", First, End-1, First, End );
            i = Pages - First/Step;
        }
        else if ( i )
            Vec_StrPush( v, '\n' );
        // Balance small drawings. For large ones, fill the visible panels.
        Lo = Pages <= Max ? (Pages-i-1)*N/Pages : (Pages-i-1)*Step;
        Hi = Pages <= Max ? (Pages-i)*N/Pages : Abc_MinInt(Lo+Step,N);
        Sn_GenPanel( v, N, Lo, Hi, Digits );
    }
}

/**Function*************************************************************

  Synopsis    [Abbreviates the middle of a long label or expression.]

***********************************************************************/
static void Sn_GenShort( char * pDest, const char * pText, int Limit )
{
    int n = (int)strlen(pText), Left = (Limit-3)/2;
    assert( Limit >= 3 );
    if ( n <= Limit )
        strcpy( pDest, pText );
    else
    {
        memcpy( pDest, pText, Left );
        memcpy( pDest+Left, "...", 3 );
        strcpy( pDest+Left+3, pText+n-(Limit-3-Left) );
    }
}

/**Function*************************************************************

  Synopsis    [Shows the elaborated ports in bit-blasting order.]

  Description [Reserve space for both directions. If a port list is too
               wide, keep complete labels at the start and the last port.]

***********************************************************************/
void Sn_GenInterface( FILE * pOut, const sn_design_t * pDesign, sn_module_id_t Top )
{
    const sn_module_t * pModule = sn_design_get_module_const( pDesign, Top );
    char Title[SN_GEN_LABEL+1], Type[16], Name[SN_GEN_LABEL+1];
    int k, Space, Len[2] = {0,0};
    size_t i;
    Sn_GenShort( Title, sn_name_get(&pDesign->names, pModule->name), SN_GEN_LABEL );
    Space = SN_GEN_COLS - (int)strlen(Title) - 4; // ":" and " ->"
    for ( k = 0; k < 2; k++ )
    {
        const sn_vec_t * v = &pModule->type_objects[k ? SN_PO : SN_PI];
        for ( i = 0; i < v->size; i++ )
        {
            sn_obj_id_t Obj = sn_vec_at( sn_obj_id_t, v, i );
            Sn_GenType( Type, sn_obj_width(pModule, Obj), sn_obj_is_signed(pModule, Obj) );
            Len[k] += 1 + (int)strlen(sn_obj_name(pModule, Obj)) + (int)strlen(Type);
        }
    }
    fprintf( pOut, "%s:", Title );
    for ( k = 0; k < 2; k++ )
    {
        const sn_vec_t * v = &pModule->type_objects[k ? SN_PO : SN_PI];
        int Free = Space - Abc_MinInt( (Space+k)/2, Len[!k] );
        int fTrim = Len[k] > Free && v->size > 1;
        char Count[32] = {0};
        int Limit;
        if ( fTrim )
        {
            int n = snprintf( Count, sizeof(Count), " (%zu %s)", v->size, k ? "outputs" : "inputs" );
            // Allow for two abbreviated labels ("...:u65536") and " ...".
            if ( Free >= n + 2*10 + 6 )
                Free -= n;
            else
                Count[0] = 0;
        }
        Limit = Abc_MinInt( fTrim ? (Free-6)/2 : Free-1, SN_GEN_LABEL );
        if ( k )
            fprintf( pOut, " ->" );
        for ( i = 0; i < v->size; i++ )
        {
            sn_obj_id_t Obj = sn_vec_at( sn_obj_id_t, v, i );
            int Last = i+1 == v->size;
            Sn_GenType( Type, sn_obj_width(pModule, Obj), sn_obj_is_signed(pModule, Obj) );
            Sn_GenShort( Name, sn_obj_name(pModule, Obj), Limit-(int)strlen(Type) );
            if ( fTrim && !Last && Free < 6+(int)strlen(Name)+(int)strlen(Type)+Limit )
            {
                fprintf( pOut, " ..." );
                i = v->size-2;
                continue;
            }
            fprintf( pOut, " %s%s", Name, Type );
            Free -= 1 + (int)strlen(Name) + (int)strlen(Type);
        }
        fputs( Count, pOut );
    }
    fprintf( pOut, "\n" );
}

/**Function*************************************************************

  Synopsis    [Retains the type suffix even when shortening an identifier.]

***********************************************************************/
static void Sn_GenLabel( Sn_GenBox_t * b, const char * pName, int Width, int fSigned, char Kind )
{
    char Type[16];
    Sn_GenType( Type, Width, fSigned );
    Sn_GenShort( b->Label, pName, SN_GEN_LABEL-(int)strlen(Type) );
    strcat( b->Label, Type );
    b->Kind = Kind;
}

/**Function*************************************************************

  Synopsis    [Collects named operands and their types for one drawing.]

  Description [Keep selections and literals intact. Scan whole identifiers
               and skip base/digit tokens after an apostrophe. This is for
               presentation only. Slang elaborates the original expression.]

***********************************************************************/
static void Sn_GenOperands( Sn_Gen_t * p, Sn_GenBox_t * Boxes, int * pIndex, int i )
{
    Sn_GenDecl_t * d = &sn_vec_at( Sn_GenDecl_t, &p->Decls, i );
    Sn_GenBox_t * b = Boxes+i;
    Vec_Str_t * v = Vec_StrAlloc( 64 );
    char * pText = d->pRhs;
    if ( b->Kind == 'r' )
        Vec_StrAppend( v, "REG(clk) " );
    while ( *pText )
    {
        char * q = pText++;
        int fName = isalpha((unsigned char)*q) || *q == '_';
        if ( fName || isdigit((unsigned char)*q) || *q == '$' || *q == '\'' )
        {
            int Id;
            while ( isalnum((unsigned char)*pText) || *pText == '_' || *pText == '$' )
                pText++;
            Id = fName ? Abc_NamStrFindLim( p->pNames, q, pText ) : 0;
            if ( Id )
            {
                int j = pIndex[Id];
                Vec_IntPush( &b->Inputs, j );
                Vec_StrAppend( v, Boxes[j].Label );
                continue;
            }
        }
        while ( q < pText )
        {
            Vec_StrPush( v, isspace((unsigned char)*q) ? ' ' : *q );
            q++;
        }
    }
    Vec_StrPush( v, 0 );
    Sn_GenShort( b->Expr, Vec_StrArray(v), SN_GEN_EXPR );
    Vec_StrFree( v );
}

/**Function*************************************************************

  Synopsis    [Groups independent results by distance from the inputs.]

  Description [A feedback dependency uses the old register value. If the
               dependency graph stalls, let the remaining logic read the
               state and place the registers above their next-state logic.]

***********************************************************************/
static int Sn_GenLevels( Sn_GenBox_t * p, int n )
{
    int i, j, k, fState = 0, Top = 0, Left = 0;
    for ( i = 0; i < n; i++ )
    {
        p[i].Level = p[i].Kind == 'i' ? 0 : -1;
        Left += p[i].Level < 0;
        Vec_IntForEachEntry( &p[i].Inputs, j, k )
            p[j].fUsed = 1;
    }
    while ( Left )
    {
        int Prev = Left;
        for ( i = 0; i < n; i++ )
        {
            int Level = 1;
            if ( p[i].Level >= 0 )
                continue;
            Vec_IntForEachEntry( &p[i].Inputs, j, k )
            {
                if ( p[j].Kind == 'r' && (i == j || (fState && p[j].Level < 0)) )
                    continue;
                if ( p[j].Level < 0 )
                    break;
                Level = Abc_MaxInt( Level, p[j].Level+1 );
            }
            if ( k < Vec_IntSize(&p[i].Inputs) )
                continue;
            p[i].Level = Level;
            Top = Abc_MaxInt( Top, Level );
            Left--;
        }
        if ( Prev == Left )
        {
            if ( fState )
                return 0;
            fState = 1;
        }
    }
    for ( i = 0; i < n; i++ )
        if ( p[i].Kind == 'o' && !p[i].fUsed )
            p[i].Level = Top;
    return Top;
}

/**Function*************************************************************

  Synopsis    [Selects the visible ends of a row, reserving room for a gap.]

***********************************************************************/
static void Sn_GenRow( Sn_GenBox_t * p, int n, int Level, Sn_GenRow_t * r )
{
    int i, j, W = 0, Left = 0, Right = 0;
    for ( i = 0; i < n; i++ )
        if ( p[i].Level == Level )
        {
            int Len = (int)strlen(p[i].Label);
            if ( Level )
                Len = Abc_MaxInt( Len, (int)strlen(p[i].Expr) ) + 4;
            p[i].Half = Len/2;
            W += 2*p[i].Half + 3;
            Vec_IntPush( &r->Cells, i );
        }
    if ( W > SN_GEN_COLS-2 )
    {
        int Size = Vec_IntSize(&r->Cells);
        W = 5;
        while ( Left + Right < Size )
        {
            int fLeft = Left <= Right;
            i = Vec_IntEntry( &r->Cells, fLeft ? Left : Size-1-Right );
            if ( W + 2*p[i].Half + 3 > SN_GEN_COLS-2 )
                break;
            W += 2*p[i].Half + 3;
            if ( fLeft ) Left++;
            else Right++;
        }
        Vec_IntWriteEntry( &r->Cells, Left, -1 );
        for ( j = 0; j < Right; j++ )
            Vec_IntWriteEntry( &r->Cells, Left+1+j, Vec_IntEntry(&r->Cells, Size-Right+j) );
        Vec_IntShrink( &r->Cells, Left+Right+1 );
    }
    r->Width = W;
}

/**Function*************************************************************

  Synopsis    [Centers a row. A negative entry represents the omitted middle.]

***********************************************************************/
static void Sn_GenPlace( Sn_GenBox_t * p, Sn_GenRow_t * r, int Width )
{
    int i, j, Count = Vec_IntSize(&r->Cells);
    int Extra = Count ? (Width-2-r->Width)/(2*Count) : 0;
    int X = (Width-r->Width)/2 + 1 - Count*Extra;
    Vec_IntForEachEntry( &r->Cells, i, j )
    {
        if ( i < 0 )
        {
            r->Gap = X + 1 + Extra;
            X += 5 + 2*Extra;
        }
        else
        {
            p[i].X = X + p[i].Half + Extra;
            X += 2*(p[i].Half + Extra) + 3;
            if ( p[i].Level )
                p[i].Half += Extra;
        }
    }
}

/**Function*************************************************************

  Synopsis    [Returns zero if a different net already occupies this track.]

  Description [Taps on the same net may share a horizontal segment.
               Crossing, bypass and feedback nets are identified by name
               in the expressions rather than joined to unrelated pins.]

***********************************************************************/
static int Sn_GenConnect( char Rows[][SN_GEN_COLS+1], int * pOwner, int X, int Y )
{
    int i, Lo = Abc_MinInt(X,Y), Hi = Abc_MaxInt(X,Y);
    for ( i = Lo; i <= Hi; i++ )
        if ( pOwner[i] && pOwner[i] != X )
            return 0;
    Rows[0][Y] = '^';
    Rows[2][X] = '|';
    for ( i = Lo; i <= Hi; i++ )
    {
        pOwner[i] = X;
        Rows[1][i] = i == X || Rows[0][i] == '^' ? '+' : '-';
    }
    if ( X == Y && Rows[1][X-1] == ' ' && Rows[1][X+1] == ' ' )
        Rows[1][X] = '|';
    return 1;
}

/**Function*************************************************************

  Synopsis    [Draws a bottom-up schematic with type labels and named nets.]

  Description [The height bound reserves one line each for the upper edge,
               input names, a possible gap and a note. Do not run a connection
               across a hidden row. The expression retains the net name.]

***********************************************************************/
static void Sn_GenDraw( Vec_Str_t * v, Sn_GenBox_t * p, int n, const char * pModule )
{
    char Rows[8][SN_GEN_COLS+1], Line[SN_GEN_COLS+1], Title[SN_GEN_LABEL+1];
    int i, j, k, m, Top = Sn_GenLevels( p, n );
    int Limit = (SN_GEN_LINES-4)/7, fNamed = 0;
    int W, Skip = Top > Limit ? Top-Limit : 0, Mid = Limit/2;
    Sn_GenRow_t * Levels = ABC_CALLOC( Sn_GenRow_t, Top+1 );
    Sn_GenShort( Title, pModule, SN_GEN_LABEL );
    W = Abc_MaxInt( 19, (int)strlen(Title)+5 );
    for ( k = 0; k <= Top; k++ )
    {
        if ( Skip && k > Mid && k <= Mid+Skip )
            continue;
        Sn_GenRow( p, n, k, Levels+k );
        W = Abc_MaxInt( W, Levels[k].Width+2 );
    }
    for ( k = 0; k <= Top; k++ )
        Sn_GenPlace( p, Levels+k, W );
    if ( !Top )
        goto cleanup;
    memset( Line, '-', W );
    Line[0] = Line[W-1] = '+';
    Line[1] = Line[2+strlen(Title)] = ' ';
    memcpy( Line+2, Title, strlen(Title) );
    Sn_GenLine( v, Line, W );
    for ( k = Top; k > 0; k-- )
    {
        int Owner[SN_GEN_COLS+1] = {0};
        if ( Skip && k == Mid+Skip )
        {
            memset( Line, ' ', W );
            Line[0] = Line[W-1] = '|';
            Sn_GenCenter( Line, W/2, "..." );
            Sn_GenLine( v, Line, W );
            k = Mid;
        }
        memset( Rows, ' ', sizeof(Rows) );
        Vec_IntForEachEntry( &Levels[k].Cells, i, m )
        {
            int X, H, t;
            if ( i < 0 )
            {
                Sn_GenCenter( Rows[1], Levels[k].Gap, "..." );
                continue;
            }
            X = p[i].X;
            H = p[i].Half;
            for ( j = 0; j <= 3; j += 3 )
            {
                Rows[j][X-H] = Rows[j][X+H] = '+';
                memset( Rows[j]+X-H+1, '-', 2*H-1 );
            }
            Rows[1][X-H] = Rows[1][X+H] = '|';
            Rows[2][X-H] = Rows[2][X+H] = '|';
            Sn_GenCenter( Rows[1], X, p[i].Label );
            Sn_GenCenter( Rows[2], X, p[i].Expr );
            Vec_IntForEachEntry( &p[i].Inputs, j, t )
            {
                int Pin = Abc_MaxInt( X-H+1, Abc_MinInt(X+H-1, p[j].X) );
                if ( p[j].X && (p[j].Level != k-1 || !Sn_GenConnect(Rows+4, Owner, p[j].X, Pin)) )
                    fNamed = 1;
            }
        }
        for ( j = 0; j < 7; j++ )
            Rows[j][0] = Rows[j][W-1] = '|';
        if ( k == 1 )
            for ( j = 0; j < W; j++ )
                Rows[6][j] = Rows[6][j] == '|' ? '+' : '-';
        for ( j = 0; j < 7; j++ )
            Sn_GenLine( v, Rows[j], W );
    }
    Vec_IntForEachEntry( &Levels[0].Cells, i, j )
        if ( i < 0 )
            Sn_GenCenter( Rows[7], Levels[0].Gap, "..." );
        else
            Sn_GenCenter( Rows[7], p[i].X, p[i].Label );
    if ( Vec_IntSize(&Levels[0].Cells) )
        Sn_GenLine( v, Rows[7], W );
    if ( fNamed )
        Vec_StrAppend( v, "Note: Some connections are shown by name only.\n" );
cleanup:
    for ( k = 0; k <= Top; k++ )
        Vec_IntErase( &Levels[k].Cells );
    ABC_FREE( Levels );
    for ( i = 0; i < n; i++ )
        Vec_IntErase( &p[i].Inputs );
    ABC_FREE( p );
}

/**Function*************************************************************

  Synopsis    [Keeps the names of wires, registers and ports before import.]

***********************************************************************/
static void Sn_GenDrawModule( Vec_Str_t * v, Sn_Gen_t * p )
{
    int i, n = (int)p->Decls.size;
    Sn_GenBox_t * Boxes = ABC_CALLOC( Sn_GenBox_t, n );
    int * pIndex = ABC_ALLOC( int, Abc_NamObjNumMax(p->pNames) );
    for ( i = 0; i < n; i++ )
    {
        Sn_GenDecl_t * d = &sn_vec_at( Sn_GenDecl_t, &p->Decls, i );
        pIndex[d->Name] = i;
        Sn_GenLabel( Boxes+i, Abc_NamStr(p->pNames, d->Name), d->Width, d->fSigned, d->Kind );
    }
    for ( i = 0; i < n; i++ )
        if ( Boxes[i].Kind != 'i' )
            Sn_GenOperands( p, Boxes, pIndex, i );
    ABC_FREE( pIndex );
    Sn_GenDraw( v, Boxes, n, p->pModule ? p->pModule : "top" );
}

/**Function*************************************************************

  Synopsis    [Shows the public interface of a built-in arithmetic block.]

***********************************************************************/
static void Sn_GenDrawBlock( Vec_Str_t * v, const char * pName, const char * pArch,
                             int A, int B, int fSigned, int fMac, int fSum, int fDot )
{
    char Name[32];
    int n = fSum ? B : fDot ? 2*B : 2+fMac, i;
    int W = fSum || fDot ? (fDot ? 2*A : A) + (B > 1 ? Abc_Base2Log(B) : 0) : A+B+fMac;
    Sn_GenBox_t * Boxes = ABC_CALLOC( Sn_GenBox_t, n+1 );
    for ( i = 0; i < n; i++ )
    {
        if ( fSum || fDot )
            sprintf( Name, "%c%d", fDot && (i & 1) ? 'b' : 'a', fDot ? i/2 : i );
        else
            sprintf( Name, "%c", 'a'+i );
        Sn_GenLabel( Boxes+i, Name, fSum || fDot || !i ? A : i == 1 ? B : A+B, fSigned, 'i' );
        Vec_IntPush( &Boxes[n].Inputs, i );
    }
    Sn_GenLabel( Boxes+n, "z", W, fSigned, 'o' );
    if ( fSum || fDot )
        sprintf( Boxes[n].Expr, "%s(%d,%d)", pName, A, B );
    else
        // Here each label is one of a, b, c with at most a four-digit width.
        snprintf( Boxes[n].Expr, sizeof(Boxes[n].Expr), "%.7s%s%.7s * %.7s%s%.7s", pArch ? pArch : "", pArch ? "  " : "",
                  Boxes[0].Label, Boxes[1].Label, fMac ? " + " : "", fMac ? Boxes[2].Label : "" );
    Sn_GenDraw( v, Boxes, n+1, pName );
}

/**Function*************************************************************

  Synopsis    [Skips whitespace between tokens without joining identifiers.]

***********************************************************************/
static char * Sn_GenSkip( char * p )
{
    while ( isspace((unsigned char)*p) )
        p++;
    return p;
}

/**Function*************************************************************

  Synopsis    [Trims the two ends of an isolated field in place.]

***********************************************************************/
static char * Sn_GenTrim( char * p )
{
    char * pEnd = p + strlen(p);
    while ( pEnd > p && isspace((unsigned char)pEnd[-1]) )
        *--pEnd = 0;
    return Sn_GenSkip( p );
}

/**Function*************************************************************

  Synopsis    [Reads a positive decimal width without wrapping on overflow.]

***********************************************************************/
static int Sn_GenWidth( char ** pp, int Limit )
{
    int Width = 0;
    while ( isdigit((unsigned char)**pp) )
    {
        Width = 10 * Width + **pp - '0';
        (*pp)++;
        if ( Width > Limit )
            return 0;
    }
    *pp = Sn_GenSkip( *pp );
    return Width;
}

/**Function*************************************************************

  Synopsis    [Checks the simple identifiers used in mini-Verilog declarations.]

***********************************************************************/
static int Sn_GenName( const char * p )
{
    if ( !isalpha((unsigned char)*p) && *p != '_' )
        return 0;
    while ( *++p )
        if ( !isalnum((unsigned char)*p) && *p != '_' && *p != '$' )
            return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Records one declaration. Reserve explicit names before naming ports.]

***********************************************************************/
static const char * Sn_GenDecl( Sn_Gen_t * p, char Kind, int Width, int fSigned, int fImplicit, char * pName, char * pRhs )
{
    Sn_GenDecl_t * pDecl;
    int Name = 0, fFound;
    if ( *pName )
    {
        if ( !Sn_GenName(pName) )
            return "expected one signal name without embedded spaces";
        Name = Abc_NamStrFindOrAdd( p->pNames, pName, &fFound );
        if ( fFound )
            return "duplicate signal name";
    }
    else if ( Kind != 'i' && Kind != 'o' )
        return "wires and registers need names";
    pDecl = sn_vec_push( Sn_GenDecl_t, &p->Decls );
    pDecl->Kind = Kind;
    pDecl->Name = Name;
    pDecl->Width = Width;
    pDecl->fSigned = fSigned;
    pDecl->fImplicit = fImplicit;
    pDecl->pRhs = pRhs;
    p->fOutput |= Kind == 'o';
    p->fClock |= Kind == 'r';
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Parses just the declaration. Slang handles the complete expression.]

  Description [ABC consumes apostrophes as command quotes, so # stands for
               an apostrophe in sized constants, fill values, and casts.]

***********************************************************************/
static const char * Sn_GenClause( Sn_Gen_t * p, char * pText )
{
    char Kind, * q, * pNext, * pRhs = strchr( pText, '=' );
    int fSigned, fImplicit, Width = 1;
    if ( pRhs )
    {
        *pRhs++ = 0;
        pRhs = Sn_GenTrim( pRhs );
        if ( !*pRhs )
            return "empty expression";
        if ( strpbrk(pRhs, "`\\\"") || strstr(pRhs, "//") || strstr(pRhs, "/*") )
            return "expected an expression without directives, strings or comments";
        for ( q = pRhs; *q; q++ )
            if ( *q == '#' )
                *q = '\'';
    }
    pText = Sn_GenTrim( pText );
    if ( !*pText )
        return pRhs ? "missing declaration" : NULL;
    Kind = *pText++;
    pText = Sn_GenSkip( pText );
    if ( Kind == 'm' )
    {
        if ( p->pModule || pRhs || !Sn_GenName(pText) )
            return "expected one module name without embedded spaces";
        p->pModule = pText;
        return NULL;
    }
    if ( Kind != 'i' && Kind != 'o' && Kind != 'w' && Kind != 'r' )
        return "expected m, i, o, w or r";
    if ( Kind == 'i' && pRhs )
        return "input cannot have an assignment";
    if ( Kind != 'i' && !pRhs )
        return "missing assignment";
    fSigned = *pText == 's' && isdigit((unsigned char)*Sn_GenSkip(pText+1));
    if ( fSigned )
        pText = Sn_GenSkip( pText+1 );
    fImplicit = !isdigit((unsigned char)*pText);
    if ( !fImplicit )
        Width = Sn_GenWidth( &pText, SN_GEN_MAX_WIDTH );
    if ( !Width )
        return "width must be in 1..65536";
    do
    {
        const char * pError;
        pNext = strchr( pText, ',' );
        if ( pNext )
        {
            *pNext++ = 0;
            pNext = Sn_GenSkip( pNext );
            if ( Kind != 'i' || !*pText || !*pNext )
                return "expected a list of input names";
        }
        pError = Sn_GenDecl( p, Kind, Width, fSigned, fImplicit && Kind != 'i', Sn_GenTrim(pText), pRhs );
        if ( pError )
            return pError;
        pText = pNext;
    }
    while ( pText );
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Names the signals that defaulted to one bit, including auto-named outputs.]

***********************************************************************/
static void Sn_GenReportWidths( Sn_Gen_t * p, FILE * pError )
{
    char Line[SN_GEN_COLS+1] = "@gen: omitted widths default to one bit for ";
    char Name[SN_GEN_LABEL+1];
    int fFirst = 1;
    size_t i;
    for ( i = 0; i < p->Decls.size; i++ )
    {
        Sn_GenDecl_t * d = &sn_vec_at( Sn_GenDecl_t, &p->Decls, i );
        if ( !d->fImplicit )
            continue;
        Sn_GenShort( Name, Abc_NamStr(p->pNames, d->Name), SN_GEN_LABEL );
        if ( strlen(Line) + 2 + strlen(Name) + 5 > SN_GEN_COLS )
        {
            strcat( Line, ", ..." );
            break;
        }
        if ( !fFirst )
            strcat( Line, ", " );
        strcat( Line, Name );
        fFirst = 0;
    }
    if ( !fFirst )
        fprintf( pError, "%s\n", Line );
}

/**Function*************************************************************

  Synopsis    [Adds the common rising-edge clock and assigns unused port names.]

  Description [Outputs get first choice of o, o1, ... before the automatic
               input sequence reaches o. Name IDs survive name-table growth.]

***********************************************************************/
static int Sn_GenComplete( Sn_Gen_t * p, FILE * pError )
{
    Sn_GenDecl_t * pDecl;
    int i, k, fFound;
    size_t j;
    char Name[32];
    if ( !p->fOutput )
    {
        fprintf( pError, "@gen: expected an output assignment. Quote the whole spec, e.g. \"i4a,b;o8z=a*b\".\n" );
        return 0;
    }
    if ( p->fClock )
    {
        int Clock = Abc_NamStrFind( p->pNames, (char *)"clk" );
        if ( !Clock )
            Sn_GenDecl( p, 'i', 1, 0, 0, (char *)"clk", NULL );
        else
            for ( j = 0; j < p->Decls.size; j++ )
            {
                pDecl = &sn_vec_at( Sn_GenDecl_t, &p->Decls, j );
                if ( pDecl->Name == Clock && (pDecl->Kind != 'i' || pDecl->Width != 1 || pDecl->fSigned) )
                {
                    fprintf( pError, "@gen: registers require clk to be an unsigned one-bit input.\n" );
                    return 0;
                }
            }
    }
    for ( i = 0; i < 2; i++ )
    {
        k = 0;
        for ( j = 0; j < p->Decls.size; j++ )
        {
            pDecl = &sn_vec_at( Sn_GenDecl_t, &p->Decls, j );
            if ( pDecl->Name || pDecl->Kind != (i ? 'i' : 'o') )
                continue;
            do
            {
                if ( !i && !k )
                    strcpy( Name, "o" );
                else if ( !i )
                    sprintf( Name, "o%d", k );
                else if ( k < 26 )
                    sprintf( Name, "%c", 'a' + k );
                else
                    sprintf( Name, "a%d", k - 26 );
                k++;
                pDecl->Name = Abc_NamStrFindOrAdd( p->pNames, Name, &fFound );
            }
            while ( fFound );
        }
    }
    Sn_GenReportWidths( p, pError );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Emits the interface, local declarations and simultaneous updates.]

***********************************************************************/
static void Sn_GenEmit( Vec_Str_t * v, Sn_Gen_t * p )
{
    const char * pKinds = "iowr";
    int k, fFirst = 1;
    size_t j;
    Vec_StrAppend( v, "module " );
    Vec_StrAppend( v, p->pModule ? p->pModule : "top" );
    Vec_StrAppend( v, " (\n" );
    for ( k = 0; k < 4; k++ )
    {
        for ( j = 0; j < p->Decls.size; j++ )
        {
            Sn_GenDecl_t * d = &sn_vec_at( Sn_GenDecl_t, &p->Decls, j );
            if ( d->Kind != pKinds[k] )
                continue;
            if ( k < 2 && !fFirst )
                Vec_StrAppend( v, ",\n" );
            fFirst = 0;
            Vec_StrAppend( v, k == 0 ? "    input wire " : k == 1 ? "    output wire " :
                              k == 2 ? "    wire " : "    reg " );
            if ( d->fSigned )
                Vec_StrAppend( v, "signed " );
            if ( d->Width > 1 )
                Vec_StrPrintF( v, "[%d:0] ", d->Width - 1 );
            Vec_StrAppend( v, Abc_NamStr(p->pNames, d->Name) );
            if ( k >= 2 )
                Vec_StrAppend( v, k == 2 ? ";\n" : " = 0;\n" );
        }
        if ( k == 1 )
            Vec_StrAppend( v, "\n);\n" );
    }
    for ( k = 0; k <= p->fClock; k++ )
    {
        if ( k )
            Vec_StrAppend( v, "    always @(posedge clk) begin\n" );
        for ( j = 0; j < p->Decls.size; j++ )
        {
            Sn_GenDecl_t * d = &sn_vec_at( Sn_GenDecl_t, &p->Decls, j );
            if ( !d->pRhs || (d->Kind == 'r') != k )
                continue;
            Vec_StrAppend( v, k ? "        " : "    assign " );
            Vec_StrAppend( v, Abc_NamStr(p->pNames, d->Name) );
            Vec_StrAppend( v, k ? " <= " : " = " );
            Vec_StrAppend( v, d->pRhs );
            Vec_StrAppend( v, ";\n" );
        }
        if ( k )
            Vec_StrAppend( v, "    end\n" );
    }
}

/**Function*************************************************************

  Synopsis    [Parses a sequence of clauses and emits one ANSI module.]

***********************************************************************/
static int Sn_GenModule( Vec_Str_t * v, char * pSpec, FILE * pError, Vec_Str_t * vDraw )
{
    Sn_Gen_t Gen = {0};
    char * pNext;
    const char * pMessage = NULL;
    int i = 0, fOk;
    Gen.pNames = Abc_NamStart( 16, 8 );
    while ( pSpec )
    {
        pNext = strchr( pSpec, ';' );
        if ( pNext )
            *pNext++ = 0;
        i++;
        pMessage = Sn_GenClause( &Gen, pSpec );
        if ( pMessage )
            break;
        pSpec = pNext;
    }
    if ( pMessage )
        fprintf( pError, "@gen: clause %d: %s.\n", i, pMessage );
    fOk = !pMessage && Sn_GenComplete( &Gen, pError );
    if ( fOk )
        Sn_GenEmit( v, &Gen );
    if ( fOk && vDraw )
        Sn_GenDrawModule( vDraw, &Gen );
    Abc_NamStop( Gen.pNames );
    sn_vec_destroy( &Gen.Decls );
    return fOk;
}

/**Function*************************************************************

  Synopsis    [Forms ordinary or Baugh-Wooley partial products.]

  Description [In signed mode complement exactly the products with one sign
               bit. Their total bias is 2^(A+B-1) - 2^(A-1) - 2^(B-1).
               Subtract it at the final width, including the MAC carry bit.]

***********************************************************************/
static int Sn_GenRows( Vec_Str_t * v, int A, int B, int W, int fSigned )
{
    int i;
    for ( i = 0; i < B; i++ )
    {
        Vec_StrPrintF( v, "    wire [%d:0] p%d = (a & {%d{b[%d]}})", A-1, i, A, i );
        if ( fSigned )
            Vec_StrPrintF( v, " ^ %s(%d'b1 << %d)", i == B-1 ? "~" : "", A, A-1 );
        Vec_StrPrintF( v, ";\n    wire [%d:0] r%d = {%d'b0, p%d} << %d;\n", W-1, i, W-A, i, i );
    }
    if ( fSigned )
        Vec_StrPrintF( v, "    wire [%d:0] r%d = (%d'b1 << %d) + (%d'b1 << %d) - (%d'b1 << %d);\n",
                       W-1, B, W, A-1, W, B-1, W, A+B-1 );
    return B + fSigned;
}

/**Function*************************************************************

  Synopsis    [Recodes overlapping triples of b into radix-4 Booth digits.]

  Description [Select 0, a or 2a, complement for a negative digit, and
               collect all the add-one bits in one extra carry-save row.]

***********************************************************************/
static int Sn_GenBooth( Vec_Str_t * v, int A, int B, int W, int fSigned )
{
    int i, n = (B + 2 - fSigned) / 2;
    if ( fSigned )
    {
        Vec_StrPrintF( v, "    wire [%d:0] x = {{%d{a[%d]}}, a};\n", W-1, W-A, A-1 );
        Vec_StrPrintF( v, "    wire [%d:0] y = {{2{b[%d]}}, b, 1'b0};\n", B+2, B-1 );
    }
    else
    {
        Vec_StrPrintF( v, "    wire [%d:0] x = {%d'b0, a};\n", W-1, W-A );
        Vec_StrPrintF( v, "    wire [%d:0] y = {2'b0, b, 1'b0};\n", B+2 );
    }
    for ( i = 0; i < n; i++ )
    {
        Vec_StrPrintF( v, "    wire [2:0] d%d = y[%d:%d];\n", i, 2*i+2, 2*i );
        Vec_StrPrintF( v, "    wire [%d:0] p%d = (d%d[0] ^ d%d[1]) ? x : (d%d[1] ^ d%d[2]) ? (x << 1) : %d'b0;\n",
                       W-1, i, i, i, i, i, W );
        Vec_StrPrintF( v, "    wire [%d:0] r%d = (p%d ^ {%d{d%d[2]}}) << %d;\n", W-1, i, i, W, i, 2*i );
    }
    Vec_StrPrintF( v, "    wire [%d:0] r%d = {", W-1, n );
    if ( W > 2*n-1 )
        Vec_StrPrintF( v, "%d'b0, ", W-(2*n-1) );
    for ( i = n-1; i >= 0; i-- )
        Vec_StrPrintF( v, "d%d[2]%s", i, i ? ", 1'b0, " : "" );
    Vec_StrAppend( v, "};\n" );
    return n + 1;
}

/**Function*************************************************************

  Synopsis    [Reduces three aligned rows to a sum and a shifted carry.]

***********************************************************************/
static void Sn_GenCounter( Vec_Str_t * v, int W, int Id, int a, int b, int c )
{
    Vec_StrPrintF( v, "    wire [%d:0] r%d = r%d ^ r%d ^ r%d;\n", W-1, Id, a, b, c );
    Vec_StrPrintF( v, "    wire [%d:0] r%d = ((r%d & r%d) | ((r%d ^ r%d) & r%d)) << 1;\n",
                   W-1, Id+1, a, b, a, b, c );
}

/**Function*************************************************************

  Synopsis    [Uses a linear carry-save array or parallel Wallace layers.]

  Description [A new layer reads only rows from the previous one. Each
               product ends in one addition at the full product width.]

***********************************************************************/
static void Sn_GenReduce( Vec_Str_t * v, int W, int n, int fArray )
{
    int i, k, Id = n;
    Vec_Int_t * vRows = Vec_IntStartNatural( n );
    int * p = Vec_IntArray( vRows );
    while ( n > 2 )
    {
        int Limit = fArray ? 3 : n;
        for ( i = k = 0; i+2 < Limit; i += 3 )
        {
            Sn_GenCounter( v, W, Id, p[i], p[i+1], p[i+2] );
            p[k++] = Id++;
            p[k++] = Id++;
        }
        while ( i < n )
            p[k++] = p[i++];
        n = k;
    }
    if ( n == 1 )
        Vec_StrPrintF( v, "    assign z = r%d;\n", p[0] );
    else
        Vec_StrPrintF( v, "    assign z = r%d + r%d;\n", p[0], p[1] );
    Vec_IntFree( vRows );
}

/**Function*************************************************************

  Synopsis    [Emits a multiplier with an optional full-width addend.]

  Description [For a structural MAC, c enters the carry-save reduction
               directly so the product needs no separate final adder.]

***********************************************************************/
static void Sn_GenProduct( Vec_Str_t * v, const char * pName, int A, int B, int fSigned, int fMac, const char * pArch )
{
    const char * pSign = fSigned ? "signed " : "";
    int W = A + B + fMac, nRows;
    Vec_StrPrintF( v, "module %s (\n    input wire %s[%d:0] a,\n    input wire %s[%d:0] b,\n",
                   pName, pSign, A-1, pSign, B-1 );
    if ( fMac )
        Vec_StrPrintF( v, "    input wire %s[%d:0] c,\n", pSign, A+B-1 );
    Vec_StrPrintF( v, "    output wire %s[%d:0] z\n);\n", pSign, W-1 );
    if ( !pArch )
    {
        Vec_StrAppend( v, fMac ? "    assign z = a * b + c;\n" : "    assign z = a * b;\n" );
        return;
    }
    Vec_StrPrintF( v, "    // %s partial products and reduction\n", pArch );
    nRows = !strcmp(pArch, "booth") ? Sn_GenBooth(v, A, B, W, fSigned) : Sn_GenRows(v, A, B, W, fSigned);
    if ( fMac )
    {
        if ( fSigned )
            Vec_StrPrintF( v, "    wire [%d:0] r%d = {c[%d], c};\n", W-1, nRows, A+B-1 );
        else
            Vec_StrPrintF( v, "    wire [%d:0] r%d = {1'b0, c};\n", W-1, nRows );
        nRows++;
    }
    Sn_GenReduce( v, W, nRows, !strcmp(pArch, "array") );
}

/**Function*************************************************************

  Synopsis    [Keeps expression depth logarithmic for long sums and dot products.]

  Description [For a sum, widen each input to the result width before adding.
               A negative sign-bit index requests zero extension. In a dot
               product the assignment context supplies the product width.]

***********************************************************************/
static void Sn_GenSum_rec( Vec_Str_t * v, int First, int Count, int fDot, int Extra, int SignBit )
{
    if ( Count == 1 )
    {
        if ( fDot )
            Vec_StrPrintF( v, "a%d * b%d", First, First );
        else if ( !Extra )
            Vec_StrPrintF( v, "a%d", First );
        else if ( SignBit < 0 )
            Vec_StrPrintF( v, "{%d'b0, a%d}", Extra, First );
        else
            Vec_StrPrintF( v, "{{%d{a%d[%d]}}, a%d}", Extra, First, SignBit, First );
        return;
    }
    Vec_StrPush( v, '(' );
    Sn_GenSum_rec( v, First, Count/2, fDot, Extra, SignBit );
    Vec_StrAppend( v, " + " );
    Sn_GenSum_rec( v, First + Count/2, Count - Count/2, fDot, Extra, SignBit );
    Vec_StrPush( v, ')' );
}

/**Function*************************************************************

  Synopsis    [Gives each term the same sign and the sum enough guard bits.]

***********************************************************************/
static void Sn_GenSum( Vec_Str_t * v, const char * pName, int N, int K, int fSigned, int fDot )
{
    int i, Extra = K == 1 ? 0 : Abc_Base2Log(K);
    int W = (fDot ? 2*N : N) + Extra;
    const char * pSign = fSigned ? "signed " : "";
    Vec_StrPrintF( v, "module %s (\n", pName );
    for ( i = 0; i < K; i++ )
    {
        Vec_StrPrintF( v, "    input wire %s[%d:0] a%d,\n", pSign, N-1, i );
        if ( fDot )
            Vec_StrPrintF( v, "    input wire %s[%d:0] b%d,\n", pSign, N-1, i );
    }
    Vec_StrPrintF( v, "    output wire %s[%d:0] z\n);\n    assign z = ", pSign, W-1 );
    Sn_GenSum_rec( v, 0, K, fDot, Extra, fSigned ? N-1 : -1 );
    Vec_StrAppend( v, ";\n" );
}

/**Function*************************************************************

  Synopsis    [Instantiates one full adder per bit, starting at the LSB.]

***********************************************************************/
static void Sn_GenRipple( Vec_Str_t * v, int N )
{
    int i;
    Vec_StrAppend( v, "module fa (input wire a, b, cin, output wire s, cout);\n"
                      "    wire p = a ^ b;\n"
                      "    assign s = p ^ cin;\n"
                      "    assign cout = (a & b) | (p & cin);\n"
                      "endmodule\n\n" );
    Vec_StrPrintF( v, "module rca (input wire [%d:0] a, b, input wire cin,\n"
                      "            output wire [%d:0] s, output wire cout);\n", N-1, N-1 );
    for ( i = 1; i < N; i++ )
        Vec_StrPrintF( v, "    wire c%d;\n", i );
    for ( i = 0; i < N; i++ )
    {
        Vec_StrPrintF( v, "    fa FA%d (a[%d], b[%d], ", i, i, i );
        if ( i )
            Vec_StrPrintF( v, "c%d", i );
        else
            Vec_StrAppend( v, "cin" );
        Vec_StrPrintF( v, ", s[%d], ", i );
        if ( i == N-1 )
            Vec_StrAppend( v, "cout" );
        else
            Vec_StrPrintF( v, "c%d", i+1 );
        Vec_StrAppend( v, ");\n" );
    }
}

/**Function*************************************************************

  Synopsis    [Checks the block name, argument count and optional architecture.]

***********************************************************************/
static int Sn_GenBlock( Vec_Str_t * v, char * pSpec, char * pArgs, const char * pArch, FILE * pError, Vec_Str_t * vDraw )
{
    char Text[128];
    int A, B, fSecond, fSigned, fMul, fMac, fSum, fDot, fAdd, fMux, fRca;
    *pArgs++ = 0;
    pSpec = Sn_GenTrim( pSpec );
    fMul = !strcmp(pSpec, "mul") || !strcmp(pSpec, "smul");
    fMac = !strcmp(pSpec, "mac") || !strcmp(pSpec, "smac");
    fSum = !strcmp(pSpec, "sum") || !strcmp(pSpec, "ssum");
    fDot = !strcmp(pSpec, "dot") || !strcmp(pSpec, "sdot");
    fAdd = !strcmp(pSpec, "add") || !strcmp(pSpec, "sadd");
    fMux = !strcmp(pSpec, "mux");
    fRca = !strcmp(pSpec, "rca");
    fSigned = *pSpec == 's' && strcmp(pSpec, "sum");
    if ( !fMul && !fMac && !fSum && !fDot && !fAdd && !fMux && !fRca && strcmp(pSpec, "popcount") )
    {
        fprintf( pError, "@gen: unknown block '%s'. Try @gen -h.\n", pSpec );
        return 0;
    }
    if ( pArch && !fMul && !fMac )
    {
        fprintf( pError, "@gen: -A %s requires mul, smul, mac or smac.\n", pArch );
        return 0;
    }
    pArgs = Sn_GenSkip( pArgs );
    A = Sn_GenWidth( &pArgs, SN_GEN_MAX_BLOCK );
    fSecond = *pArgs == ',';
    if ( fSecond )
        pArgs = Sn_GenSkip( pArgs+1 );
    B = fSecond ? Sn_GenWidth(&pArgs, SN_GEN_MAX_BLOCK) : A;
    if ( !A || !B || strcmp(pArgs, ")") || (!fMul && fSecond != (fSum || fDot)) )
    {
        fprintf( pError, "@gen: expected %s(%s) with arguments in 1..%d.\n", pSpec,
                 fMul ? "N[,M]" : fSum || fDot ? "N,K" : "N", SN_GEN_MAX_BLOCK );
        return 0;
    }
    if ( vDraw && (fMul || fMac || fSum || fDot) )
        Sn_GenDrawBlock( vDraw, pSpec, pArch, A, B, fSigned, fMac, fSum, fDot );
    if ( fRca )
    {
        Sn_GenRipple( v, A );
        if ( vDraw )
            Sn_GenDrawRipple( vDraw, A );
    }
    else if ( fMul || fMac )
        Sn_GenProduct( v, pSpec, A, B, fSigned, fMac, pArch );
    else if ( fSum || fDot )
        Sn_GenSum( v, pSpec, A, B, fSigned, fDot );
    else
    {
        if ( fAdd )
            sprintf( Text, fSigned ? "msadd;is%da,b;os%dz=a + b" : "madd;i%da,b;o%dz=a + b", A, A+1 );
        else if ( fMux )
            sprintf( Text, "mmux;i%da,b;i1s;o%dz=s ? b : a", A, A );
        else
            sprintf( Text, "mpopcount;i%da;o%dz=$countones(a)", A, Abc_Base2Log(A+1) );
        return Sn_GenModule( v, Text, pError, vDraw );
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Translates one command argument without changing any design.]

  Description [The source comment reproduces the circuit without repeating
               a file name or an output option. Keep it on a single line.]

***********************************************************************/
char * Sn_GenVerilog( const char * pSpec, const char * pArch, FILE * pError, char ** ppSketch )
{
    Vec_Str_t * v, * vDraw;
    char * pCopy, * pText, * pArgs, * pEnd, * pResult = NULL;
    int fOk;
    if ( ppSketch )
        *ppSketch = NULL;
    if ( pArch && !strcmp(pArch, "auto") )
        pArch = NULL;
    if ( pArch && strcmp(pArch, "array") && strcmp(pArch, "wallace") && strcmp(pArch, "booth") )
    {
        fprintf( pError, "@gen: expected -A auto, array, wallace or booth.\n" );
        return NULL;
    }
    if ( strpbrk(pSpec, "\r\n") )
    {
        fprintf( pError, "@gen: put the specification on a single line.\n" );
        return NULL;
    }
    pCopy = Abc_UtilStrsav( (char *)pSpec );
    pText = Sn_GenTrim( pCopy );
    pEnd = pText + strlen(pText);
    while ( pEnd > pText && (pEnd[-1] == ';' || isspace((unsigned char)pEnd[-1])) )
        *--pEnd = 0;
    v = Vec_StrAlloc( 256 );
    vDraw = ppSketch ? Vec_StrAlloc(256) : NULL;
    Vec_StrAppend( v, "// @gen " );
    if ( pArch )
        Vec_StrPrintF( v, "-A %s ", pArch );
    Vec_StrAppend( v, "\"" );
    Vec_StrAppend( v, pText );
    Vec_StrAppend( v, "\"\n`default_nettype none\n" );
    pArgs = strchr( pText, '(' );
    if ( pArgs && !strpbrk(pText, ";=") )
        fOk = Sn_GenBlock( v, pText, pArgs, pArch, pError, vDraw );
    else if ( pArch )
    {
        fprintf( pError, "@gen: -A %s requires mul, smul, mac or smac.\n", pArch );
        fOk = 0;
    }
    else
        fOk = Sn_GenModule( v, pText, pError, vDraw );
    if ( fOk )
    {
        Vec_StrAppend( v, "endmodule\n`default_nettype wire\n" );
        Vec_StrPush( v, 0 );
        pResult = Vec_StrReleaseArray( v );
    }
    if ( vDraw && fOk )
    {
        if ( !Vec_StrSize(vDraw) )
            Vec_StrAppend( vDraw, "@gen: no acyclic schematic available.\n" );
        Vec_StrPush( vDraw, 0 );
        *ppSketch = Vec_StrReleaseArray( vDraw );
    }
    Vec_StrFreeP( &vDraw );
    Vec_StrFree( v );
    ABC_FREE( pCopy );
    return pResult;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
