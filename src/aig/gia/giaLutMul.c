/**CFile****************************************************************

  FileName    [giaLutMul.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Synthesis and packing of small LUT6_2 multipliers.]

  Author      [Aleksandr Andriasyan]

  Date        [Ver. 1.0. Started - December 21, 2026.]

***********************************************************************/

#include "gia.h"
#include "sat/bsat/satSolver.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                           DECLARATIONS                           ///
////////////////////////////////////////////////////////////////////////

enum { MUL_UNSIGNED, MUL_SIGNED, MUL_SIGNMAG, MUL_FP4_EXACT, MUL_FP4_FIXED };
enum { MUL_MAX_NODES = 64, MUL_MAX_VARS = 12, MUL_MAX_SIGNALS = MUL_MAX_NODES + MUL_MAX_VARS + 1 };

typedef struct Mul_Node_t_ Mul_Node_t;
struct Mul_Node_t_
{
    int      Pins[6];   // One-based x bits, y bits, then nodes in topological order. Zero pads a support.
    int      Bit;       // Product bit to derive, or -1 for an intermediate function.
    word     Truth;     // Seed function for the intermediate node, indexed by Pins.
};

typedef struct Mul_Templ_t_ Mul_Templ_t;
struct Mul_Templ_t_
{
    const char * pMode;
    const char * pModule;
    int          nBits;
    int          nOuts;
    int          fDelay;
    int          Mode;
    int          nNodes;
    const Mul_Node_t * pNodes;
};

typedef struct Mul_Site_t_ Mul_Site_t;
struct Mul_Site_t_
{
    int      Pins[6];
    int      Id;
    int      fDual;
    word     Init;
};

////////////////////////////////////////////////////////////////////////
///                         BASIC PROCEDURES                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Computes the exact product. E2M1 outputs have two fractional bits.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Product( const Mul_Templ_t * p, int Row )
{
    static const int Twice[8] = { 0, 1, 2, 3, 4, 6, 8, 12 };
    int M = 1 << (p->nBits - 1), a = Row & (2*M - 1), b = Row >> p->nBits;
    int Sign = ((a ^ b) & M) != 0, x = a & (M - 1), y = b & (M - 1);
    int Magn;
    if ( p->Mode == MUL_UNSIGNED )
        return a * b;
    if ( p->Mode == MUL_SIGNED )
        return ((x - (a & M)) * (y - (b & M))) & (4*M*M - 1);
    if ( p->Mode == MUL_SIGNMAG )
        return (Sign << (2*p->nBits - 2)) | (x * y);
    Magn = Twice[x] * Twice[y];
    if ( p->Mode == MUL_FP4_EXACT )
        return (Sign << 8) | Magn;
    return (Sign ? -Magn : Magn) & 511;
}

/**Function*************************************************************

  Synopsis    [Computes the address at a logical or physical LUT.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Address( const int * pPins, const int * pValues )
{
    int k, Addr = 0;
    for ( k = 0; k < 6 && pPins[k]; k++ )
        Addr |= pValues[pPins[k]] << k;
    return Addr;
}

/**Function*************************************************************

  Synopsis    [Derives product LUTs on reachable rows of the selected intermediate functions.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Derive( const Mul_Templ_t * p, word * pTruth )
{
    word Care[MUL_MAX_NODES] = { 0 };
    int nVars = 2*p->nBits, Values[MUL_MAX_SIGNALS], r, i;
    for ( r = 0; r < (1 << nVars); r++ )
    {
        int Product = Mul_Product( p, r );
        for ( i = 0; i < nVars; i++ )
            Values[1+i] = (r >> i) & 1;
        for ( i = 0; i < p->nNodes; i++ )
        {
            const Mul_Node_t * pNode = p->pNodes + i;
            int Addr = Mul_Address( pNode->Pins, Values );
            word Mask = (word)1 << Addr;
            if ( pNode->Bit >= 0 )
            {
                int Value = (Product >> pNode->Bit) & 1;
                if ( (Care[i] & Mask) && Value != !!(pTruth[i] & Mask) )
                    return 0;
                Care[i] |= Mask;
                if ( Value )
                    pTruth[i] |= Mask;
            }
            Values[1+nVars+i] = !!(pTruth[i] & Mask);
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Synthesizes first-level functions jointly for fixed decoder supports.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Solve( const Mul_Templ_t * p, word * pTruth, int nConfLimit, int fVerbose )
{
    // Each pair of rows with a different target bit must differ on some
    // decoder pin. A pin is a primary input, a known earlier product bit,
    // or a free encoder. Cache the XOR for each pair of encoder addresses.
    sat_solver * pSat = sat_solver_new();
    Vec_Int_t * vClauses = Vec_IntAlloc( 1024 );
    int * pDiff = ABC_CALLOC( int, p->nNodes * 64 * 64 );
    int nVars = 2*p->nBits, nRows = 1 << nVars, Status = l_False;
    int Base[MUL_MAX_NODES], Size[MUL_MAX_NODES], Products[256];
    int Rows[256][MUL_MAX_SIGNALS], i, k, r, s, n;
    assert( nVars == 8 );
    sat_solver_setnvars( pSat, 1 );
    for ( r = 0; r < nRows; r++ )
    {
        Products[r] = Mul_Product( p, r );
        for ( i = 0; i < nVars; i++ )
            Rows[r][1+i] = (r >> i) & 1;
    }
    for ( i = 0; i < p->nNodes; i++ )
    {
        const Mul_Node_t * pNode = p->pNodes + i;
        if ( pNode->Bit >= 0 )
        {
            for ( r = 0; r < nRows; r++ )
                Rows[r][1+nVars+i] = (Products[r] >> pNode->Bit) & 1;
            continue;
        }
        for ( k = 0; k < 6 && pNode->Pins[k]; k++ )
            assert( pNode->Pins[k] <= nVars );
        Base[i] = sat_solver_nvars( pSat );
        Size[i] = 1 << k;
        sat_solver_setnvars( pSat, Base[i] + Size[i] );
        // Complementing an encoder can always be absorbed into its decoders.
        sat_solver_add_const( pSat, Base[i], 1 );
        for ( r = 0; r < nRows; r++ )
            Rows[r][1+nVars+i] = Mul_Address( pNode->Pins, Rows[r] );
    }
    for ( i = 0; i < p->nNodes; i++ )
    {
        const Mul_Node_t * pNode = p->pNodes + i;
        if ( pNode->Bit < 0 )
            continue;
        for ( r = 0; r < nRows; r++ )
        for ( s = 0; s < r; s++ )
        {
            int Lits[6], fKnown = 0;
            if ( Rows[r][1+nVars+i] == Rows[s][1+nVars+i] )
                continue;
            n = 0;
            for ( k = 0; k < 6 && pNode->Pins[k]; k++ )
            {
                int Pin = pNode->Pins[k], j = Pin - nVars - 1;
                int a = Rows[r][Pin], b = Rows[s][Pin], * pVar;
                if ( a == b )
                    continue;
                if ( j < 0 || p->pNodes[j].Bit >= 0 )
                {
                    fKnown = 1;
                    break;
                }
                pVar = pDiff + 4096*j + 64*Abc_MinInt(a,b) + Abc_MaxInt(a,b);
                if ( *pVar == 0 )
                {
                    *pVar = sat_solver_addvar( pSat );
                    sat_solver_add_xor( pSat, *pVar, Base[j]+a, Base[j]+b, 0 );
                }
                Lits[n++] = Abc_Var2Lit( *pVar, 0 );
            }
            if ( fKnown )
                continue;
            if ( !n )
                goto cleanup;
            Vec_IntPush( vClauses, n );
            for ( k = 0; k < n; k++ )
                Vec_IntPush( vClauses, Lits[k] );
        }
    }
    for ( i = 0; i < Vec_IntSize(vClauses); i += n )
    {
        int * pLits;
        n = Vec_IntEntry( vClauses, i++ );
        pLits = Vec_IntArray(vClauses) + i;
        if ( !sat_solver_addclause(pSat, pLits, pLits+n) )
            goto cleanup;
    }
    Status = sat_solver_solve( pSat, NULL, NULL, nConfLimit, 0, 0, 0 );
    if ( Status == l_True )
        for ( i = 0; i < p->nNodes; i++ )
            if ( p->pNodes[i].Bit < 0 )
            {
                pTruth[i] = 0;
                for ( k = 0; k < Size[i]; k++ )
                    if ( sat_solver_var_value(pSat, Base[i]+k) )
                        pTruth[i] |= (word)1 << k;
            }
cleanup:
    if ( fVerbose )
        Abc_Print( 1, "SAT variables = %d  clauses = %d  conflicts = %d\n", sat_solver_nvars(pSat), sat_solver_nclauses(pSat), sat_solver_nconflicts(pSat) );
    sat_solver_delete( pSat );
    Vec_IntFree( vClauses );
    ABC_FREE( pDiff );
    return Status;
}

/**Function*************************************************************

  Synopsis    [Merges two independent supports if they fit on the five shared inputs.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Merge( const Mul_Node_t * pNode, int Id, int * pPins )
{
    int i, j, n = 0;
    for ( i = 0; i < 12; i++ )
    {
        int Pin = pNode[i/6].Pins[i%6];
        if ( !Pin )
            continue;
        if ( Pin == Id )
            return 0;
        for ( j = 0; j < n; j++ )
            if ( pPins[j] == Pin )
                break;
        if ( j == n )
        {
            if ( n == 5 )
                return 0;
            pPins[n++] = Pin;
        }
    }
    while ( n < 6 )
        pPins[n++] = 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Expands a truth table into the shared pin order of a LUT6_2.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static word Mul_Expand( const int * pPins, const int * pShared, word Truth )
{
    int Values[MUL_MAX_SIGNALS] = { 0 }, r, k;
    word Result = 0;
    for ( r = 0; r < 32; r++ )
    {
        for ( k = 0; k < 5 && pShared[k]; k++ )
            Values[pShared[k]] = (r >> k) & 1;
        if ( (Truth >> Mul_Address(pPins, Values)) & 1 )
            Result |= (word)1 << r;
    }
    return Result;
}

/**Function*************************************************************

  Synopsis    [Minimizes sites for adjacent pairs in the template order.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Pack( const Mul_Templ_t * p, word * pTruth, int fPack, Mul_Site_t * pSites )
{
    int Costs[MUL_MAX_NODES+1] = { 0 }, Pairs[MUL_MAX_NODES] = { 0 };
    int Pins[6], i, nSites = 0, First = 2*p->nBits + 1;
    for ( i = p->nNodes-1; i >= 0; i-- )
    {
        Costs[i] = Costs[i+1] + 1;
        if ( fPack && i+1 < p->nNodes && Costs[i+2] < Costs[i+1] && Mul_Merge(p->pNodes+i, First+i, Pins) )
        {
            Pairs[i] = 1;
            Costs[i] = Costs[i+2] + 1;
        }
    }
    for ( i = 0; i < p->nNodes; i += 1 + Pairs[i] )
    {
        Mul_Site_t * pSite = pSites + nSites++;
        pSite->Id = First + i;
        pSite->fDual = Pairs[i];
        if ( Pairs[i] )
        {
            // I5 is tied high. O6 uses the upper half and O5 the lower half.
            Mul_Merge( p->pNodes+i, First+i, pSite->Pins );
            pSite->Init  = Mul_Expand( p->pNodes[i].Pins, pSite->Pins, pTruth[i] ) << 32;
            pSite->Init |= Mul_Expand( p->pNodes[i+1].Pins, pSite->Pins, pTruth[i+1] );
        }
        else
        {
            memcpy( pSite->Pins, p->pNodes[i].Pins, sizeof(pSite->Pins) );
            pSite->Init = pTruth[i];
        }
    }
    return nSites;
}

/**Function*************************************************************

  Synopsis    [Verifies the packed primitive network on every input before opening the file.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Verify( const Mul_Templ_t * p, Mul_Site_t * pSites, int nSites, int * pOuts )
{
    int nVars = 2*p->nBits, Values[MUL_MAX_SIGNALS], i, r;
    for ( i = 0; i < p->nNodes; i++ )
        if ( p->pNodes[i].Bit >= 0 )
            pOuts[p->pNodes[i].Bit] = 1+nVars+i;
    for ( i = 0; i < p->nOuts; i++ )
        if ( !pOuts[i] )
            return 0;
    for ( r = 0; r < (1 << nVars); r++ )
    {
        int Result = 0;
        for ( i = 0; i < nVars; i++ )
            Values[1+i] = (r >> i) & 1;
        for ( i = 0; i < nSites; i++ )
        {
            Mul_Site_t * pSite = pSites + i;
            int Addr = Mul_Address( pSite->Pins, Values );
            if ( pSite->fDual )
            {
                Values[pSite->Id+1] = (int)((pSite->Init >> Addr) & 1);
                Addr |= 32;
            }
            Values[pSite->Id] = (int)((pSite->Init >> Addr) & 1);
        }
        for ( i = 0; i < p->nOuts; i++ )
            Result |= Values[pOuts[i]] << i;
        if ( Result != Mul_Product(p, r) )
            return 0;
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Writes a structural Verilog module and measures LUT depth.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Mul_Write( const Mul_Templ_t * p, Mul_Site_t * pSites, int nSites, int * pOuts, const char * pFileName, int fVerbose )
{
    int Levels[MUL_MAX_SIGNALS] = { 0 }, i, k, Depth = 0, n = p->nBits, Error;
    FILE * pFile = fopen( pFileName, "w" );
    if ( !pFile )
        return 0;
    fprintf( pFile, "module %s(input [%d:0] x,y, output [%d:0] p);\n", p->pModule, n-1, p->nOuts-1 );
    for ( i = 0; i < p->nNodes; i++ )
        fprintf( pFile, "wire w%d;\n", 2*n+1+i );
    for ( i = 0; i < nSites; i++ )
    {
        Mul_Site_t * pSite = pSites + i;
        int Level = 0;
        fprintf( pFile, "%s #(.INIT(64'h%08x%08x)) u%d (", pSite->fDual ? "LUT6_2" : "LUT6",
            (unsigned)(pSite->Init >> 32), (unsigned)pSite->Init, i );
        for ( k = 0; k < 6; k++ )
        {
            int Pin = pSite->Pins[k];
            Level = Abc_MaxInt( Level, Levels[Pin] );
            fprintf( pFile, ".I%d(", k );
            if ( !Pin )
                fprintf( pFile, "1'b%d", pSite->fDual && k == 5 );
            else if ( Pin <= 2*n )
                fprintf( pFile, "%c[%d]", Pin <= n ? 'x' : 'y', (Pin-1) % n );
            else
                fprintf( pFile, "w%d", Pin );
            fprintf( pFile, "), " );
        }
        Levels[pSite->Id] = Level + 1;
        if ( pSite->fDual )
        {
            Levels[pSite->Id+1] = Level + 1;
            fprintf( pFile, ".O6(w%d), .O5(w%d));\n", pSite->Id, pSite->Id+1 );
        }
        else
            fprintf( pFile, ".O(w%d));\n", pSite->Id );
    }
    for ( i = 0; i < p->nOuts; i++ )
    {
        Depth = Abc_MaxInt( Depth, Levels[pOuts[i]] );
        fprintf( pFile, "assign p[%d] = w%d;\n", i, pOuts[i] );
    }
    fprintf( pFile, "endmodule\n" );
    Error = ferror( pFile );
    if ( fclose(pFile) || Error )
        return 0;
    if ( fVerbose )
        Abc_Print( 1, "%s: %d sites (%d dual)  depth = %d  verified %d assignments\n",
            p->pModule, nSites, p->nNodes - nSites, Depth, 1 << (2*n) );
    return 1;
}

////////////////////////////////////////////////////////////////////////
///                           TEMPLATES                              ///
////////////////////////////////////////////////////////////////////////

// The decompositions below specify logical supports, not physical INITs.
// Intermediate tables use little-endian pin order. Product bits are derived
// from arithmetic on every invocation. See Mul_Pack for dual-output binding.

static const Mul_Node_t s_mul4_6[] = {
    { {  1,  5,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  5,  6,  0,  0 },  1, 0 },
    { {  2,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  6,  7,  9,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  6,  7,  9,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  5,  8, 13,  0 },  3, 0 },
    { {  1,  4,  5,  8, 13,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  5,  7, 15,  0 },  2, 0 },
    { {  1,  3,  5,  7, 15,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  6, 19, 17, 11,  0 },  4, 0 },
    { {  4,  6, 19, 17, 11,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { { 14,  4,  7,  3,  8, 21 },  5, 0 },
    { { 19, 14, 21, 22, 12,  0 },  6, 0 },
    { { 19, 14, 21, 22, 12,  0 },  7, 0 },
};
static const Mul_Node_t s_mul5_9[] = {
    { {  1,  6,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  6,  7,  0,  0 },  1, 0 },
    { {  5,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  2,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  2, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  6,  7,  8 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  6,  9, 19,  0 },  3, 0 },
    { {  1,  4,  6,  9, 19,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  6,  8, 21,  0 },  2, 0 },
    { {  1,  3,  6,  8, 21,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  7, 25, 23, 17,  0 }, -1, ABC_CONST(0x0000000038878678) },
    { {  4,  7, 25, 23, 17,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { {  1,  5,  6, 10, 26,  0 },  4, 0 },
    { {  1,  5,  6, 10, 26,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { { 20,  4,  8,  3,  9, 27 }, -1, ABC_CONST(0x6015840495406040) },
    { {  5,  7, 30, 29, 18,  0 },  5, 0 },
    { {  5,  7, 30, 29, 18,  0 }, -1, ABC_CONST(0x000000007ff8f880) },
    { {  4,  9, 30, 20, 25, 27 }, -1, ABC_CONST(0x6006688680000688) },
    { {  4,  9, 30, 25, 27,  0 }, -1, ABC_CONST(0x0000000088088800) },
    { { 30, 29,  5,  7,  2, 10 }, -1, ABC_CONST(0x8000000000000000) },
    { { 33, 32, 35, 13, 14,  0 },  6, 0 },
    { { 33, 32, 35, 13, 14,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { { 33, 32, 35, 13, 14,  0 }, -1, ABC_CONST(0x0000000038000000) },
    { { 34, 37, 38, 15, 16,  0 },  7, 0 },
    { { 34, 37, 38, 15, 16,  0 }, -1, ABC_CONST(0x00000000071e1e10) },
    { { 34, 37, 38, 15, 16,  0 }, -1, ABC_CONST(0x0000000028000000) },
    { {  5, 10, 40, 41,  0,  0 },  8, 0 },
    { {  5, 10, 40, 41,  0,  0 },  9, 0 },
};
static const Mul_Node_t s_mul6_12[] = {
    { {  1,  7,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  7,  8,  0,  0 },  1, 0 },
    { {  5,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  6,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  6, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  6, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  2, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  2, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  7,  8,  9 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  7, 10, 27,  0 },  3, 0 },
    { {  1,  4,  7, 10, 27,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  7,  9, 29,  0 },  2, 0 },
    { {  1,  3,  7,  9, 29,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  8, 33, 31, 25,  0 }, -1, ABC_CONST(0x0000000038878678) },
    { {  4,  8, 33, 31, 25,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { {  1,  5,  7, 11, 34,  0 },  4, 0 },
    { {  1,  5,  7, 11, 34,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { { 28,  4,  9,  3, 10, 35 }, -1, ABC_CONST(0x6015840495406040) },
    { {  5,  8, 38, 37, 26,  0 }, -1, ABC_CONST(0x0000000078878778) },
    { {  5,  8, 38, 37, 26,  0 }, -1, ABC_CONST(0x000000007ff8f880) },
    { {  4, 10, 38, 28, 33, 35 }, -1, ABC_CONST(0x6006688680000688) },
    { {  4, 10, 38, 33, 35,  0 }, -1, ABC_CONST(0x0000000088088800) },
    { { 38, 37,  5,  8,  2, 11 }, -1, ABC_CONST(0x8000000000000000) },
    { { 41, 40, 43, 15, 16,  0 }, -1, ABC_CONST(0x0000000026191926) },
    { { 41, 40, 43, 15, 16,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { {  1,  6,  7, 12, 39,  0 },  5, 0 },
    { {  1,  6,  7, 12, 39,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { { 41, 40, 43, 15, 16,  0 }, -1, ABC_CONST(0x0000000038000000) },
    { { 42, 45, 48, 17, 18,  0 }, -1, ABC_CONST(0x0000000026191906) },
    { { 42, 45, 48, 17, 18,  0 }, -1, ABC_CONST(0x00000000071e1e10) },
    { { 42, 45, 48, 17, 18,  0 }, -1, ABC_CONST(0x0000000028000000) },
    { { 44, 47,  6,  8,  2, 12 },  6, 0 },
    { { 44, 47,  6,  8,  2, 12 }, -1, ABC_CONST(0x7eeee888e080e080) },
    { { 44, 47,  6,  8,  2, 12 }, -1, ABC_CONST(0x8000000000000000) },
    { {  5, 11, 50, 51,  0,  0 }, -1, ABC_CONST(0x0000000000000868) },
    { {  5, 11, 50, 51,  0,  0 }, -1, ABC_CONST(0x0000000000000880) },
    { { 49, 53, 54, 19, 20,  0 },  7, 0 },
    { { 49, 53, 54, 19, 20,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { { 49, 53, 54, 19, 20,  0 }, -1, ABC_CONST(0x0000000038202000) },
    { { 55, 58, 59, 21, 22,  0 },  8, 0 },
    { { 55, 58, 59, 21, 22,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { { 55, 58, 59, 21, 22,  0 }, -1, ABC_CONST(0x0000000038202000) },
    { { 56, 61, 62, 23, 24,  0 },  9, 0 },
    { { 56, 61, 62, 23, 24,  0 }, -1, ABC_CONST(0x00000000071e1e10) },
    { { 56, 61, 62, 23, 24,  0 }, -1, ABC_CONST(0x0000000028000000) },
    { {  6, 12, 64, 65,  0,  0 }, 10, 0 },
    { {  6, 12, 64, 65,  0,  0 }, 11, 0 },
};
static const Mul_Node_t s_mul4_signed_5[] = {
    { {  1,  5,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  5,  6,  0,  0 },  1, 0 },
    { {  2,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3,  4,  7,  8,  0,  0 }, -1, ABC_CONST(0x000000000000eac0) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  6,  7,  9,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  6,  7,  9,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  5,  8, 13,  0 },  3, 0 },
    { {  1,  4,  5,  8, 13,  0 }, -1, ABC_CONST(0x000000007fff153f) },
    { {  1,  3,  5,  7, 15,  0 },  2, 0 },
    { {  1,  3,  5,  7, 15,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  6, 19, 17, 11,  0 },  4, 0 },
    { {  4,  6, 19, 17, 11,  0 }, -1, ABC_CONST(0x000000000fc7088f) },
    { {  4,  8, 20, 21, 12,  0 },  6, 0 },
    { {  4,  8, 21, 12,  0,  0 },  7, 0 },
    { { 14,  4,  7,  3,  8, 21 },  5, 0 },
};
static const Mul_Node_t s_mul5_signed_10[] = {
    { {  1,  6,  0,  0,  0,  0 },  0, 0 },
    { {  2,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  3, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  5,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  4, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  1,  2,  3,  6,  7,  8 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  6,  9, 17,  0 },  3, 0 },
    { {  1,  4,  6,  9, 17,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  6,  8, 19,  0 },  2, 0 },
    { {  1,  3,  6,  8, 19,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  7, 23, 21, 12,  0 }, -1, ABC_CONST(0x0000000038878678) },
    { {  4,  7, 23, 21, 12,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { {  1,  5,  6, 10, 24,  0 },  4, 0 },
    { {  1,  5,  6, 10, 24,  0 }, -1, ABC_CONST(0x000000007fff153f) },
    { { 18,  4,  8,  3,  9, 25 }, -1, ABC_CONST(0x6015840495406040) },
    { {  4,  9, 28, 18, 23, 25 }, -1, ABC_CONST(0x6006688680000688) },
    { {  4,  9, 28, 23, 25,  0 }, -1, ABC_CONST(0x0000000088088800) },
    { { 28, 27,  5,  7,  2, 10 },  5, 0 },
    { { 28, 27,  5,  7,  2, 10 }, -1, ABC_CONST(0xe777711170107010) },
    { { 28, 27,  5,  7,  2, 10 }, -1, ABC_CONST(0x08888eee8cec8cec) },
    { { 29, 32, 33, 13, 14,  0 },  6, 0 },
    { { 29, 32, 33, 13, 14,  0 }, -1, ABC_CONST(0x00000000051e1e18) },
    { { 29, 32, 33, 13, 14,  0 }, -1, ABC_CONST(0x0000000038202000) },
    { { 30, 35, 36, 15, 16,  0 },  7, 0 },
    { { 30, 35, 36, 15, 16,  0 }, -1, ABC_CONST(0x00000000051c1c18) },
    { { 35, 36, 15, 16,  0,  0 }, -1, ABC_CONST(0x0000000000004000) },
    { {  5, 10, 38, 39,  0,  0 },  8, 0 },
    { {  5, 10, 38, 39,  0,  0 }, -1, ABC_CONST(0x0000000000000f80) },
    { {  1,  2,  6,  7,  0,  0 },  1, 0 },
    { { 41,  0,  0,  0,  0,  0 },  9, 0 },
};
static const Mul_Node_t s_mul6_signed_13[] = {
    { {  1,  7,  0,  0,  0,  0 },  0, 0 },
    { {  2, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  6,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  3, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  6, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  4, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  6, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  5, 12,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000007) },
    { {  1,  2,  3,  7,  8,  9 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  7, 10, 25,  0 },  3, 0 },
    { {  1,  4,  7, 10, 25,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  7,  9, 27,  0 },  2, 0 },
    { {  1,  3,  7,  9, 27,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  8, 31, 29, 14,  0 }, -1, ABC_CONST(0x0000000038878678) },
    { {  4,  8, 31, 29, 14,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { {  1,  5,  7, 11, 32,  0 },  4, 0 },
    { {  1,  5,  7, 11, 32,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { { 26,  4,  9,  3, 10, 33 }, -1, ABC_CONST(0x6015840495406040) },
    { {  4, 10, 36, 26, 31, 33 }, -1, ABC_CONST(0x6006688680000688) },
    { {  4, 10, 36, 31, 33,  0 }, -1, ABC_CONST(0x0000000088088800) },
    { { 36, 35,  5,  8,  2, 11 }, -1, ABC_CONST(0x6999966692629262) },
    { { 36, 35,  5,  8,  2, 11 }, -1, ABC_CONST(0x7eeee888e080e080) },
    { { 36, 35,  5,  8,  2, 11 }, -1, ABC_CONST(0x8000000000000000) },
    { { 37, 40, 41, 15, 16,  0 }, -1, ABC_CONST(0x0000000026191926) },
    { { 37, 40, 41, 15, 16,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { {  1,  6,  7, 12, 39,  0 },  5, 0 },
    { {  1,  6,  7, 12, 39,  0 }, -1, ABC_CONST(0x000000007fff153f) },
    { { 37, 40, 41, 15, 16,  0 }, -1, ABC_CONST(0x0000000038000000) },
    { { 38, 43, 46, 17, 18,  0 }, -1, ABC_CONST(0x0000000026191906) },
    { { 38, 43, 46, 17, 18,  0 }, -1, ABC_CONST(0x00000000071e1e10) },
    { { 38, 43, 46, 17, 18,  0 }, -1, ABC_CONST(0x0000000028000000) },
    { { 42, 45,  6,  8,  2, 12 },  6, 0 },
    { { 42, 45,  6,  8,  2, 12 }, -1, ABC_CONST(0xe777711170107010) },
    { { 42, 45,  6,  8,  2, 12 }, -1, ABC_CONST(0x08888eee8cec8cec) },
    { {  5, 11, 48, 49,  0,  0 }, -1, ABC_CONST(0x0000000000000868) },
    { {  5, 11, 48, 49,  0,  0 }, -1, ABC_CONST(0x0000000000000880) },
    { { 47, 51, 52, 19, 20,  0 },  7, 0 },
    { { 47, 51, 52, 19, 20,  0 }, -1, ABC_CONST(0x00000000051e1e38) },
    { { 47, 51, 52, 19, 20,  0 }, -1, ABC_CONST(0x0000000038202000) },
    { { 53, 56, 57, 21, 22,  0 },  8, 0 },
    { { 53, 56, 57, 21, 22,  0 }, -1, ABC_CONST(0x00000000051e1e18) },
    { { 53, 56, 57, 21, 22,  0 }, -1, ABC_CONST(0x0000000038202000) },
    { { 54, 59, 60, 23, 24,  0 },  9, 0 },
    { { 54, 59, 60, 23, 24,  0 }, -1, ABC_CONST(0x00000000051c1c18) },
    { { 59, 60, 23, 24,  0,  0 }, -1, ABC_CONST(0x0000000000004000) },
    { {  6, 12, 62, 63,  0,  0 }, 10, 0 },
    { {  6, 12, 62, 63,  0,  0 }, -1, ABC_CONST(0x0000000000000f80) },
    { {  1,  2,  7,  8,  0,  0 },  1, 0 },
    { { 65,  0,  0,  0,  0,  0 }, 11, 0 },
};
static const Mul_Node_t s_mul4_signmag_2[] = {
    { {  1,  5,  0,  0,  0,  0 },  0, 0 },
    { {  4,  8,  0,  0,  0,  0 },  6, 0 },
    { {  1,  2,  5,  6,  0,  0 },  1, 0 },
    { {  1,  2,  5,  6,  7,  0 }, -1, ABC_CONST(0x00000000136c3c80) },
    { {  1,  3,  5,  6,  7,  0 }, -1, ABC_CONST(0x0000000097684362) },
    { {  1,  3,  5,  6,  7,  0 }, -1, ABC_CONST(0x000000006ece1f6e) },
    { {  3,  6, 12, 13, 14,  0 },  2, 0 },
    { {  3,  6, 12, 13, 14,  0 },  3, 0 },
    { {  2,  3,  7, 12, 14,  0 },  4, 0 },
    { {  2,  3,  7, 12, 14,  0 },  5, 0 },
};
static const Mul_Node_t s_mul5_signmag_6[] = {
    { {  1,  6,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  6,  7,  0,  0 },  1, 0 },
    { {  5, 10,  0,  0,  0,  0 },  8, 0 },
    { {  2,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  6,  7,  8 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  7,  8, 11,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  6,  9, 15,  0 },  3, 0 },
    { {  1,  4,  6,  9, 15,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  6,  8, 17,  0 },  2, 0 },
    { {  1,  3,  6,  8, 17,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  7, 21, 19, 14,  0 },  4, 0 },
    { {  4,  7, 21, 19, 14,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { { 16,  4,  8,  3,  9, 23 },  5, 0 },
    { {  4,  9, 24, 16, 21, 23 },  6, 0 },
    { {  4,  9, 24, 21, 23,  0 },  7, 0 },
};
static const Mul_Node_t s_mul6_signmag_9[] = {
    { {  1,  7,  0,  0,  0,  0 },  0, 0 },
    { {  1,  2,  7,  8,  0,  0 },  1, 0 },
    { {  5,  9,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  3, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  5, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  4, 11,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  6, 12,  0,  0,  0,  0 }, 10, 0 },
    { {  2, 10,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  7,  8,  9 }, -1, ABC_CONST(0x54b46ccc38f00000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x00000000c8008000) },
    { {  2,  3,  8,  9, 13,  0 }, -1, ABC_CONST(0x000000005b4c935f) },
    { {  1,  4,  7, 10, 21,  0 },  3, 0 },
    { {  1,  4,  7, 10, 21,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { {  1,  3,  7,  9, 23,  0 },  2, 0 },
    { {  1,  3,  7,  9, 23,  0 }, -1, ABC_CONST(0x000000000000eec0) },
    { {  4,  8, 27, 25, 20,  0 }, -1, ABC_CONST(0x0000000038878678) },
    { {  4,  8, 27, 25, 20,  0 }, -1, ABC_CONST(0x000000003ff8f880) },
    { {  1,  5,  7, 11, 28,  0 },  4, 0 },
    { {  1,  5,  7, 11, 28,  0 }, -1, ABC_CONST(0x00000000eac08000) },
    { { 22,  4,  9,  3, 10, 29 }, -1, ABC_CONST(0x6015840495406040) },
    { {  4, 10, 32, 22, 27, 29 }, -1, ABC_CONST(0x6006688680000688) },
    { {  4, 10, 32, 27, 29,  0 }, -1, ABC_CONST(0x0000000088088800) },
    { { 32, 31,  5,  8,  2, 11 },  5, 0 },
    { { 32, 31,  5,  8,  2, 11 }, -1, ABC_CONST(0x7eeee888e080e080) },
    { { 32, 31,  5,  8,  2, 11 }, -1, ABC_CONST(0x8000000000000000) },
    { { 33, 36, 37, 15, 16,  0 },  6, 0 },
    { { 33, 36, 37, 15, 16,  0 }, -1, ABC_CONST(0x00000000071e1e38) },
    { { 33, 36, 37, 15, 16,  0 }, -1, ABC_CONST(0x0000000038000000) },
    { { 34, 39, 40, 17, 18,  0 },  7, 0 },
    { { 34, 39, 40, 17, 18,  0 }, -1, ABC_CONST(0x00000000071e1e10) },
    { { 34, 39, 40, 17, 18,  0 }, -1, ABC_CONST(0x0000000028000000) },
    { {  5, 11, 42, 43,  0,  0 },  8, 0 },
    { {  5, 11, 42, 43,  0,  0 },  9, 0 },
};
static const Mul_Node_t s_mul4_fp4_exact_2[] = {
    { {  1,  3,  5,  7,  0,  0 },  0, 0 },
    { {  1,  5,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000008) },
    { {  1,  2,  3,  5,  6,  7 },  5, 0 },
    { {  1,  2,  3,  5,  6,  7 },  4, 0 },
    { {  1,  2,  3,  5,  6,  7 },  3, 0 },
    { {  1,  2,  3,  5,  6,  7 },  2, 0 },
    { {  1,  2,  3,  5,  6,  7 },  1, 0 },
    { {  4,  8,  0,  0,  0,  0 },  8, 0 },
    { {  2,  3,  6,  7, 10,  0 },  7, 0 },
    { {  2,  3,  6,  7, 10,  0 },  6, 0 },
};
static const Mul_Node_t s_mul4_fp4_fixed_3[] = {
    { {  1,  2,  3,  5,  7,  0 }, -1, ABC_CONST(0x00000000e688262a) },
    { {  1,  3,  5,  7,  0,  0 },  0, 0 },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0xd8f442d2864e3e00) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0xb027e296065c781a) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x7ebad6ecdeb8e800) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x74baf8e660965600) },
    { {  4,  8, 11, 13, 14,  0 },  3, 0 },
    { {  4,  8, 11, 13, 14,  0 },  8, 0 },
    { { 11, 12, 13, 14, 16,  0 },  4, 0 },
    { { 11, 12, 13, 14, 16,  0 },  5, 0 },
    { { 11, 12, 13,  9, 16,  0 },  7, 0 },
    { { 11, 12, 13,  9, 16,  0 },  6, 0 },
    { { 12, 13, 14, 10, 16,  0 },  1, 0 },
    { { 12, 13, 14, 10, 16,  0 },  2, 0 },
};
static const Mul_Node_t s_mul4_fp4_fixed_2[] = {
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x861a1e6e763efe00) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x9c3c78f2e8c41200) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x962c56b856eaae00) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x4cc83a22e68c3a00) },
    { {  1,  2,  3,  5,  6,  7 }, -1, ABC_CONST(0x367adcec72b0c800) },
    { {  1,  3,  5,  7,  0,  0 },  0, 0 },
    { {  4,  8,  0,  0,  0,  0 }, -1, ABC_CONST(0x0000000000000006) },
    { { 10, 11, 12, 13, 15,  0 },  1, 0 },
    { { 10, 11, 12, 13, 15,  0 },  3, 0 },
    { { 10, 11, 12, 13, 15,  0 },  2, 0 },
    { { 10, 11, 12, 13, 15,  0 },  4, 0 },
    { {  9, 10, 12, 13, 15,  0 },  5, 0 },
    { {  9, 10, 12, 13, 15,  0 },  8, 0 },
    { {  9, 10, 12, 13, 15,  0 },  6, 0 },
    { {  9, 10, 12, 13, 15,  0 },  7, 0 },
};
static const Mul_Templ_t s_MulTempls[] = {
    { "unsigned", "mul4", 4, 8, 0, MUL_UNSIGNED, 16, s_mul4_6 },
    { "unsigned", "mul5", 5, 10, 0, MUL_UNSIGNED, 33, s_mul5_9 },
    { "unsigned", "mul6", 6, 12, 0, MUL_UNSIGNED, 55, s_mul6_12 },
    { "signed", "mul4_signed", 4, 8, 0, MUL_SIGNED, 16, s_mul4_signed_5 },
    { "signed", "mul5_signed", 5, 10, 0, MUL_SIGNED, 33, s_mul5_signed_10 },
    { "signed", "mul6_signed", 6, 12, 0, MUL_SIGNED, 55, s_mul6_signed_13 },
    { "signmag", "mul4_signmag", 4, 7, 0, MUL_SIGNMAG, 10, s_mul4_signmag_2 },
    { "signmag", "mul5_signmag", 5, 9, 0, MUL_SIGNMAG, 16, s_mul5_signmag_6 },
    { "signmag", "mul6_signmag", 6, 11, 0, MUL_SIGNMAG, 33, s_mul6_signmag_9 },
    { "fp4-exact", "mul4_fp4_exact", 4, 9, 0, MUL_FP4_EXACT, 10, s_mul4_fp4_exact_2 },
    { "fp4-fixed", "mul4_fp4_fixed", 4, 9, 0, MUL_FP4_FIXED, 14, s_mul4_fp4_fixed_3 },
    { "fp4-fixed", "mul4_fp4_fixed", 4, 9, 1, MUL_FP4_FIXED, 15, s_mul4_fp4_fixed_2 },
};


////////////////////////////////////////////////////////////////////////
///                       EXTERNAL PROCEDURES                        ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Generates a small multiplier from a decomposition with optional SAT synthesis.]

  Description [Based on work by Aleksandr Andriasyan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Gia_ManLutMul( const char * pMode, int nBits, int fDelay, int fPack, int fSat, int nConfLimit, int fVerbose, const char * pFileName )
{
    Mul_Site_t Sites[MUL_MAX_NODES];
    int Outs[MUL_MAX_VARS] = { 0 }, i, nSites;
    word Truth[MUL_MAX_NODES];
    const Mul_Templ_t * p = NULL;
    for ( i = 0; i < (int)(sizeof(s_MulTempls)/sizeof(s_MulTempls[0])); i++ )
        if ( !strcmp(pMode, s_MulTempls[i].pMode) && nBits == s_MulTempls[i].nBits && fDelay == s_MulTempls[i].fDelay )
        {
            p = s_MulTempls + i;
            break;
        }
    if ( !p || (fSat && (nBits != 4 || p->Mode < MUL_SIGNMAG)) )
    {
        Abc_Print( -1, "Unsupported multiplier, delay or SAT configuration. See lutmul -h.\n" );
        return 1;
    }
    assert( p->nNodes <= MUL_MAX_NODES );
    for ( i = 0; i < p->nNodes; i++ )
        Truth[i] = p->pNodes[i].Truth;
    if ( fSat )
    {
        int Status = Mul_Solve( p, Truth, nConfLimit, fVerbose );
        if ( Status != l_True )
        {
            Abc_Print( -1, "Selected multiplier decomposition is %s.\n", Status == l_False ? "UNSAT" : "undecided (conflict limit)" );
            return 1;
        }
    }
    if ( !Mul_Derive(p, Truth) )
    {
        Abc_Print( -1, "Inconsistent product LUT in multiplier decomposition.\n" );
        return 1;
    }
    nSites = Mul_Pack( p, Truth, fPack, Sites );
    if ( !Mul_Verify(p, Sites, nSites, Outs) )
    {
        Abc_Print( -1, "Multiplier verification failed.\n" );
        return 1;
    }
    if ( !Mul_Write(p, Sites, nSites, Outs, pFileName, fVerbose) )
    {
        Abc_Print( -1, "Cannot write multiplier to \"%s\".\n", pFileName );
        return 1;
    }
    return 0;
}

ABC_NAMESPACE_IMPL_END
