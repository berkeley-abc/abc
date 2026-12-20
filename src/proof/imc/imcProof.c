/**CFile****************************************************************

  FileName    [imcProof.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Interpolation-based model checking.]

  Synopsis    [McMillan interpolants from resolution and LRAT proofs.]

  Author      [ABC contributors]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - October 23, 2026.]

  Revision    [$Id: imcProof.c,v 1.00 2026/10/23 00:00:00 alanmi Exp $]

***********************************************************************/

// Keep proof positions wide on both Windows and 32-bit POSIX builds.
#ifndef _WIN32
#ifndef _FILE_OFFSET_BITS
#define _FILE_OFFSET_BITS 64
#endif
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200112L
#endif
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE 1
#endif
#ifndef _DARWIN_C_SOURCE
#define _DARWIN_C_SOURCE 1
#endif
#endif

#include "imcInt.h"
#include <limits.h>
#include "misc/mem/mem.h"
#ifdef _WIN32
#include <windows.h>
#include <io.h>
#include <fcntl.h>
#endif

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

typedef struct Imc_Cls_t_ Imc_Cls_t;
struct Imc_Cls_t_
{
    int iInter;            // partial interpolant, a GIA literal
    int nLits;
    int fPartA;            // original clause partition; -1 for derived clauses
    int nHints;            // LRAT antecedents stored after the literals
    int fUsed;             // reachable from the empty clause
    int pLits[0];
};

struct Imc_Prf_t_
{
    Gia_Man_t * pGia;
    Mem_Flex_t * pRootsMem, * pDerivedMem;
    Vec_Int_t * vSteps;     // recorded resolution pivots
    Vec_Ptr_t * vClauses;   // original and derived clauses, indexed by LRAT ID
    Vec_Ptr_t * vPending;   // original clauses awaiting their LIDRUP IDs
    Vec_Int_t * vGlobal;    // SAT variable to interpolant input
    Vec_Int_t * vPartA;     // variables local to A
    Vec_Str_t * vVarSet;    // partition frozen by declaration or first use
    Vec_Int_t * vTrail;     // RUP assignments, including negated target clause
    Vec_Int_t * vSeen;      // marks to clear after resolution
    int fIncremental;
    int fFailed;            // incomplete incremental stream cannot be resumed
    int iConcluded;         // refutation ID from the in-memory tracer
    ABC_INT64_T ProofOffset;
    int * pValues;
    int * pReasons;
    unsigned char * pSeen;
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

// Windows tmpfile() may target a drive root without write permission.
// Delete-on-close keeps the stream private to this solver on both systems.
/**Function*************************************************************

  Synopsis    [Opens a temporary binary proof stream with portable cleanup.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
FILE * Imc_ProofFile( void )
{
#ifdef _WIN32
    char Path[MAX_PATH + 1], Name[MAX_PATH + 1];
    DWORD Length = GetTempPathA( MAX_PATH + 1, Path );
    int Fd;
    FILE * pFile;
    if ( !Length || Length > MAX_PATH || !GetTempFileNameA(Path, "imc", 0, Name) )
        return NULL;
    Fd = _open( Name, _O_RDWR | _O_BINARY | _O_TEMPORARY );
    if ( Fd < 0 )
    {
        DeleteFileA( Name );
        return NULL;
    }
    pFile = _fdopen( Fd, "w+b" );
    if ( pFile == NULL )
        _close( Fd );
    return pFile;
#elif defined(__wasi__)
    return NULL;
#else
    return tmpfile();
#endif
}

/**Function*************************************************************

  Synopsis    [Seeks within a proof stream without narrowing its byte offset.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_ProofSeek( FILE * pFile, ABC_INT64_T Offset, int Origin )
{
#ifdef _WIN32
    return _fseeki64( pFile, Offset, Origin );
#else
    return fseeko( pFile, (off_t)Offset, Origin );
#endif
}

/**Function*************************************************************

  Synopsis    [Returns the full-width position of a proof stream.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
ABC_INT64_T Imc_ProofTell( FILE * pFile )
{
#ifdef _WIN32
    return _ftelli64( pFile );
#else
    return (ABC_INT64_T)ftello( pFile );
#endif
}

/**Function*************************************************************

  Synopsis    [Allocates a proof reader and initializes its interpolation partitions.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
Imc_Prf_t * Imc_PrfStart( Vec_Int_t * vGlobals, int nVars, int fIncremental )
{
    Imc_Prf_t * p = ABC_CALLOC( Imc_Prf_t, 1 );
    int i;
    p->pRootsMem = Mem_FlexStart();
    p->pDerivedMem = Mem_FlexStart();
    p->vSteps = Vec_IntAlloc( 128 );
    p->fIncremental = fIncremental;
    p->pGia = Gia_ManStart( 1000 );
    p->pGia->fAddStrash = 1;
    Gia_ManHashStart( p->pGia );
    for ( i = 0; i < Vec_IntSize(vGlobals); i++ )
        Gia_ManAppendCi( p->pGia );
    p->vClauses = Vec_PtrAlloc( 1000 );
    p->vPending = Vec_PtrAlloc( 16 );
    Vec_PtrPush( p->vClauses, NULL );
    p->vGlobal = Vec_IntInvert( vGlobals, -1 );
    p->vPartA = Vec_IntStart( nVars );
    p->vVarSet = Vec_StrStart( nVars );
    p->vTrail = Vec_IntAlloc( 1000 );
    p->vSeen = Vec_IntAlloc( 1000 );
    return p;
}

/**Function*************************************************************

  Synopsis    [Releases the proof reader, clause arenas, and interpolant network.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Imc_PrfStop( Imc_Prf_t * p )
{
    Mem_FlexStop( p->pRootsMem, 0 );
    Mem_FlexStop( p->pDerivedMem, 0 );
    Vec_IntFree( p->vSteps );
    Vec_PtrFree( p->vClauses );
    Vec_PtrFree( p->vPending );
    Vec_IntFree( p->vGlobal );
    Vec_IntFree( p->vPartA );
    Vec_StrFree( p->vVarSet );
    Vec_IntFree( p->vTrail );
    Vec_IntFree( p->vSeen );
    Gia_ManStopP( &p->pGia );
    ABC_FREE( p->pValues );
    ABC_FREE( p->pReasons );
    ABC_FREE( p->pSeen );
    ABC_FREE( p );
}

/**Function*************************************************************

  Synopsis    [Records a SAT variable's interpolation partition.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Imc_PrfSetVar( Imc_Prf_t * p, int Var, int fPartA )
{
    assert( Var >= 0 );
    Vec_IntFillExtra( p->vPartA, Var + 1, 0 );
    Vec_StrFillExtra( p->vVarSet, Var + 1, 0 );
    assert( !p->fIncremental || !Vec_StrEntry(p->vVarSet, Var) ||
        Vec_IntEntry(p->vPartA, Var) == fPartA );
    Vec_StrWriteEntry( p->vVarSet, Var, 1 );
    Vec_IntWriteEntry( p->vPartA, Var, fPartA );
}

/**Function*************************************************************

  Synopsis    [Checks that the shared-variable interface has not changed.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Imc_PrfAssertGlobals( Imc_Prf_t * p, Vec_Int_t * vGlobals )
{
    int i, Var;
    assert( Gia_ManCiNum(p->pGia) == Vec_IntSize(vGlobals) );
    Vec_IntForEachEntry( vGlobals, Var, i )
        assert( Var >= 0 && Var < Vec_IntSize(p->vGlobal) && Vec_IntEntry(p->vGlobal, Var) == i );
}

/**Function*************************************************************

  Synopsis    [Allocates a clause and its antecedent hints in the appropriate arena.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Imc_Cls_t * Imc_PrfClause( Imc_Prf_t * p, int * pLits, int nLits, int iInter, int fPartA, int * pHints, int nHints )
{
    Imc_Cls_t * pCls = (Imc_Cls_t *)Mem_FlexEntryFetch( fPartA >= 0 ? p->pRootsMem : p->pDerivedMem, sizeof(Imc_Cls_t) + sizeof(int) * (nLits + nHints) );
    pCls->nLits = nLits;
    pCls->iInter = iInter;
    pCls->fPartA = fPartA;
    pCls->nHints = nHints;
    pCls->fUsed = 0;
    if ( nLits )
        memcpy( pCls->pLits, pLits, sizeof(int) * nLits );
    if ( nHints )
        memcpy( pCls->pLits + nLits, pHints, sizeof(int) * nHints );
    return pCls;
}

/**Function*************************************************************

  Synopsis    [Checks a mapped root and computes its label in one pass.]

  Description [The caller has normalized all literals. Shared literals
  contribute to the label, local literals must belong to the side
  declaring the root. Keep the independent event check on insertion.]

  SideEffects [Queues one root for the proof callback.]

  SeeAlso     [Imc_PrfAddRoot]

***********************************************************************/
void Imc_PrfAddMapped( Imc_Prf_t * p, int * pLits, int nLits, int fPartA )
{
    int i, Var, Global, Lit, Label = 0;
    if ( p->fFailed ) return;
    for ( i = 0; i < nLits; i++ )
    {
        Var = Abc_Lit2Var( pLits[i] );
        Global = Var < Vec_IntSize(p->vGlobal) ? Vec_IntEntry(p->vGlobal, Var) : -1;
        if ( Var >= Vec_IntSize(p->vPartA) || Var >= Vec_StrSize(p->vVarSet) ||
             (Global < 0 && Vec_IntEntry(p->vPartA, Var) != fPartA) )
        {
            p->fFailed = 1;
            return;
        }
        Vec_StrWriteEntry( p->vVarSet, Var, 1 );
        if ( Global < 0 || !fPartA ) continue;
        Lit = Gia_Obj2Lit( p->pGia, Gia_ManCi(p->pGia, Global) ) ^ Abc_LitIsCompl(pLits[i]);
        Label = Gia_ManHashOr( p->pGia, Label, Lit );
    }
    Vec_PtrPush( p->vPending, Imc_PrfClause(p, pLits, nLits, Label ^ !fPartA, fPartA, NULL, 0) );
}

/**Function*************************************************************

  Synopsis    [Registers and labels an original clause after validating its partition.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Imc_PrfAddRoot( Imc_Prf_t * p, int * pLits, int nLits, int fPartA )
{
    int i, Var, iGlobal, iInter = fPartA ? 0 : 1;
    if ( p->fFailed )
        return -1;
    if ( p->fIncremental )
        for ( i = 0; i < nLits; i++ )
        {
            Var = Abc_Lit2Var(pLits[i]);
            iGlobal = Var < Vec_IntSize(p->vGlobal) ? Vec_IntEntry(p->vGlobal, Var) : -1;
            // Persistent labels require every local literal of an original
            // clause to belong to that clause's side, including release builds.
            if ( Var >= Vec_IntSize(p->vPartA) ||
                 (iGlobal < 0 && Vec_IntEntry(p->vPartA, Var) != fPartA) )
            {
                p->fFailed = 1;
                return -1;
            }
            Vec_StrFillExtra( p->vVarSet, Var + 1, 0 );
            Vec_StrWriteEntry( p->vVarSet, Var, 1 );
        }
    if ( fPartA )
        for ( i = 0; i < nLits; i++ )
        {
            Var = Abc_Lit2Var(pLits[i]);
            iGlobal = Var < Vec_IntSize(p->vGlobal) ? Vec_IntEntry(p->vGlobal, Var) : -1;
            if ( iGlobal >= 0 )
                iInter = Gia_ManHashOr( p->pGia, iInter, Abc_Var2Lit(Gia_ObjId(p->pGia, Gia_ManCi(p->pGia, iGlobal)), Abc_LitIsCompl(pLits[i])) );
        }
    Vec_PtrPush( p->fIncremental ? p->vPending : p->vClauses, Imc_PrfClause(p, pLits, nLits, iInter, fPartA, NULL, 0) );
    return Vec_PtrSize(p->vClauses) - 1;
}

/**Function*************************************************************

  Synopsis    [Checks A implies I and I contradicts B with a separate solver.]

  Description [This optional check uses the original partitioned clauses
  and the final simplified interpolant, independently of proof replay.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Imc_PrfCheck( Imc_Prf_t * p, Gia_Man_t * pImage, Vec_Int_t * vGlobals, int nVars, int LitA, int LitB, abctime TimeStop )
{
    Imc_Cls_t * pCls;
    int i, Part, Lit, Status;
    for ( Part = 0; Part < 2; Part++ )
    {
        Imc_Sat_t Sat;
        memset( &Sat, 0, sizeof(Imc_Sat_t) );
        Sat.pSat = sat_solver_new();
        Sat.nVars = nVars;
        sat_solver_setnvars( Sat.pSat, nVars );
        sat_solver_set_runtime_limit( Sat.pSat, TimeStop );
        if ( Imc_ManStopActive() ) sat_solver_set_stop_func( Sat.pSat, Imc_ManStopId );
        for ( i = 1; i < Vec_PtrSize(p->vClauses); i++ )
        {
            pCls = (Imc_Cls_t *)Vec_PtrEntry( p->vClauses, i );
            if ( pCls && pCls->fPartA == Part )
                Imc_SatAddClause( &Sat, pCls->pLits, pCls->nLits, 0 );
        }
        Lit = Part ? LitA : LitB;
        Imc_SatAddClause( &Sat, &Lit, 1, 0 );
        Lit = Imc_SatAddGia( &Sat, pImage, vGlobals, 0 ) ^ Part;
        Status = Sat.fUnsat ? l_False : sat_solver_solve(Sat.pSat, &Lit, &Lit + 1, 0, 0, 0, 0);
        sat_solver_delete( Sat.pSat );
        if ( Status != l_False )
        {
            if ( Status == l_True )
                Abc_Print( -1, "IMC: Interpolant check failed for partition %c.\n", Part ? 'A' : 'B' );
            return Status == l_True ? 0 : -1;
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Resets a nonincremental proof reader for another refutation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
void Imc_PrfRestart( Imc_Prf_t * p )
{
    Imc_Cls_t * pCls;
    int i, k, Var, iGlobal, nInputs = Gia_ManCiNum(p->pGia);
    // Incremental clause labels remain valid in the same hashed manager.
    if ( p->fIncremental )
        return;
    Gia_ManStop( p->pGia );
    p->pGia = Gia_ManStart( 1000 );
    p->pGia->fAddStrash = 1;
    Gia_ManHashStart( p->pGia );
    for ( i = 0; i < nInputs; i++ )
        Gia_ManAppendCi( p->pGia );
    for ( i = 1; i < Vec_PtrSize(p->vClauses); i++ )
    {
        pCls = (Imc_Cls_t *)Vec_PtrEntry( p->vClauses, i );
        if ( pCls == NULL || pCls->fPartA < 0 )
            continue;
        pCls->iInter = pCls->fPartA ? 0 : 1;
        if ( !pCls->fPartA )
            continue;
        for ( k = 0; k < pCls->nLits; k++ )
        {
            Var = Abc_Lit2Var(pCls->pLits[k]);
            iGlobal = Var < Vec_IntSize(p->vGlobal) ? Vec_IntEntry(p->vGlobal, Var) : -1;
            if ( iGlobal >= 0 )
                pCls->iInter = Gia_ManHashOr( p->pGia, pCls->iInter, Abc_Var2Lit(Gia_ObjId(p->pGia, Gia_ManCi(p->pGia, iGlobal)), Abc_LitIsCompl(pCls->pLits[k])) );
        }
    }
}

/**Function*************************************************************

  Synopsis    [Interpolates only resolution chains used by the refutation.]

  Description [The record layout is the one used by satProof.c. The two
  low bits of an antecedent indicate an original clause and an A-local
  pivot, respectively. Sorting reachable handles gives topological order
  without recursion, even for very deep resolution proofs.]

  SideEffects [Uses the proof records' scratch labels.]

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Imc_PrfReadSat( Imc_Prf_t * p, sat_solver2 * pSat, abctime TimeStop )
{
    typedef struct Imc_Res_t_ Imc_Res_t;
    struct Imc_Res_t_
    {
        unsigned learnt : 1;
        unsigned mark   : 1;
        unsigned partA  : 1;
        unsigned nEnts  : 29;
        int Id;
        int pEnts[0];
    };
    Vec_Int_t * vUsed = Vec_IntAlloc( 1000 );
    Gia_Man_t * pResult = NULL;
    Imc_Res_t * pNode, * pNext;
    Imc_Cls_t * pCls;
    int i, k, h, Entry, Lit, iInter;
    if ( pSat->hProofLast <= 0 )
        goto finish;
    Vec_IntPush( vUsed, pSat->hProofLast );
    pNode = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, pSat->hProofLast );
    pNode->Id = -1;
    Vec_IntForEachEntry( vUsed, h, i )
    {
        if ( (i & 1023) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        pNode = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, h );
        for ( k = 0; k < (int)pNode->nEnts; k++ )
        {
            Entry = pNode->pEnts[k];
            if ( Entry & 1 )
                continue;
            pNext = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, Entry >> 2 );
            if ( pNext->Id == -1 )
                continue;
            pNext->Id = -1;
            Vec_IntPush( vUsed, Entry >> 2 );
        }
    }
    Vec_IntSort( vUsed, 0 );
    Vec_IntForEachEntry( vUsed, h, i )
    {
        if ( (i & 1023) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        pNode = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, h );
        iInter = -1;
        for ( k = 0; k < (int)pNode->nEnts; k++ )
        {
            Entry = pNode->pEnts[k];
            if ( Entry & 1 )
            {
                if ( (Entry >> 2) <= 0 || (Entry >> 2) >= Vec_PtrSize(p->vClauses) )
                    goto finish;
                pCls = (Imc_Cls_t *)Vec_PtrEntry( p->vClauses, Entry >> 2 );
                if ( pCls == NULL || pCls->iInter < 0 )
                    goto finish;
                Lit = pCls->iInter;
            }
            else
            {
                pNext = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, Entry >> 2 );
                assert( pNext->Id > 0 );
                Lit = pNext->Id - 1;
            }
            iInter = k == 0 ? Lit : (Entry & 2) ? Gia_ManHashOr(p->pGia, iInter, Lit) : Gia_ManHashAnd(p->pGia, iInter, Lit);
        }
        assert( iInter >= 0 );
        pNode->Id = iInter + 1;
    }
    pNode = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, pSat->hProofLast );
    Gia_ManAppendCo( p->pGia, pNode->Id - 1 );
    pResult = Gia_ManCleanup( p->pGia );
finish:
    Vec_IntForEachEntry( vUsed, h, i )
    {
        pNode = (Imc_Res_t *)Vec_SetEntry( pSat->pPrf1, h );
        pNode->Id = 0;
    }
    Vec_IntFree( vUsed );
    return pResult;
}

/**Function*************************************************************

  Synopsis    [Looks up a recorded clause by its proof identifier.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Imc_Cls_t * Imc_PrfLookup( Imc_Prf_t * p, int Id )
{
    return Id > 0 && Id < Vec_PtrSize(p->vClauses) ? (Imc_Cls_t *)Vec_PtrEntry(p->vClauses, Id) : NULL;
}

/**Function*************************************************************

  Synopsis    [Records a variable whose proof-replay marks need clearing.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Imc_PrfMark( Imc_Prf_t * p, int Var )
{
    if ( !p->pSeen[Var] )
    {
        p->pSeen[Var] = 1;
        Vec_IntPush( p->vSeen, Var );
    }
}

/**Function*************************************************************

  Synopsis    [Records a resolution chain from reverse unit propagation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfTrace( Imc_Prf_t * p, Vec_Int_t * vLits, Vec_Int_t * vChain )
{
    Imc_Cls_t * pCls = NULL;
    int i, j, Var, Lit, Id = -1, nUndef, Unit = -1, nAss, fConflict = 0;
    Vec_IntClear( p->vTrail );
    Vec_IntClear( p->vSeen );
    Vec_IntClear( p->vSteps );
    Vec_IntForEachEntry( vLits, Lit, i )
    {
        Var = Abc_Lit2Var(Lit);
        if ( p->pValues[Var] != -1 )
            goto finish;
        p->pValues[Var] = Abc_LitIsCompl(Lit);
        Vec_IntPush( p->vTrail, Var );
    }
    nAss = Vec_IntSize(p->vTrail);
    // LRAT supplies the exact propagation order; no watch-list replay is
    // necessary. Only reasons used by the final conflict are resolved.
    Vec_IntForEachEntry( vChain, Id, i )
    {
        pCls = Imc_PrfLookup( p, Id );
        if ( pCls == NULL )
            goto finish;
        nUndef = 0;
        for ( j = 0; j < pCls->nLits; j++ )
        {
            Lit = pCls->pLits[j];
            Var = Abc_Lit2Var(Lit);
            if ( p->pValues[Var] == -1 )
                Unit = Lit, nUndef++;
            else if ( p->pValues[Var] != Abc_LitIsCompl(Lit) )
                break;
        }
        if ( j < pCls->nLits )
            continue;
        if ( nUndef > 1 )
            goto finish;
        if ( nUndef == 0 )
        {
            fConflict = 1;
            break;
        }
        Var = Abc_Lit2Var(Unit);
        p->pValues[Var] = !Abc_LitIsCompl(Unit);
        p->pReasons[Var] = Id;
        Vec_IntPush( p->vTrail, Var );
    }
    if ( !fConflict )
        goto finish;
    Vec_IntPush( p->vSteps, Id );
    for ( j = 0; j < pCls->nLits; j++ )
        Imc_PrfMark( p, Abc_Lit2Var(pCls->pLits[j]) );
    for ( i = Vec_IntSize(p->vTrail) - 1; i >= nAss; i-- )
    {
        Var = Vec_IntEntry(p->vTrail, i);
        if ( !p->pSeen[Var] )
            continue;
        pCls = Imc_PrfLookup( p, p->pReasons[Var] );
        assert( pCls != NULL );
        Vec_IntPush( p->vSteps, Abc_Var2Lit(Var, p->pValues[Var]) );
        Vec_IntPush( p->vSteps, p->pReasons[Var] );
        p->pSeen[Var] = 0;
        for ( j = 0; j < pCls->nLits; j++ )
            if ( Abc_Lit2Var(pCls->pLits[j]) != Var )
                Imc_PrfMark( p, Abc_Lit2Var(pCls->pLits[j]) );
    }
finish:
    Vec_IntForEachEntry( p->vTrail, Var, i )
        p->pValues[Var] = -1;
    Vec_IntForEachEntry( p->vSeen, Var, i )
        p->pSeen[Var] = 0;
    return fConflict;
}

/**Function*************************************************************

  Synopsis    [Evaluates one interpolation labeling over a recorded resolution chain.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfFold( Imc_Prf_t * p )
{
    int i, Id = Vec_IntEntry(p->vSteps, 0), Pivot, Var, Global, Label;
    int Inter = Imc_PrfLookup(p, Id)->iInter;
    for ( i = 1; i < Vec_IntSize(p->vSteps); i += 2 )
    {
        Pivot = Vec_IntEntry(p->vSteps, i);
        Var = Abc_Lit2Var(Pivot);
        Id = Vec_IntEntry(p->vSteps, i + 1);
        Label = Imc_PrfLookup(p, Id)->iInter;
        Global = Var < Vec_IntSize(p->vGlobal) ? Vec_IntEntry(p->vGlobal, Var) : -1;
        if ( Global < 0 && Vec_IntEntry(p->vPartA, Var) )
            Inter = Gia_ManHashOr( p->pGia, Inter, Label );
        else
            Inter = Gia_ManHashAnd( p->pGia, Inter, Label );
    }
    return Inter;
}

/**Function*************************************************************

  Synopsis    [Replays a clause derivation with the selected interpolation labeling.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfReplay( Imc_Prf_t * p, Vec_Int_t * vLits, Vec_Int_t * vChain )
{
    return Imc_PrfTrace(p, vLits, vChain) ? Imc_PrfFold(p) : -1;
}

// Copy one label cone iteratively, retaining all shared input positions.
// The persistent incremental manager has no COs and is never renumbered.
/**Function*************************************************************

  Synopsis    [Extracts the reachable interpolant cone while preserving its input interface.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Gia_Man_t * Imc_PrfExtract( Gia_Man_t * pGia, int Lit )
{
    Vec_Int_t * vStack = Vec_IntAlloc( 64 );
    Gia_Man_t * pNew = Gia_ManStart( 1000 );
    Gia_Obj_t * pObj;
    int i;
    Gia_ManIncrementTravId( pGia );
    Vec_IntPush( vStack, Abc_Lit2Var(Lit) );
    while ( Vec_IntSize(vStack) )
    {
        pObj = Gia_ManObj( pGia, Vec_IntPop(vStack) );
        if ( Gia_ObjIsTravIdCurrent(pGia, pObj) )
            continue;
        Gia_ObjSetTravIdCurrent( pGia, pObj );
        if ( Gia_ObjIsAnd(pObj) )
        {
            Vec_IntPush( vStack, Gia_ObjFaninId0p(pGia, pObj) );
            Vec_IntPush( vStack, Gia_ObjFaninId1p(pGia, pObj) );
        }
    }
    Gia_ManConst0(pGia)->Value = 0;
    Gia_ManForEachCi( pGia, pObj, i )
        pObj->Value = Gia_ManAppendCi( pNew );
    Gia_ManForEachAnd( pGia, pObj, i )
        if ( Gia_ObjIsTravIdCurrent(pGia, pObj) )
            pObj->Value = Gia_ManAppendAnd( pNew, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj) );
    Gia_ManAppendCo( pNew, Gia_ManObj(pGia, Abc_Lit2Var(Lit))->Value ^ Abc_LitIsCompl(Lit) );
    Vec_IntFree( vStack );
    return pNew;
}

typedef struct Imc_Read_t_ Imc_Read_t;
struct Imc_Read_t_
{
    FILE * pFile;
    ABC_INT64_T Offset;
    int Pos, Size;
    unsigned char * Buffer;
};

/**Function*************************************************************

  Synopsis    [Reads a proof byte through the reader's buffered stream.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfByte( Imc_Read_t * p )
{
    if ( p->Pos == p->Size )
    {
        p->Offset += p->Size;
        p->Pos = 0;
        p->Size = fread( p->Buffer, 1, 65536, p->pFile );
        if ( p->Size == 0 )
            return EOF;
    }
    return p->Buffer[p->Pos++];
}

/**Function*************************************************************

  Synopsis    [Decodes a signed variable-length proof number with range checks.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfReadNum( Imc_Read_t * pRead, int * pNum )
{
    word Value = 0;
    int c, Shift = 0;
    do
    {
        c = Imc_PrfByte( pRead );
        if ( c == EOF || Shift >= 63 )
            return 0;
        Value |= (word)(c & 127) << Shift;
        Shift += 7;
    }
    while ( c & 128 );
    if ( (Value >> 1) > INT_MAX )
        return 0;
    *pNum = (Value & 1) ? -(int)(Value >> 1) : (int)(Value >> 1);
    return 1;
}

// Clause IDs are monotonic but may have small gaps (hidden conclusions).
// Reject corrupt sparse IDs before Id+1 can overflow or allocate gigabytes.
/**Function*************************************************************

  Synopsis    [Rejects nonpositive, overflowing, and excessively sparse clause identifiers.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfValidId( Imc_Prf_t * p, int Id )
{
    int Size = Vec_PtrSize( p->vClauses );
    return Id > 0 && Id < INT_MAX &&
        (word)Id <= (word)Size + Abc_MaxInt( 1024, Size );
}

/**Function*************************************************************

  Synopsis    [Receives incremental resolution chains directly from CaDiCaL.]

  Description [Records the same positive hints as the LIDRUP reader. Deleted
  ancestors are retained for replay of learned clauses.]

  SideEffects [An invalid event disables replay for the rest of this proof.]

  SeeAlso     [Imc_PrfConnect Imc_PrfReadIncremental]

***********************************************************************/
static void Imc_PrfEvent( void * pState, int Kind, int64_t Id, size_t nLits,
    const int * pLits, size_t nHints, const int64_t * pHints )
{
    Imc_Prf_t * p = (Imc_Prf_t *)pState;
    Imc_Cls_t * pCls;
    int i, Lit, nVars = Vec_IntSize(p->vPartA);
    if ( p->fFailed ) return;
    if ( Id <= 0 || Id >= INT_MAX || !Imc_PrfValidId(p, (int)Id) )
        goto invalid;
    if ( Kind == CCADICAL_CONCLUSION )
    {
        if ( p->iConcluded || !Imc_PrfLookup(p, (int)Id) ) goto invalid;
        p->iConcluded = (int)Id;
        return;
    }
    if ( Imc_PrfLookup(p, (int)Id) || nLits > INT_MAX || nHints > INT_MAX ||
         nLits + nHints > (INT_MAX - sizeof(Imc_Cls_t)) / sizeof(int) )
        goto invalid;
    if ( Kind == CCADICAL_ORIGINAL )
    {
        // Each normalized root is registered just before ccadical_add.
        if ( Vec_PtrSize(p->vPending) != 1 ) goto invalid;
        pCls = (Imc_Cls_t *)Vec_PtrPop( p->vPending );
        if ( pCls->nLits != (int)nLits ) goto invalid;
        for ( i = 0; i < pCls->nLits; i++ )
        {
            Lit = pCls->pLits[i];
            if ( pLits[i] != (Abc_Lit2Var(Lit)+1) * (Abc_LitIsCompl(Lit) ? -1 : 1) )
                goto invalid;
        }
    }
    else if ( Kind == CCADICAL_DERIVED || Kind == CCADICAL_ASSUMPTION )
    {
        Vec_IntClear( p->vSteps );
        for ( i = 0; i < (int)nLits; i++ )
        {
            Lit = pLits[i];
            if ( !Lit || Lit < -nVars || Lit > nVars ) goto invalid;
            Vec_IntPush( p->vSteps, Abc_Var2Lit(Abc_AbsInt(Lit)-1, Lit < 0) );
        }
        for ( i = 0; i < (int)nHints; i++ )
        {
            if ( pHints[i] <= 0 || pHints[i] >= Id || !Imc_PrfLookup(p, (int)pHints[i]) )
                goto invalid;
            Vec_IntPush( p->vSteps, (int)pHints[i] );
        }
        pCls = Imc_PrfClause( p, Vec_IntArray(p->vSteps), (int)nLits, -1, -1,
            Vec_IntArray(p->vSteps) + nLits, (int)nHints );
    }
    else
        goto invalid;
    Vec_PtrFillExtra( p->vClauses, (int)Id + 1, NULL );
    Vec_PtrWriteEntry( p->vClauses, (int)Id, pCls );
    return;
invalid:
    p->fFailed = 1;
    Abc_Print( -1, "IMC: Unsupported proof event %d at clause %lld.\n", Kind, (long long)Id );
}

/**Function*************************************************************

  Synopsis    [Retires a probe or spurious model without building an image.]

  Description [The next assumption proof can refer to learned clauses
  derived during this probe. Keep their antecedents and labels.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Imc_PrfEndProbe( Imc_Prf_t * p, int fUnsat )
{
    if ( p->fFailed || (p->iConcluded != 0) != fUnsat || Vec_PtrSize(p->vPending) )
        return 0;
    p->iConcluded = 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Connects the in-memory proof receiver to CaDiCaL.]

  Description []

  SideEffects [Registers the receiver with the supplied solver.]

  SeeAlso     [Imc_PrfEvent]

***********************************************************************/
void Imc_PrfConnect( Imc_Prf_t * p, CCaDiCaL * pCad )
{
    ccadical_connect_proof( pCad, p, Imc_PrfEvent );
}

/**Function*************************************************************

  Synopsis    [Decodes and validates an unsigned LIDRUP identifier.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Imc_PrfReadId( Imc_Read_t * pRead, int * pNum )
{
    // LIDRUP IDs and antecedents use the same signed encoding as literals.
    // This reader supports positive RUP antecedents, not negative RAT IDs.
    return Imc_PrfReadNum( pRead, pNum ) && *pNum >= 0;
}

/**Function*************************************************************

  Synopsis    [Reads one incremental LIDRUP query and interpolates its core.]

  Description [Original clauses carry explicit IDs, allowing roots and
  derived clauses to interleave. Deleted clauses remain available to replay
  ancestors of retained learned clauses. The conclusion derives the negated
  assumption core; resolving its local assumptions does not change its
  interpolant. No global variable is permitted as a query assumption.]

  SideEffects [Retains the proof DAG and advances the stream position.]

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Imc_PrfReadIncremental( Imc_Prf_t * p, FILE * pFile, int nVars, int LitA, int LitB, abctime TimeStop )
{
    Imc_Read_t Read;
    Vec_Int_t * vLits = Vec_IntAlloc( 32 );
    Vec_Int_t * vChain = Vec_IntAlloc( 100 );
    Vec_Int_t * vUsed = Vec_IntAlloc( 1000 );
    Gia_Man_t * pResult = NULL;
    Imc_Cls_t * pCls, * pNext;
    int c = 0, Id = 0, Num, Lit, i, k, nPending = 0, fQuery = 0, fFinal = 0, fUnknown = 0, nRecords = 0;
    memset(&Read, 0, sizeof(Read));
    if ( p->fFailed )
        goto finish;
    ABC_FREE( p->pValues );
    ABC_FREE( p->pReasons );
    ABC_FREE( p->pSeen );
    p->pValues = ABC_ALLOC( int, nVars );
    memset( p->pValues, 0xff, sizeof(int) * nVars );
    p->pReasons = ABC_CALLOC( int, nVars );
    p->pSeen = ABC_CALLOC( unsigned char, nVars );
    Vec_IntFillExtra( p->vPartA, nVars, 0 );
    if ( !pFile )
    {
        if ( Vec_PtrSize(p->vPending) ) goto invalid;
        Id = p->iConcluded;
        p->iConcluded = 0;
        pCls = Imc_PrfLookup( p, Id );
        if ( !pCls ) goto invalid;
        // A conclusion is empty or the negation of local assumptions.
        for ( i = 0; i < pCls->nLits; i++ )
        {
            Lit = pCls->pLits[i];
            if ( (Lit ^ 1) != LitA && (Lit ^ 1) != LitB ) goto invalid;
            if ( Abc_Lit2Var(Lit) < Vec_IntSize(p->vGlobal) && Vec_IntEntry(p->vGlobal, Abc_Lit2Var(Lit)) >= 0 )
                goto invalid;
            Vec_IntPush( vLits, Lit );
        }
        Vec_IntPush( vChain, Id );
        goto interpolate;
    }
    if ( Imc_ProofSeek(pFile, p->ProofOffset, SEEK_SET) )
        goto invalid;
    Read.Buffer = ABC_ALLOC( unsigned char, 65536 );
    Read.pFile = pFile;
    Read.Offset = p->ProofOffset;
    while ( (c = Imc_PrfByte(&Read)) != EOF )
    {
        if ( (nRecords++ & 1023) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        if ( c == 'd' || c == 'w' || c == 'r' )
        {
            do {
                if ( !Imc_PrfReadId(&Read, &Num) )
                    goto invalid;
            } while ( Num );
            continue;
        }
        if ( c == 'e' )
        {
            // A partial trail is diagnostic only; no proof uses its values.
            if ( !fUnknown ) goto invalid;
            do {
                if ( !Imc_PrfReadNum(&Read, &Num) || Abc_AbsInt(Num) > nVars )
                    goto invalid;
            } while ( Num );
            fUnknown = 0;
            continue;
        }
        if ( c == 's' )
        {
            const char * pStatus;
            int Kind;
            if ( Imc_PrfByte(&Read) != 'U' || Imc_PrfByte(&Read) != 'N' )
                goto invalid;
            Kind = Imc_PrfByte( &Read );
            if ( Kind == 'S' ) pStatus = "ATISFIABLE";
            else if ( Kind == 'K' && fQuery )
            {
                // A conflict-limited query may resume with the same two
                // assumptions. Its learned clauses remain proof ancestors.
                pStatus = "NOWN";
                fQuery = 0;
                fUnknown = 1;
            }
            else goto invalid;
            for ( i = 0; pStatus[i]; i++ )
                if ( Imc_PrfByte(&Read) != pStatus[i] )
                    goto invalid;
            continue;
        }
        if ( c != 'i' && c != 'l' && c != 'q' && c != 'u' )
            goto invalid;
        if ( (c == 'i' || c == 'l') && (!Imc_PrfReadId(&Read, &Id) || !Imc_PrfValidId(p, Id) || Imc_PrfLookup(p, Id)) )
            goto invalid;
        Vec_IntClear( vLits );
        Vec_IntClear( vChain );
        for ( ; ; )
        {
            if ( !Imc_PrfReadNum(&Read, &Num) )
                goto invalid;
            if ( Num == 0 )
                break;
            if ( Abc_AbsInt(Num) > nVars )
                goto invalid;
            Lit = Abc_Var2Lit( Abc_AbsInt(Num)-1, Num < 0 );
            if ( (c == 'q' || c == 'u') && Lit != LitA && Lit != LitB )
                goto invalid;
            Vec_IntPush( vLits, Lit ^ (c == 'u') );
        }
        if ( c == 'q' )
        {
            if ( Vec_IntSize(vLits) != 2 || Vec_IntEntry(vLits, 0) != LitA || Vec_IntEntry(vLits, 1) != LitB )
                goto invalid;
            fQuery = 1;
            fUnknown = 0;
            continue;
        }
        if ( c == 'i' )
        {
            if ( nPending >= Vec_PtrSize(p->vPending) )
                goto invalid;
            pCls = (Imc_Cls_t *)Vec_PtrEntry( p->vPending, nPending );
            if ( pCls == NULL || pCls->nLits != Vec_IntSize(vLits) || memcmp(pCls->pLits, Vec_IntArray(vLits), sizeof(int) * pCls->nLits) )
                goto invalid;
            Vec_PtrFillExtra( p->vClauses, Id + 1, NULL );
            Vec_PtrWriteEntry( p->vClauses, Id, pCls );
            Vec_PtrWriteEntry( p->vPending, nPending++, NULL );
            continue;
        }
        for ( ; ; )
        {
            if ( !Imc_PrfReadId(&Read, &Num) )
                goto invalid;
            if ( Num == 0 )
                break;
            if ( (c == 'l' && Num >= Id) || Imc_PrfLookup(p, Num) == NULL )
                goto invalid;
            Vec_IntPush( vChain, Num );
        }
        if ( c == 'u' )
        {
            if ( !fQuery || nPending != Vec_PtrSize(p->vPending) )
                goto invalid;
            Vec_IntForEachEntry( vLits, Lit, i )
                if ( Abc_Lit2Var(Lit) < Vec_IntSize(p->vGlobal) && Vec_IntEntry(p->vGlobal, Abc_Lit2Var(Lit)) >= 0 )
                    goto invalid;
            fFinal = 1;
            break;
        }
        Vec_PtrFillExtra( p->vClauses, Id + 1, NULL );
        Vec_PtrWriteEntry( p->vClauses, Id, Imc_PrfClause(p, Vec_IntArray(vLits), Vec_IntSize(vLits), -1, -1, Vec_IntArray(vChain), Vec_IntSize(vChain)) );
    }
    if ( !fFinal )
        goto invalid;
interpolate:
    // Trim using only dependencies of the current assumption refutation.
    Vec_IntForEachEntry( vChain, Id, i )
    {
        pCls = Imc_PrfLookup( p, Id );
        if ( pCls->iInter < 0 && !pCls->fUsed )
        {
            pCls->fUsed = 1;
            Vec_IntPush( vUsed, Id );
        }
    }
    Vec_IntForEachEntry( vUsed, Id, i )
    {
        if ( (i & 1023) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        pCls = Imc_PrfLookup( p, Id );
        for ( k = 0; k < pCls->nHints; k++ )
        {
            Num = pCls->pLits[pCls->nLits + k];
            pNext = Imc_PrfLookup( p, Num );
            if ( pNext->iInter >= 0 || pNext->fUsed )
                continue;
            pNext->fUsed = 1;
            Vec_IntPush( vUsed, Num );
        }
    }
    Vec_IntSort( vUsed, 0 );
    Vec_IntForEachEntry( vUsed, Id, i )
    {
        Vec_Int_t Lits, Chain;
        if ( (i & 255) == 0 && Imc_ManCheckStop(TimeStop) )
            goto finish;
        pCls = Imc_PrfLookup( p, Id );
        if ( pCls->fPartA >= 0 )
            continue;
        Lits.nCap = Lits.nSize = pCls->nLits;
        Lits.pArray = pCls->pLits;
        Chain.nCap = Chain.nSize = pCls->nHints;
        Chain.pArray = pCls->pLits + pCls->nLits;
        pCls->iInter = Imc_PrfReplay( p, &Lits, &Chain );
        if ( pCls->iInter < 0 )
            goto invalid;
    }
    Lit = Imc_PrfReplay( p, vLits, vChain );
    if ( Lit < 0 )
        goto invalid;
    pResult = Imc_PrfExtract( p->pGia, Lit );
    goto finish;
invalid:
    Abc_Print( -1, "IMC: Invalid incremental proof record '%c', clause %d, offset %lld.\n", c, Id, (long long)(Read.Offset + Read.Pos) );
finish:
    if ( pResult )
        p->ProofOffset = Read.Offset + Read.Pos;
    else
        p->fFailed = 1;
    ABC_FREE( Read.Buffer );
    if ( pFile ) Imc_ProofSeek( pFile, 0, SEEK_END );
    // Remove consumed roots even on failure; the remaining roots still
    // belong to this object. A failed stream is permanently rejected.
    for ( i = nPending; i < Vec_PtrSize(p->vPending); i++ )
        Vec_PtrWriteEntry( p->vPending, i - nPending, Vec_PtrEntry(p->vPending, i) );
    Vec_PtrShrink( p->vPending, Vec_PtrSize(p->vPending) - nPending );
    Vec_IntForEachEntry( vUsed, Id, i )
        Imc_PrfLookup(p, Id)->fUsed = 0;
    Vec_IntFree( vLits );
    Vec_IntFree( vChain );
    Vec_IntFree( vUsed );
    return pResult;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
