/**CFile****************************************************************

  FileName    [cecCorr3.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Combinational equivalence checking.]

  Synopsis    [Persistent speculative reduction with lazy updates.]

  Description [New experimental implementation.]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: cecCorr3.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include "cecInt.h"
#include "misc/util/utilTruth.h"
#include <limits.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                           DECLARATIONS                           ///
////////////////////////////////////////////////////////////////////////

// Hard-proof scheduling thresholds, independent of the -C conflict limit.
#define CEC3_HARD_CONFLICTS  10
#define CEC3_DEFER_LIMIT      3
// Scorr4 caps the cheap probe and refines after a bounded model batch.
#define CEC3_PROBE_CONFLICTS  4
#define CEC3_BATCH_QUERIES 1024

typedef struct Cec3_Que_t_ Cec3_Que_t;
struct Cec3_Que_t_
{
    word * pBits[8];
    int nWords[8], nLevels, nEntries, iWord;
};

typedef struct Cec3_Sig_t_ Cec3_Sig_t;
struct Cec3_Sig_t_
{
    word Signature;
    int Id;
};
typedef struct Cec3_Man_t_ Cec3_Man_t;
typedef struct Cec3_Hash_t_ Cec3_Hash_t;
struct Cec3_Hash_t_
{
    int a, b, Lit;
};
struct Cec3_Man_t_
{
    Gia_Man_t * pAig, * pCore;
    Cec_ParCor_t * pPars;
    Cec_CorStats_t * pStats;
    Cec_CorHooks_t * pHooks;
    Cbs_Man_t * pSat;
    Cec4_Sat_t * pSat4;
    int nSides;
    ABC_INT64_T nCondSplits;
    Vec_Int_t * vSides, * vConditional;
    Vec_Int_t * vProofOffsets, * vProofDeps, * vProofLits;
    int * pProofUsers;
    int * pSideLits;
    Vec_Int_t * vBuiltSides;
    Vec_Str_t * vSidePresent;
    int nObjs, nPis, nRegs, nFrames, nSimFrames, fBase;
    int * pRaw, * pSpec;              // cached literals, indexed by frame * nObjs + object
    int * pPrev;                     // predecessor in the current equivalence ring
    int * pSimRefs;                  // references from true, unrolled candidate cones
    int * pFanStarts;
    Vec_Int_t * vFans;               // AND destinations or next-frame register destinations
    Vec_Int_t * vRemap;              // nonidentity initial-register mappings, frozen per SAT pass
    unsigned char * pPhase, * pActive, * pCandidate;
    unsigned char * pHard;           // 0: cheap/unknown; otherwise 1 + deferrals since the last hard proof
    Vec_Int_t * vActive, * vChanged, * vMembers, * vRoots, * vConstants;
    Cec3_Sig_t * pSort;
    int nSort, nSortCap;
    Vec_Str_t * vProven;             // UNSAT root literals in this core generation
    Vec_Int_t * vSeen;               // root literals already queried in this pass
    int * pClassMark;
    int ClassStamp, SolveStamp, nCoreInitial;
    word * pSims, * pInputs, * pPresence;
    Vec_Int_t * vPresence;
    Vec_Int_t * vProgram;            // dense simulation triples: destination, fanin0, fanin1
    Vec_Wrd_t * vCoreSims;
    Vec_Int_t * vJustify, * vModel, * vJustified;
    int JustifyStamp;
    Cec3_Hash_t * pHash;
    unsigned nHashSize, nHashEntries;
    Cec3_Que_t Update, Sim;
    ABC_INT64_T nUpdates, nSimUpdates, nSat, nReuse, nSplits, nSimSat;
    ABC_INT64_T nProbe, nProbeUnsat, nProbeSat;
    int nRebuilds, nRounds, nBatches, nUnknown, nReplayFallback, nSimLive, nDense;
    abctime tSrm, tSat, tSim;
};

static int Cec3_Raw( Cec3_Man_t * p, int Id, int f );
static int Cec3_Spec( Cec3_Man_t * p, int Id, int f );

extern int Cbs_ManReadConflictNum( Cbs_Man_t * p );

////////////////////////////////////////////////////////////////////////
///                       FUNCTION DEFINITIONS                       ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Converts clock ticks to seconds for reporting.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static double Cec3_Seconds( abctime Time )
{
    return (double)Time / CLOCKS_PER_SEC;
}

/**Function*************************************************************

  Synopsis    [Draws a 64-bit random word in a fixed order.]

  Description [The high half is drawn before the low half in separate full
  expressions so the random stream does not depend on operand evaluation order.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline word Cec3_RandomWord( void )
{
    unsigned High = Gia_ManRandom( 0 );
    unsigned Low = Gia_ManRandom( 0 );
    return ( (word)High << 32 ) | (word)Low;
}

/**Function*************************************************************

  Synopsis    [Finds the first set bit using a compiler intrinsic when available.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int Cec3_FirstBit( word Bits )
{
#if defined(__GNUC__) || defined(__clang__)
    return Bits ? __builtin_ctzll( Bits ) : -1;
#else
    return Abc_Tt6FirstBit( Bits );
#endif
}


/**Function*************************************************************

  Synopsis    [Allocates a hierarchical bitset queue.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_QueStart( Cec3_Que_t * p, int nKeys )
{
    int n = nKeys;
    memset( p, 0, sizeof( *p ) );
    p->iWord = -1;
    do
    {
        n = ( n + 63 ) / 64;
        p->nWords[p->nLevels] = n;
        p->pBits[p->nLevels++] = ABC_CALLOC( word, n );
    } while ( n > 1 );
}
/**Function*************************************************************

  Synopsis    [Clears all pending queue entries.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_QueClear( Cec3_Que_t * p )
{
    int i;
    for ( i = 0; i < p->nLevels; i++ )
        memset( p->pBits[i], 0, sizeof( word ) * p->nWords[i] );
    p->nEntries = 0;
    p->iWord = -1;
}
/**Function*************************************************************

  Synopsis    [Releases the queue storage.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_QueStop( Cec3_Que_t * p )
{
    int i;
    for ( i = 0; i < p->nLevels; i++ )
        ABC_FREE( p->pBits[i] );
}
/**Function*************************************************************

  Synopsis    [Schedules a key unless it is already pending.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline void Cec3_QuePush( Cec3_Que_t * p, int Key )
{
    int i;
    word Bit = (word)1 << ( Key & 63 );
    if ( p->pBits[0][Key >> 6] & Bit )
        return;
    p->nEntries++;
    if ( p->iWord >= 0 && ( Key >> 6 ) < p->iWord )
        p->iWord = Key >> 6;
    for ( i = 0; i < p->nLevels; i++, Key >>= 6 )
    {
        word Old = p->pBits[i][Key >> 6];
        p->pBits[i][Key >> 6] |= (word)1 << ( Key & 63 );
        if ( Old )
            break;
    }
}
/**Function*************************************************************

  Synopsis    [Removes the smallest pending key.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int Cec3_QuePop( Cec3_Que_t * p )
{
    int i, Key = 0, Result;
    assert( p->nEntries > 0 );
    if ( p->iWord < 0 )
    {
        for ( i = p->nLevels - 1; i >= 1; i-- )
            Key = 64 * Key + Cec3_FirstBit( p->pBits[i][Key] );
        p->iWord = Key;
    }
    Key = 64 * p->iWord + Cec3_FirstBit( p->pBits[0][p->iWord] );
    Result = Key;
    for ( i = 0; i < p->nLevels; i++, Key >>= 6 )
    {
        p->pBits[i][Key >> 6] &= ~( (word)1 << ( Key & 63 ) );
        if ( p->pBits[i][Key >> 6] )
            break;
        if ( i == 0 )
            p->iWord = -1;
    }
    p->nEntries--;
    return Result;
}

/**Function*************************************************************

  Synopsis    [Hashes two literals using fixed-width unsigned arithmetic.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline unsigned Cec3_HashKey( int a, int b, unsigned Mask )
{
    word Key = ( (word)(unsigned)a << 32 ) | (unsigned)b;
    Key ^= Key >> 33;
    Key *= ABC_CONST(0xff51afd7ed558ccd);
    Key ^= Key >> 33;
    return (unsigned)Key & Mask;
}
/**Function*************************************************************

  Synopsis    [Grows and rehashes the speculative AND table.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_HashGrow( Cec3_Man_t * p )
{
    unsigned i, Slot, OldSize = p->nHashSize;
    Cec3_Hash_t * pOld = p->pHash;
    assert( OldSize <= UINT_MAX / 2 );
    p->nHashSize = OldSize ? 2 * OldSize : 1024;
    p->pHash = ABC_CALLOC( Cec3_Hash_t, p->nHashSize );
    for ( i = 0; i < OldSize; i++ )
        if ( pOld[i].Lit )
        {
            Slot = Cec3_HashKey( pOld[i].a, pOld[i].b, p->nHashSize - 1 );
            while ( p->pHash[Slot].Lit )
                Slot = ( Slot + 1 ) & ( p->nHashSize - 1 );
            p->pHash[Slot] = pOld[i];
        }
    ABC_FREE( pOld );
}
// Keep the GIA and literal insertion order unchanged, but store the two
// fanins beside the result so a hash hit needs no chain or GIA-node load.
/**Function*************************************************************

  Synopsis    [Finds or creates a speculative AND literal.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int Cec3_HashAnd( Cec3_Man_t * p, int a, int b )
{
    unsigned Slot;
again:
    if ( a < 2 ) return a ? b : 0;
    if ( b < 2 ) return b ? a : 0;
    if ( a == b ) return a;
    if ( a == ( b ^ 1 ) ) return 0;
    if ( p->nSides >= -1 )
    {
        // The same two-level identities as GIA's additional strashing,
        // applied only to the scorr4 speculative core. Each restart lowers
        // an operand, so neither new dependencies nor cycles are introduced.
        Gia_Obj_t * p0 = Gia_ManObj( p->pCore, Abc_Lit2Var(a) );
        Gia_Obj_t * p1 = Gia_ManObj( p->pCore, Abc_Lit2Var(b) );
        int A = -1, B = -1, C = -1, D = -1;
        if ( Gia_ObjIsAnd(p0) )
        {
            A = Gia_ObjFaninLit0p( p->pCore, p0 );
            B = Gia_ObjFaninLit1p( p->pCore, p0 );
            if ( A == (b ^ 1) || B == (b ^ 1) ) return (a & 1) ? b : 0;
            if ( A == b || B == b )
            {
                if ( !(a & 1) ) return a;
                a = (A == b ? B : A) ^ 1;
                goto again;
            }
        }
        if ( Gia_ObjIsAnd(p1) )
        {
            C = Gia_ObjFaninLit0p( p->pCore, p1 );
            D = Gia_ObjFaninLit1p( p->pCore, p1 );
            if ( C == (a ^ 1) || D == (a ^ 1) ) return (b & 1) ? a : 0;
            if ( C == a || D == a )
            {
                if ( !(b & 1) ) return b;
                b = (C == a ? D : C) ^ 1;
                goto again;
            }
        }
        if ( A >= 0 && C >= 0 )
        {
            int Opposite = A == (C ^ 1) || A == (D ^ 1) || B == (C ^ 1) || B == (D ^ 1);
            if ( !(a & 1) && !(b & 1) )
            {
                if ( Opposite ) return 0;
                if ( A == C || B == C ) { b = D; goto again; }
                if ( A == D || B == D ) { b = C; goto again; }
            }
            else if ( (a & 1) && !(b & 1) )
            {
                if ( Opposite ) return b;
                if ( A == C || A == D ) { a = B ^ 1; goto again; }
                if ( B == C || B == D ) { a = A ^ 1; goto again; }
            }
            else if ( !(a & 1) && (b & 1) )
            {
                if ( Opposite ) return a;
                if ( C == A || C == B ) { b = D ^ 1; goto again; }
                if ( D == A || D == B ) { b = C ^ 1; goto again; }
            }
            else
            {
                if ( (A == C && B == (D ^ 1)) || (A == D && B == (C ^ 1)) ) return A ^ 1;
                if ( (B == C && A == (D ^ 1)) || (B == D && A == (C ^ 1)) ) return B ^ 1;
            }
        }
    }
    if ( a > b ) ABC_SWAP( int, a, b );
    if ( 2 * (word)p->nHashEntries >= p->nHashSize )
        Cec3_HashGrow( p );
    Slot = Cec3_HashKey( a, b, p->nHashSize - 1 );
    while ( p->pHash[Slot].Lit )
    {
        if ( p->pHash[Slot].a == a && p->pHash[Slot].b == b )
            return p->pHash[Slot].Lit;
        Slot = ( Slot + 1 ) & ( p->nHashSize - 1 );
    }
    p->pHash[Slot].a = a;
    p->pHash[Slot].b = b;
    p->pHash[Slot].Lit = Gia_ManAppendAnd( p->pCore, a, b );
    p->nHashEntries++;
    return p->pHash[Slot].Lit;
}
/**Function*************************************************************

  Synopsis    [Constructs an XOR with a fixed node insertion order.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_HashXor( Cec3_Man_t * p, int a, int b )
{
    int Phase = ( a ^ b ) & 1;
    int x = Cec3_HashAnd( p, a & ~1, b | 1 );
    int y = Cec3_HashAnd( p, a | 1, b & ~1 );
    return Cec3_HashAnd( p, x ^ 1, y ^ 1 ) ^ !Phase;
}

/**Function*************************************************************

  Synopsis    [Checks whether an object belongs to a candidate class.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int Cec3_IsCandidate( Cec3_Man_t * p, int Id )
{
    return Gia_ObjRepr( p->pAig, Id ) != GIA_VOID || Gia_ObjNext( p->pAig, Id ) != 0;
}
/**Function*************************************************************

  Synopsis    [Activates one candidate obligation in a given frame.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Activate( Cec3_Man_t * p, int Id, int f )
{
    int Key = f * p->nObjs + Id;
    if ( !Id || p->pActive[Key] || !Cec3_IsCandidate( p, Id ) )
        return;
    p->pActive[Key] = 1;
    Vec_IntPush( p->vActive, Key );
}
/**Function*************************************************************

  Synopsis    [Activates the obligations affected by an object.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_ActivateNode( Cec3_Man_t * p, int Id )
{
    int f;
    if ( p->fBase )
        for ( f = 0; f < p->nFrames; f++ )
            Cec3_Activate( p, Id, f );
    else
        Cec3_Activate( p, Id, p->nFrames );
}
// Partitioning and removal already activate their affected nodes.
/**Function*************************************************************

  Synopsis    [Changes a representative and schedules cache invalidation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_SetRepr( Cec3_Man_t * p, int Id, int Repr )
{
    int f, Key;
    if ( Gia_ObjRepr( p->pAig, Id ) == Repr )
        return;
    Gia_ObjSetRepr( p->pAig, Id, Repr );
    p->nSplits++;
    for ( f = 0; f <= p->nFrames; f++ )
    {
        Key = f * p->nObjs + Id;
        if ( p->pSpec[Key] >= 0 )
            Cec3_QuePush( &p->Update, 2 * Key + 1 );
    }

}

/**Function*************************************************************

  Synopsis    [Computes a raw literal from speculative fanins.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_ComputeRaw( Cec3_Man_t * p, int Id, int f )
{
    Gia_Obj_t * pObj = Gia_ManObj( p->pAig, Id );
    int a, b;
    if ( !Id )
        return 0;
    if ( Gia_ObjIsAnd( pObj ) )
    {
        a = Cec3_Spec( p, Gia_ObjFaninId0( pObj, Id ), f ) ^ Gia_ObjFaninC0( pObj );
        b = Cec3_Spec( p, Gia_ObjFaninId1( pObj, Id ), f ) ^ Gia_ObjFaninC1( pObj );
        return Cec3_HashAnd( p, a, b );
    }
    if ( Gia_ObjIsPi( p->pAig, pObj ) )
        return Gia_ManCiLit( p->pCore, p->nRegs + f * p->nPis + Gia_ObjCioId( pObj ) );
    assert( Gia_ObjIsRo( p->pAig, pObj ) );
    if ( f == 0 )
        return p->fBase ? 0 : Gia_ManCiLit( p->pCore, Gia_ObjCioId( pObj ) - p->nPis );
    pObj = Gia_ObjRoToRi( p->pAig, pObj );
    return Cec3_Spec( p, Gia_ObjFaninId0p( p->pAig, pObj ), f - 1 ) ^ Gia_ObjFaninC0( pObj );
}
/**Function*************************************************************

  Synopsis    [Returns a cached raw literal, constructing it if needed.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_Raw( Cec3_Man_t * p, int Id, int f )
{
    int Key = f * p->nObjs + Id;
    if ( p->pRaw[Key] < 0 )
        p->pRaw[Key] = Cec3_ComputeRaw( p, Id, f );
    return p->pRaw[Key];
}
/**Function*************************************************************

  Synopsis    [Computes a literal with representative substitution.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_ComputeSpec( Cec3_Man_t * p, int Id, int f )
{
    int Repr = Gia_ObjRepr( p->pAig, Id );
    if ( Id && Repr != GIA_VOID )
        return Cec3_Spec( p, Repr, f ) ^ p->pPhase[Id] ^ p->pPhase[Repr];
    return Cec3_Raw( p, Id, f );
}
/**Function*************************************************************

  Synopsis    [Returns a cached speculative literal.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_Spec( Cec3_Man_t * p, int Id, int f )
{
    int Key = f * p->nObjs + Id;
    if ( p->pSpec[Key] < 0 )
        p->pSpec[Key] = Cec3_ComputeSpec( p, Id, f );
    return p->pSpec[Key];
}
// Propagate invalidation before constructing any roots.  A cached consumer
// always has cached dependencies, so an absent entry needs no propagation.
// Keep activating all affected root endpoints, including base-class members
// and the preceding step-ring edge, even if rebuilding would yield the same
// literal.  Proven immutable core literals remain valid until compaction.
/**Function*************************************************************

  Synopsis    [Invalidates changed literals and their cached consumers.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Invalidate( Cec3_Man_t * p )
{
    int Event, Key, Id, f = 0, Fan, i, Member, nFanouts, * pFanouts;
    int FrameBase = 0, FrameLimit = p->nObjs;
    while ( p->Update.nEntries )
    {
        Event = Cec3_QuePop( &p->Update );
        Key = Event >> 1;
        if ( Key < FrameBase || Key >= FrameLimit )
        {
            f = Key / p->nObjs;
            FrameBase = f * p->nObjs;
            FrameLimit = FrameBase + p->nObjs;
        }
        Id = Key - FrameBase;
        assert( ( ( Event & 1 ) ? p->pSpec[Key] : p->pRaw[Key] ) >= 0 );
        p->nUpdates++;
        if ( !( Event & 1 ) )
        {
            p->pRaw[Key] = -1;
            if ( Gia_ObjRepr( p->pAig, Id ) == GIA_VOID && p->pSpec[Key] >= 0 )
                Cec3_QuePush( &p->Update, Event + 1 );
            if ( p->fBase && f < p->nFrames )
            {
                Cec3_Activate( p, Id, f );
                if ( Gia_ObjIsHead( p->pAig, Id ) )
                    Gia_ClassForEachObj1( p->pAig, Id, Member )
                        Cec3_Activate( p, Member, f );
            }
            else if ( !p->fBase && f == p->nFrames )
            {
                Cec3_Activate( p, Id, f );
                Cec3_Activate( p, p->pPrev[Id], f );
            }
            continue;
        }
        p->pSpec[Key] = -1;
        if ( Gia_ObjIsHead( p->pAig, Id ) )
            Gia_ClassForEachObj1( p->pAig, Id, Member )
                if ( p->pSpec[f * p->nObjs + Member] >= 0 )
                    Cec3_QuePush( &p->Update, 2 * ( f * p->nObjs + Member ) + 1 );
        nFanouts = p->pFanStarts[Id + 1] - p->pFanStarts[Id];
        pFanouts = Vec_IntArray( p->vFans ) + p->pFanStarts[Id];
        for ( i = 0; i < nFanouts; i++ )
        {
            Fan = FrameBase + pFanouts[i];
            if ( Fan < ( p->nFrames + 1 ) * p->nObjs && p->pRaw[Fan] >= 0 )
                Cec3_QuePush( &p->Update, 2 * Fan );
        }
    }
}

/**Function*************************************************************

  Synopsis    [Orders signatures and breaks ties by object ID.]

  Description [Object IDs give a total order independent of qsort stability.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_SortCompare( const void * a, const void * b )
{
    const Cec3_Sig_t *x = (const Cec3_Sig_t *)a, *y = (const Cec3_Sig_t *)b;
    if ( x->Signature != y->Signature )
        return x->Signature > y->Signature ? 1 : -1;
    return ( x->Id > y->Id ) - ( x->Id < y->Id );
}
/**Function*************************************************************

  Synopsis    [Appends an object and its simulation signature.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_SortPush( Cec3_Man_t * p, word Signature, int Id )
{
    if ( p->nSort == p->nSortCap )
    {
        p->nSortCap = p->nSortCap ? 2 * p->nSortCap : 100;
        p->pSort = ABC_REALLOC( Cec3_Sig_t, p->pSort, p->nSortCap );
    }
    p->pSort[p->nSort].Signature = Signature;
    p->pSort[p->nSort++].Id = Id;
}
/**Function*************************************************************

  Synopsis    [Returns a phase-normalized simulation signature.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline word Cec3_Signature( Cec3_Man_t * p, int Id, int f )
{
    word Val = p->pSims[f * p->nObjs + Id];
    return p->pPhase[Id] ? ~Val : Val;
}
// All current candidates, in every replay frame, are simulation roots.
// Refinement only removes roots.  Reference-counting their TRUE unrolled
// fanins therefore safely retires values that can never be read again.
// This is deliberately independent of the current SRM active frontier.
/**Function*************************************************************

  Synopsis    [Releases one reference to an unrolled simulation value.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_SimDeref( Cec3_Man_t * p, int Key )
{
    assert( p->pSimRefs[Key] > 0 );
    if ( --p->pSimRefs[Key] == 0 )
    {
        p->nSimLive--;
        Vec_IntPush( p->vMembers, Key );
    }
}
/**Function*************************************************************

  Synopsis    [Retires simulation cones no longer used by candidates.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_RetireCandidate( Cec3_Man_t * p, int Id )
{
    int f, Key;
    if ( !p->pCandidate[Id] || Cec3_IsCandidate( p, Id ) )
        return;
    p->pCandidate[Id] = 0;
    Vec_IntClear( p->vMembers );
    for ( f = 0; f < p->nSimFrames; f++ )
        Cec3_SimDeref( p, f * p->nObjs + Id );
    while ( Vec_IntSize( p->vMembers ) )
    {
        Gia_Obj_t * pObj;
        Key = Vec_IntPop( p->vMembers );
        f = Key / p->nObjs;
        Id = Key % p->nObjs;
        pObj = Gia_ManObj( p->pAig, Id );
        if ( Gia_ObjIsAnd( pObj ) )
        {
            Cec3_SimDeref( p, f * p->nObjs + Gia_ObjFaninId0( pObj, Id ) );
            Cec3_SimDeref( p, f * p->nObjs + Gia_ObjFaninId1( pObj, Id ) );
        }
        else if ( Gia_ObjIsRo( p->pAig, pObj ) && f )
        {
            pObj = Gia_ObjRoToRi( p->pAig, pObj );
            Cec3_SimDeref( p, ( f - 1 ) * p->nObjs + Gia_ObjFaninId0p( p->pAig, pObj ) );
        }
    }
}
// Install a partition of the members in pSort, sorted by signature and ID.
// A split reports its changes directly to the SRM updater.
/**Function*************************************************************

  Synopsis    [Installs refined equivalence classes in a fixed order.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Partition( Cec3_Man_t * p )
{
    int i, j, k, Id, Head, Prev, Size = p->nSort;
    Cec3_Sig_t * pSort = p->pSort;
    if ( p->nSides >= -1 && Size <= 16 )
    {
        for ( i = 1; i < Size; i++ )
        {
            Cec3_Sig_t Entry = pSort[i];
            for ( j = i; j && Cec3_SortCompare(&Entry, pSort + j - 1) < 0; j-- )
                pSort[j] = pSort[j - 1];
            pSort[j] = Entry;
        }
    }
    else
        qsort( pSort, Size, sizeof( Cec3_Sig_t ), Cec3_SortCompare );
    for ( i = 0; i < Size; i++ )
    {
        Id = pSort[i].Id;
        Cec3_ActivateNode( p, Id );
    }
    for ( i = 0; i < Size; i = j )
    {
        for ( j = i + 1; j < Size && pSort[j].Signature == pSort[i].Signature; j++ )
        {
        }
        Head = pSort[i].Id;
        Prev = 0;
        for ( k = i; k < j; k++ )
        {
            Id = pSort[k].Id;
            Cec3_SetRepr( p, Id, k == i ? GIA_VOID : Head );
            Gia_ObjSetNext( p->pAig, Id, k + 1 < j ? pSort[k + 1].Id : 0 );
            p->pPrev[Id] = Prev;
            Prev = Id;
        }
        if ( j - i > 1 )
            p->pPrev[Head] = Prev;
    }
    // Only a singleton can lose its last candidate reference.
    for ( i = 0; i < Size; i++ )
        if ( ( !i || pSort[i - 1].Signature != pSort[i].Signature ) &&
             ( i + 1 == Size || pSort[i + 1].Signature != pSort[i].Signature ) )
            Cec3_RetireCandidate( p, pSort[i].Id );
}
/**Function*************************************************************

  Synopsis    [Reports induction replay splits before repartitioning a class.]

  Description [The old representative and every member still have live
  signatures. A constant class uses object zero as its representative.]

  SideEffects []

  SeeAlso     [Cec3_Refine]

***********************************************************************/
static void Cec3_ReportSplit( Cec3_Man_t * p, int Head, int f )
{
    int i, Id, Last = p->nFrames;
    word First;
    if ( !p->pHooks || !p->pHooks->pStepSplit || p->fBase )
        return;
    First = Cec3_Signature( p, Head, f );
    for ( i = 0; i < p->nSort; i++ )
    {
        Id = p->pSort[i].Id;
        if ( p->pSort[i].Signature != First )
            p->pHooks->pStepSplit( p->pHooks->pData, Head, Id, f - Last,
                Cec3_Signature(p, Id, Last) ^ Cec3_Signature(p, Head, Last),
                Cec3_Signature(p, Id, Last+1) ^ Cec3_Signature(p, Head, Last+1) );
    }
}

/**Function*************************************************************

  Synopsis    [Splits a class whose simulation signatures differ.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_RefineClass( Cec3_Man_t * p, int Head, int f )
{
    int Id;
    word First = Cec3_Signature( p, Head, f );
    Gia_ClassForEachObj( p->pAig, Head, Id )
        if ( Cec3_Signature( p, Id, f ) != First )
            break;
    if ( !Id )
        return;
    p->nSort = 0;
    Gia_ClassForEachObj( p->pAig, Head, Id )
        Cec3_SortPush( p, Cec3_Signature( p, Id, f ), Id );
    Cec3_ReportSplit( p, Head, f );
    Cec3_Partition( p );
}
/**Function*************************************************************

  Synopsis    [Refines the classes affected by counterexample replay.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Refine( Cec3_Man_t * p )
{
    int i = 0, j, k, Key, Id, Head, f, FrameBase, FrameLimit;
    while ( i < Vec_IntSize( p->vChanged ) )
    {
        f = Vec_IntEntry( p->vChanged, i ) / p->nObjs;
        FrameBase = f * p->nObjs;
        FrameLimit = FrameBase + p->nObjs;
        Vec_IntClear( p->vRoots );
        Vec_IntClear( p->vConstants );
        if ( p->ClassStamp == INT_MAX )
        {
            memset( p->pClassMark, 0, sizeof(int) * p->nObjs );
            p->ClassStamp = 0;
        }
        p->ClassStamp++;
        for ( j = i; j < Vec_IntSize( p->vChanged ); j++ )
        {
            Key = Vec_IntEntry( p->vChanged, j );
            if ( Key >= FrameLimit )
                break;
            Id = Key - FrameBase;
            if ( Gia_ObjIsConst( p->pAig, Id ) )
            {
                if ( Cec3_Signature( p, Id, f ) )
                    Vec_IntPush( p->vConstants, Id );
                continue;
            }
            Head = Gia_ObjRepr( p->pAig, Id );
            if ( Head == GIA_VOID )
                Head = Id;
            if ( !Gia_ObjIsHead( p->pAig, Head ) || p->pClassMark[Head] == p->ClassStamp )
                continue;
            p->pClassMark[Head] = p->ClassStamp;
            Vec_IntPush( p->vRoots, Head );
        }
        Vec_IntForEachEntry( p->vRoots, Head, k )
            Cec3_RefineClass( p, Head, f );
        p->nSort = 0;
        // Only disproved constants enter the new nonconstant classes.
        Vec_IntForEachEntry( p->vConstants, Id, k )
            Cec3_SortPush( p, Cec3_Signature( p, Id, f ), Id );
        if ( p->nSort )
        {
            Cec3_ReportSplit( p, 0, f );
            Cec3_Partition( p );
        }
        i = j;
    }
    Vec_IntClear( p->vChanged );
}
/**Function*************************************************************

  Synopsis    [Removes an unresolved object from its candidate class.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Remove( Cec3_Man_t * p, int Id )
{
    int Head, Member;
    if ( !Id || !Cec3_IsCandidate( p, Id ) )
        return;
    Head = Gia_ObjRepr( p->pAig, Id );
    if ( Head == GIA_VOID )
        Head = Id;
    p->nSort = 0;
    if ( Head )
        Gia_ClassForEachObj( p->pAig, Head, Member )
            if ( Member != Id )
                Cec3_SortPush( p, 0, Member );
    Cec3_SetRepr( p, Id, GIA_VOID );
    Gia_ObjSetNext( p->pAig, Id, 0 );
    p->pPrev[Id] = 0;
    Cec3_ActivateNode( p, Id );
    if ( p->nSort )
        Cec3_Partition( p );
    Cec3_RetireCandidate( p, Id );
}

/**Function*************************************************************

  Synopsis    [Computes one unrolled simulation value.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline word Cec3_SimValue( Cec3_Man_t * p, int Id, int f )
{
    Gia_Obj_t * pObj = Gia_ManObj( p->pAig, Id );
    word * v = p->pSims + f * p->nObjs;
    if ( !Id )
        return 0;
    if ( Gia_ObjIsPi( p->pAig, pObj ) )
        return p->pInputs[p->nRegs + f * p->nPis + Gia_ObjCioId( pObj )] & ~(word)1;
    if ( Gia_ObjIsRo( p->pAig, pObj ) )
    {
        if ( !f )
            return p->pInputs[Gia_ObjCioId( pObj ) - p->nPis] & ~(word)1;
        pObj = Gia_ObjRoToRi( p->pAig, pObj );
        return ( p->pSims[( f - 1 ) * p->nObjs + Gia_ObjFaninId0p( p->pAig, pObj )] ^
                 ( Gia_ObjFaninC0( pObj ) ? ~(word)0 : 0 ) ) &
               ~(word)1;
    }
    assert( Gia_ObjIsAnd( pObj ) );
    return ( v[Gia_ObjFaninId0( pObj, Id )] ^ ( Gia_ObjFaninC0( pObj ) ? ~(word)0 : 0 ) ) &
           ( v[Gia_ObjFaninId1( pObj, Id )] ^ ( Gia_ObjFaninC1( pObj ) ? ~(word)0 : 0 ) );
}
/**Function*************************************************************

  Synopsis    [Propagates changed values and refines candidate classes.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Simulate( Cec3_Man_t * p )
{
    int Key, Id, f = 0, Fan, i, nFanouts, * pFanouts, nEvents = 0;
    int FrameBase = 0, FrameLimit = p->nObjs;
    int nDenseThreshold = Abc_MaxInt( 1000, p->nSimLive / 20 );
    if ( Vec_IntSize( p->vProgram ) / 3 > p->nSimLive + p->nSimLive / 4 )
    {
        int Read, Write = 0;
        for ( Read = 0; Read < Vec_IntSize( p->vProgram ); Read += 3 )
            if ( p->pSimRefs[Vec_IntEntry( p->vProgram, Read )] )
            {
                for ( i = 0; i < 3; i++ )
                    Vec_IntWriteEntry( p->vProgram, Write + i, Vec_IntEntry( p->vProgram, Read + i ) );
                Write += 3;
            }
        Vec_IntShrink( p->vProgram, Write );
    }
    while ( p->Sim.nEntries )
    {
        word New;
        Key = Cec3_QuePop( &p->Sim );
        if ( Key < FrameBase || Key >= FrameLimit )
        {
            f = Key / p->nObjs;
            FrameBase = f * p->nObjs;
            FrameLimit = FrameBase + p->nObjs;
        }
        Id = Key - FrameBase;
        New = Cec3_SimValue( p, Id, f );
        p->nSimUpdates++;
        nEvents++;
        if ( p->pSims[Key] == New )
            continue;
        p->pSims[Key] = New;
        if ( p->pCandidate[Id] )
            Vec_IntPush( p->vChanged, Key );
        nFanouts = p->pFanStarts[Id + 1] - p->pFanStarts[Id];
        pFanouts = Vec_IntArray( p->vFans ) + p->pFanStarts[Id];
        for ( i = 0; i < nFanouts; i++ )
        {
            Fan = FrameBase + pFanouts[i];
            if ( Fan < p->nSimFrames * p->nObjs && p->pSimRefs[Fan] )
                Cec3_QuePush( &p->Sim, Fan );
        }
        // For a broad change, a linear sweep is cheaper than continuing
        // event propagation.  All lower keys have already settled.
        if ( nEvents > nDenseThreshold )
        {
            int Lo = 0, Hi = Vec_IntSize( p->vProgram ) / 3, * pCode = Vec_IntArray( p->vProgram );
            p->nDense++;
            Cec3_QueClear( &p->Sim );
            while ( Lo < Hi )
            {
                int Mid = Lo + ( Hi - Lo ) / 2;
                if ( pCode[3 * Mid] <= Key )
                    Lo = Mid + 1;
                else
                    Hi = Mid;
            }
            for ( i = 3 * Lo; i < Vec_IntSize( p->vProgram ); i += 3 )
            {
                int a = pCode[i + 1], b = pCode[i + 2];
                Key = pCode[i];
                if ( !p->pSimRefs[Key] )
                    continue;
                if ( a < 0 )
                    New = p->pInputs[-a - 1] & ~(word)1;
                else if ( b < 0 )
                    New = ( p->pSims[a >> 1] ^ -(word)( a & 1 ) ) & ~(word)1;
                else
                    New = ( p->pSims[a >> 1] ^ -(word)( a & 1 ) ) & ( p->pSims[b >> 1] ^ -(word)( b & 1 ) );
                p->nSimUpdates++;
                if ( p->pSims[Key] == New )
                    continue;
                p->pSims[Key] = New;
                if ( Key >= FrameLimit )
                {
                    FrameBase = Key / p->nObjs * p->nObjs;
                    FrameLimit = FrameBase + p->nObjs;
                }
                Id = Key - FrameBase;
                if ( p->pCandidate[Id] )
                    Vec_IntPush( p->vChanged, Key );
            }
            break;
        }
    }
    Cec3_Refine( p );
}
/**Function*************************************************************

  Synopsis    [Updates an input pattern and schedules its simulation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline void Cec3_SetInput( Cec3_Man_t * p, int Var, word Value )
{
    int f, Id;
    Value &= ~(word)1;
    if ( p->pInputs[Var] == Value )
        return;
    p->pInputs[Var] = Value;
    if ( Var < p->nRegs )
    {
        f = 0;
        Id = Gia_ObjId( p->pAig, Gia_ManRo( p->pAig, Var ) );
    }
    else
    {
        f = ( Var - p->nRegs ) / p->nPis;
        Id = Gia_ObjId( p->pAig, Gia_ManPi( p->pAig, ( Var - p->nRegs ) % p->nPis ) );
    }
    if ( p->pSimRefs[f * p->nObjs + Id] )
        Cec3_QuePush( &p->Sim, f * p->nObjs + Id );
}
/**Function*************************************************************

  Synopsis    [Applies the frozen initial-register mapping.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Remap( Cec3_Man_t * p )
{
    int i, Var, Repr;
    Vec_IntForEachEntryDouble( p->vRemap, Var, Repr, i )
        Cec3_SetInput( p, Var, Repr < 0 ? 0 : p->pInputs[Repr] );
}
/**Function*************************************************************

  Synopsis    [Replays a packed counterexample batch and clears its masks.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Flush( Cec3_Man_t * p )
{
    int Var, i;
    p->nBatches++;
    // A partial step model need not describe a reachable state. Do not
    // combine it with unrelated register assignments from older batches.
    // Keep every specified bit, then enforce the producing pass's RO map.
    if ( !p->fBase && p->pPars->fZeroFill )
        for ( Var = 0; Var < p->nRegs; Var++ )
            Cec3_SetInput( p, Var, p->pInputs[Var] & p->pPresence[Var] );
    Cec3_Remap( p );
    Cec3_Simulate( p );
    Vec_IntForEachEntry( p->vPresence, Var, i )
        p->pPresence[Var] = 0;
    Vec_IntClear( p->vPresence );
}
/**Function*************************************************************

  Synopsis    [Packs and replays SAT counterexamples.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Resimulate( Cec3_Man_t * p, Vec_Int_t * vStore )
{
    int Start = 0, Size, i, Bit, Lit, Var;
    Gia_Obj_t * pObj;
    // Every cube in this pass uses the same speculative initial state.
    // Keep that mapping even when earlier replay batches split classes.
    Vec_IntClear( p->vRemap );
    Gia_ManForEachRo( p->pAig, pObj, i )
    {
        int Repr = Gia_ObjRepr( p->pAig, Gia_ObjId( p->pAig, pObj ) );
        int Map = p->fBase || Repr == 0 ? -1
                  : Repr == GIA_VOID    ? i
                                        : Gia_ObjCioId( Gia_ManObj( p->pAig, Repr ) ) - p->nPis;
        if ( Map != i )
            Vec_IntPushTwo( p->vRemap, i, Map );
    }
    while ( Start < Vec_IntSize( vStore ) )
    {
        word Available = ~(word)1;
        Size = Vec_IntEntry( vStore, Start++ );
        // Reject incompatible slots for all 63 patterns at once.  Choosing
        // the first remaining bit preserves the original packing order.
        for ( i = 0; i < Size && Available; i++ )
        {
            Lit = Vec_IntEntry( vStore, Start + i );
            Var = Abc_Lit2Var( Lit );
            Available &= ~( p->pPresence[Var] & ( p->pInputs[Var] ^ -(word)!Abc_LitIsCompl( Lit ) ) );
        }
        if ( !Available )
        {
            Cec3_Flush( p );
            Start--;
            continue;
        }
        Bit = Cec3_FirstBit( Available );
        for ( i = 0; i < Size; i++ )
        {
            word Mask = (word)1 << Bit, Value;
            Lit = Vec_IntEntry( vStore, Start + i );
            Var = Abc_Lit2Var( Lit );
            if ( !p->pPresence[Var] )
                Vec_IntPush( p->vPresence, Var );
            p->pPresence[Var] |= Mask;
            Value = Abc_LitIsCompl( Lit ) ? p->pInputs[Var] & ~Mask : p->pInputs[Var] | Mask;
            Cec3_SetInput( p, Var, Value );
        }
        Start += Size;
    }
    Cec3_Flush( p );
}

/**Function*************************************************************

  Synopsis    [Creates a core and resets caches tied to the old core.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_CoreStart( Cec3_Man_t * p )
{
    int i, f;
    if ( p->pSat4 && p->pStats )
        Cec4_SatCollect( p->pSat4, p->pStats );
    if ( p->pSat4 )
        Cec4_SatStop( p->pSat4 );
    p->pSat4 = NULL;
    Vec_IntClear( p->vConditional );
    if ( p->pProofUsers )
        memset( p->pProofUsers, 0, sizeof(int) * (p->nFrames + 1) * p->nObjs );
    if ( p->pSideLits )
        memset( p->pSideLits, 255, sizeof(int) * p->nFrames * p->nObjs );
    Vec_IntClear( p->vBuiltSides );
    Vec_IntClear( p->vProofOffsets );
    Vec_IntClear( p->vProofLits );
    Vec_IntFill( p->vProofDeps, 1, 0 );
    p->nCondSplits = p->nSplits;
    if ( p->pSat )
        Cbs_ManStop( p->pSat );
    if ( p->pCore )
        Gia_ManStop( p->pCore );
    p->pSat = NULL;
    p->pCore = Gia_ManStart( Abc_MaxInt( 1000, p->nObjs ) );
    if ( p->pHash )
        memset( p->pHash, 0, sizeof(Cec3_Hash_t) * (size_t)p->nHashSize );
    p->nHashEntries = 0;
    for ( i = 0; i < p->nRegs + ( p->nFrames + 1 ) * p->nPis; i++ )
        Gia_ManAppendCi( p->pCore );
    memset( p->pRaw, 255, sizeof( int ) * ( p->nFrames + 1 ) * p->nObjs );
    memset( p->pSpec, 255, sizeof( int ) * ( p->nFrames + 1 ) * p->nObjs );
    Cec3_QueClear( &p->Update );
    Vec_StrClear( p->vProven );
    Vec_IntClear( p->vSeen );
    Vec_WrdClear( p->vCoreSims );
    Vec_IntClear( p->vJustified );
    for ( f = 0; f <= p->nFrames; f++ )
        p->pRaw[f * p->nObjs] = p->pSpec[f * p->nObjs] = 0;
    for ( i = 1; i < p->nObjs; i++ )
        if ( Cec3_IsCandidate( p, i ) )
            Cec3_ActivateNode( p, i );
    p->nCoreInitial = 0;
    p->nRebuilds++;
}
/**Function*************************************************************

  Synopsis    [Initializes the base-case or induction-step manager.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Cec3_Man_t * Cec3_Start( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int fBase, int nSides )
{
    Cec3_Man_t * p = ABC_CALLOC( Cec3_Man_t, 1 );
    Gia_Obj_t * pObj;
    int i, f, Id, Prev, nKeys;
    p->pAig = pAig;
    p->pPars = pPars;
    p->fBase = fBase;
    p->nSides = nSides;
    p->vSides = Vec_IntAlloc( 1000 );
    p->vBuiltSides = Vec_IntAlloc( 1000 );
    p->vConditional = Vec_IntAlloc( 1000 );
    p->vProofOffsets = Vec_IntAlloc( 1000 );
    p->vProofDeps = Vec_IntAlloc( 1000 );
    p->vProofLits = Vec_IntAlloc( 1000 );
    p->vSidePresent = Vec_StrAlloc( 1000 );
    p->nObjs = Gia_ManObjNum( pAig );
    p->nPis = Gia_ManPiNum( pAig );
    p->nRegs = Gia_ManRegNum( pAig );
    p->nFrames = pPars->nFrames;
    p->nSimFrames = p->nFrames + ( fBase ? 1 : 2 );
    nKeys = ( p->nFrames + 1 ) * p->nObjs;
    if ( nSides >= -1 ) p->pProofUsers = ABC_CALLOC( int, nKeys );
    if ( nSides >= -1 ) p->pSideLits = ABC_ALLOC( int, p->nFrames * p->nObjs );
    p->pRaw = ABC_ALLOC( int, nKeys );
    p->pSpec = ABC_ALLOC( int, nKeys );
    p->pPrev = ABC_CALLOC( int, p->nObjs );
    p->pPhase = ABC_CALLOC( unsigned char, p->nObjs );
    p->vRemap = Vec_IntAlloc( 100 );
    p->pActive = ABC_CALLOC( unsigned char, nKeys );
    p->pHard = ABC_CALLOC( unsigned char, nKeys );
    p->pClassMark = ABC_CALLOC( int, p->nObjs );
    p->pCandidate = ABC_CALLOC( unsigned char, p->nObjs );
    p->pFanStarts = ABC_ALLOC( int, p->nObjs + 1 );
    p->vFans = Vec_IntAlloc( 2 * Gia_ManAndNum( pAig ) + p->nRegs );
    for ( Id = 0; Id < p->nObjs; Id++ )
    {
        int Fan, k;
        p->pFanStarts[Id] = Vec_IntSize( p->vFans );
        Gia_ObjForEachFanoutStaticId( pAig, Id, Fan, k )
        {
            Gia_Obj_t * pFan = Gia_ManObj( pAig, Fan );
            if ( Gia_ObjIsAnd( pFan ) )
                Vec_IntPush( p->vFans, Fan );
            else if ( Gia_ObjIsRi( pAig, pFan ) )
                Vec_IntPush( p->vFans, p->nObjs + Gia_ObjRiToRoId( pAig, Fan ) );
        }
    }
    p->pFanStarts[p->nObjs] = Vec_IntSize( p->vFans );
    p->pSimRefs = ABC_CALLOC( int, (size_t)p->nSimFrames * p->nObjs );
    p->vActive = Vec_IntAlloc( 1000 );
    p->vChanged = Vec_IntAlloc( 1000 );
    p->vMembers = Vec_IntAlloc( 100 );
    p->vRoots = Vec_IntAlloc( 100 );
    p->vConstants = Vec_IntAlloc( 100 );
    p->vProven = Vec_StrAlloc( 1000 );
    p->vSeen = Vec_IntAlloc( 1000 );
    p->vPresence = Vec_IntAlloc( 1000 );
    p->vProgram = Vec_IntAlloc( 1000 );
    p->vCoreSims = Vec_WrdAlloc( 1000 );
    p->vJustify = Vec_IntAlloc( 1000 );
    p->vModel = Vec_IntAlloc( 1000 );
    p->vJustified = Vec_IntAlloc( 1000 );
    p->pSims = ABC_CALLOC( word, (size_t)p->nSimFrames * p->nObjs );
    p->pInputs = ABC_CALLOC( word, p->nRegs + p->nSimFrames * p->nPis );
    p->pPresence = ABC_CALLOC( word, p->nRegs + p->nSimFrames * p->nPis );
    Cec3_QueStart( &p->Update, 2 * nKeys );
    Cec3_QueStart( &p->Sim, p->nSimFrames * p->nObjs );
    Gia_ManSetPhase( pAig );
    Gia_ManForEachObj( pAig, pObj, i )
        p->pPhase[i] = pObj->fPhase;
    for ( i = 1; i < p->nObjs; i++ )
        if ( ( p->pCandidate[i] = Cec3_IsCandidate( p, i ) ) )
            for ( f = 0; f < p->nSimFrames; f++ )
                p->pSimRefs[f * p->nObjs + i]++;
    for ( f = p->nSimFrames - 1; f >= 0; f-- )
        for ( i = p->nObjs - 1; i > 0; i-- )
        {
            if ( !p->pSimRefs[f * p->nObjs + i] )
                continue;
            pObj = Gia_ManObj( pAig, i );
            if ( Gia_ObjIsAnd( pObj ) )
            {
                p->pSimRefs[f * p->nObjs + Gia_ObjFaninId0( pObj, i )]++;
                p->pSimRefs[f * p->nObjs + Gia_ObjFaninId1( pObj, i )]++;
            }
            else if ( Gia_ObjIsRo( pAig, pObj ) && f )
            {
                pObj = Gia_ObjRoToRi( pAig, pObj );
                p->pSimRefs[( f - 1 ) * p->nObjs + Gia_ObjFaninId0p( pAig, pObj )]++;
            }
        }
    Gia_ManForEachClass( pAig, i )
    {
        Prev = 0;
        Gia_ClassForEachObj( pAig, i, Id )
        {
            p->pPrev[Id] = Prev;
            Prev = Id;
        }
        p->pPrev[i] = Prev;
    }
    for ( i = 0; i < p->nSimFrames * p->nObjs; i++ )
        p->nSimLive += p->pSimRefs[i] != 0;
    Cec3_CoreStart( p );
    for ( i = p->nRegs; i < p->nRegs + p->nSimFrames * p->nPis; i++ )
        p->pInputs[i] = Cec3_RandomWord() & ~(word)1;
    for ( f = 0; f < p->nSimFrames; f++ )
        Gia_ManForEachObj1( pAig, pObj, i )
        {
            if ( Gia_ObjIsCo( pObj ) || !p->pSimRefs[f * p->nObjs + i] )
                continue;
            {
                int a, b;
                if ( Gia_ObjIsAnd( pObj ) )
                {
                    a = 2 * ( f * p->nObjs + Gia_ObjFaninId0( pObj, i ) ) + Gia_ObjFaninC0( pObj );
                    b = 2 * ( f * p->nObjs + Gia_ObjFaninId1( pObj, i ) ) + Gia_ObjFaninC1( pObj );
                }
                else if ( Gia_ObjIsPi( pAig, pObj ) )
                    a = -( p->nRegs + f * p->nPis + Gia_ObjCioId( pObj ) + 1 ), b = 0;
                else if ( !f )
                    a = -( Gia_ObjCioId( pObj ) - p->nPis + 1 ), b = 0;
                else
                {
                    Gia_Obj_t * pRi = Gia_ObjRoToRi( pAig, pObj );
                    a = 2 * ( ( f - 1 ) * p->nObjs + Gia_ObjFaninId0p( pAig, pRi ) ) + Gia_ObjFaninC0( pRi );
                    b = -1;
                }
                Vec_IntPushThree( p->vProgram, f * p->nObjs + i, a, b );
            }
            p->pSims[f * p->nObjs + i] = Cec3_SimValue( p, i, f );
            if ( Cec3_IsCandidate( p, i ) )
                Vec_IntPush( p->vChanged, f * p->nObjs + i );
        }
    Cec3_Refine( p );
    return p;
}
/**Function*************************************************************

  Synopsis    [Releases the correspondence manager and its core.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_Stop( Cec3_Man_t * p )
{
    if ( p->pStats )
    {
        if ( p->pSat4 )
            Cec4_SatCollect( p->pSat4, p->pStats );
        p->pStats->nSplits = p->nSplits;
        p->pStats->nUnknown = p->nUnknown;
        p->pStats->nBatches = p->nBatches;
    }
    if ( p->pSat4 )
        Cec4_SatStop( p->pSat4 );
    Vec_IntFree( p->vSides );
    Vec_IntFree( p->vBuiltSides );
    Vec_IntFree( p->vConditional );
    Vec_IntFree( p->vProofOffsets );
    Vec_IntFree( p->vProofDeps );
    Vec_IntFree( p->vProofLits );
    ABC_FREE( p->pProofUsers );
    ABC_FREE( p->pSideLits );
    Vec_StrFree( p->vSidePresent );
    if ( p->pSat )
        Cbs_ManStop( p->pSat );
    Gia_ManStop( p->pCore );
    ABC_FREE( p->pRaw );
    ABC_FREE( p->pSpec );
    ABC_FREE( p->pPrev );
    ABC_FREE( p->pPhase );
    ABC_FREE( p->pActive );
    ABC_FREE( p->pHard );
    ABC_FREE( p->pClassMark );
    ABC_FREE( p->pSims );
    ABC_FREE( p->pInputs );
    ABC_FREE( p->pPresence );
    ABC_FREE( p->pSimRefs );
    ABC_FREE( p->pCandidate );
    ABC_FREE( p->pFanStarts );
    Vec_IntFree( p->vFans );
    Vec_IntFree( p->vRemap );
    ABC_FREE( p->pHash );
    Vec_IntFree( p->vProgram );
    Vec_WrdFree( p->vCoreSims );
    Vec_IntFree( p->vJustify );
    Vec_IntFree( p->vModel );
    Vec_IntFree( p->vJustified );
    Vec_IntFree( p->vActive );
    Vec_IntFree( p->vChanged );
    Vec_IntFree( p->vMembers );
    Vec_IntFree( p->vRoots );
    Vec_IntFree( p->vConstants );
    ABC_FREE( p->pSort );
    Vec_StrFree( p->vProven );
    Vec_IntFree( p->vSeen );
    Vec_IntFree( p->vPresence );
    Cec3_QueStop( &p->Update );
    Cec3_QueStop( &p->Sim );
    ABC_FREE( p );
}
/**Function*************************************************************

  Synopsis    [Constructs one candidate mismatch obligation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_Root( Cec3_Man_t * p, int Key, int * pTarget )
{
    int Id = Key % p->nObjs, f = Key / p->nObjs, Repr = Gia_ObjRepr( p->pAig, Id ), Next, a, b;
    *pTarget = Id;
    if ( p->fBase )
    {
        if ( Repr == GIA_VOID )
            return 0;
        a = Repr ? Cec3_Raw( p, Repr, f ) ^ p->pPhase[Repr] : 0;
        b = Cec3_Raw( p, Id, f ) ^ p->pPhase[Id];
        return Cec3_HashXor( p, a, b );
    }
    if ( Repr == 0 )
        return Cec3_Raw( p, Id, f ) ^ p->pPhase[Id];
    Next = Gia_ObjNext( p->pAig, Id );
    if ( !Next )
        Next = Repr;
    if ( Next == GIA_VOID )
        return 0;
    *pTarget = Next;
    a = Cec3_Raw( p, Id, f ) ^ p->pPhase[Id];
    b = Cec3_Raw( p, Next, f ) ^ p->pPhase[Next];
    return Cec3_HashAnd( p, a, b ^ 1 );
}
// Immutable core nodes need random simulation only once.  A witnessed
// root is already SAT; justify that witness to a sparse input cube rather
// than asking the SAT solver to rediscover it.
/**Function*************************************************************

  Synopsis    [Simulates newly appended speculative core nodes.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_CoreSimulate( Cec3_Man_t * p )
{
    int Id;
    for ( Id = Vec_WrdSize( p->vCoreSims ); Id < Gia_ManObjNum( p->pCore ); Id++ )
    {
        Gia_Obj_t * pObj = Gia_ManObj( p->pCore, Id );
        word Value;
        if ( !Id )
            Value = 0;
        else if ( Gia_ObjIsCi( pObj ) )
            Value = Cec3_RandomWord();
        else
            Value = ( Vec_WrdEntry( p->vCoreSims, Gia_ObjFaninId0( pObj, Id ) ) ^ -(word)Gia_ObjFaninC0( pObj ) ) &
                    ( Vec_WrdEntry( p->vCoreSims, Gia_ObjFaninId1( pObj, Id ) ) ^ -(word)Gia_ObjFaninC1( pObj ) );
        Vec_WrdPush( p->vCoreSims, Value );
    }
    Vec_IntFillExtra( p->vJustified, Gia_ManObjNum( p->pCore ), 0 );
}
/**Function*************************************************************

  Synopsis    [Justifies a simulated SAT witness to a sparse input cube.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_CoreWitness( Cec3_Man_t * p, int Lit, Vec_Int_t * vAssumps )
{
    word Value = Vec_WrdEntry( p->vCoreSims, Abc_Lit2Var( Lit ) ) ^ -(word)Abc_LitIsCompl( Lit );
    int Bit, Id, i, Assump;
    if ( vAssumps )
        Vec_IntForEachEntry( vAssumps, Assump, i )
            Value &= Vec_WrdEntry(p->vCoreSims, Abc_Lit2Var(Assump)) ^ -(word)Abc_LitIsCompl(Assump);
    if ( !Value )
        return 0;
    Bit = Cec3_FirstBit( Value );
    if ( p->JustifyStamp == INT_MAX )
    {
        Vec_IntFill( p->vJustified, Vec_IntSize( p->vJustified ), 0 );
        p->JustifyStamp = 0;
    }
    p->JustifyStamp++;
    Vec_IntClear( p->vJustify );
    Vec_IntClear( p->vModel );
    Vec_IntPush( p->vJustify, Abc_Lit2Var( Lit ) );
    if ( vAssumps )
        Vec_IntForEachEntry( vAssumps, Assump, i )
            Vec_IntPush( p->vJustify, Abc_Lit2Var(Assump) );
    while ( Vec_IntSize( p->vJustify ) )
    {
        Gia_Obj_t * pObj;
        int a, b, Val;
        Id = Vec_IntPop( p->vJustify );
        if ( !Id || Vec_IntEntry( p->vJustified, Id ) == p->JustifyStamp )
            continue;
        Vec_IntWriteEntry( p->vJustified, Id, p->JustifyStamp );
        pObj = Gia_ManObj( p->pCore, Id );
        Val = ( Vec_WrdEntry( p->vCoreSims, Id ) >> Bit ) & 1;
        if ( Gia_ObjIsCi( pObj ) )
        {
            Vec_IntPush( p->vModel, Abc_Var2Lit( Gia_ObjCioId( pObj ), !Val ) );
            continue;
        }
        a = Gia_ObjFaninId0( pObj, Id );
        b = Gia_ObjFaninId1( pObj, Id );
        if ( Val )
        {
            Vec_IntPush( p->vJustify, a );
            Vec_IntPush( p->vJustify, b );
        }
        else if ( !( ( ( Vec_WrdEntry( p->vCoreSims, a ) >> Bit ) & 1 ) ^ Gia_ObjFaninC0( pObj ) ) )
            Vec_IntPush( p->vJustify, a );
        else
            Vec_IntPush( p->vJustify, b );
    }
    p->nSimSat++;
    return 1;
}
/**Function*************************************************************

  Synopsis    [Materializes a selected induction hypothesis in the shared core.]

  Description [Only selected hypotheses and dependencies of cached proofs
  need a mismatch gate. The endpoint cones are immutable within a round.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_SideBuild( void * pData, int Key )
{
    Cec3_Man_t * p = (Cec3_Man_t *)pData;
    int a = Cec3_Raw( p, Key % p->nObjs, Key / p->nObjs );
    int b = Cec3_Spec( p, Key % p->nObjs, Key / p->nObjs );
    if ( p->pSideLits[Key] < 0 ) Vec_IntPush( p->vBuiltSides, Key );
    return p->pSideLits[Key] = Cec3_HashXor( p, a, b );
}

/**Function*************************************************************

  Synopsis    [Indexes existing endpoint cones without unrolling unused nodes.]

  Description [Records raw literal, substituted literal, mismatch, and key.
  A negative raw literal denotes an unbuilt member cone. Bounded mode
  indexes the existing representative cone and builds the member and
  mismatch only on selection. Full mode keeps the complete conjunction.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_SidePrepare( Cec3_Man_t * p, Vec_Int_t * vCare )
{
    int i, Care = 1;
    Vec_IntClear( p->vSides );
    if ( p->nSides >= -1 && p->nSides != 0 && !p->fBase )
    {
        int Id, f, a, b, Key, Repr;
        for ( f = 0; f < p->nFrames; f++ )
            for ( Id = 1; Id < p->nObjs; Id++ )
                if ( Gia_ObjRepr(p->pAig, Id) != GIA_VOID )
                {
                    Key = f * p->nObjs + Id;
                    Repr = Gia_ObjRepr( p->pAig, Id );
                    // Substitution redirects the member to this endpoint;
                    // its own raw cone normally does not exist yet.
                    if ( p->nSides >= 0 && p->pSpec[f * p->nObjs + Repr] < 0 ) continue;
                    a = p->nSides == -1 ? Cec3_Raw(p, Id, f) : p->pRaw[Key];
                    b = Cec3_Spec( p, Id, f );
                    if ( a == b ) continue;
                    Vec_IntPushTwo( p->vSides, a, b );
                    Vec_IntPushTwo( p->vSides, p->nSides == -1 ? Cec3_SideBuild(p, Key) : -1, Key );
                }
    }
    if ( p->nSides == -1 && Vec_IntSize(p->vSides) )
    {
        Vec_IntClear( vCare );
        for ( i = 2; i < Vec_IntSize(p->vSides); i += 4 )
            Vec_IntPush( vCare, Vec_IntEntry(p->vSides, i) ^ 1 );
        while ( Vec_IntSize(vCare) > 1 )
        {
            int Size = Vec_IntSize(vCare), k = 0;
            for ( i = 0; i + 1 < Size; i += 2 )
                Vec_IntWriteEntry( vCare, k++, Cec3_HashAnd(p, Vec_IntEntry(vCare, i), Vec_IntEntry(vCare, i + 1)) );
            if ( Size & 1 ) Vec_IntWriteEntry( vCare, k++, Vec_IntEntry(vCare, Size - 1) );
            Vec_IntShrink( vCare, k );
        }
        Care = Vec_IntEntry( vCare, 0 );
    }
    return Care;
}

/**Function*************************************************************

  Synopsis    [Retains proofs whose used hypotheses survived refinement.]

  Description [A class split may leave most side equalities unchanged.
  Recheck every user of a proof only when one of its actual assumptions
  disappears. Circuit literals are immutable for the lifetime of the core.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_ProofRefresh( Cec3_Man_t * p, int Care )
{
    int i, j, Lit, Key, Offset, Count, Size = 0;
    if ( !Vec_IntSize(p->vProofLits) )
    {
        p->nCondSplits = p->nSplits;
        return;
    }
    Vec_StrFill( p->vSidePresent, 2 * Gia_ManObjNum(p->pCore), 0 );
    Vec_StrWriteEntry( p->vSidePresent, Care, 1 );
    Vec_IntForEachEntry( p->vBuiltSides, Key, i )
        if ( Gia_ObjRepr(p->pAig, Key % p->nObjs) != GIA_VOID )
        {
            Lit = Cec3_SideBuild( p, Key ) ^ 1;
            Vec_StrFillExtra( p->vSidePresent, 2 * Gia_ManObjNum(p->pCore), 0 );
            Vec_StrWriteEntry( p->vSidePresent, Lit, 1 );
        }
    // Proof validity belongs to the literal, independently of its current
    // users. A key may switch proofs while the old proof stays in the cache.
    Vec_IntForEachEntry( p->vProofLits, Lit, i )
    {
        if ( Vec_StrEntry(p->vProven, Lit) == 2 )
        {
            Offset = Vec_IntEntry( p->vProofOffsets, Lit );
            assert( Offset > 0 );
            Count = Vec_IntEntry( p->vProofDeps, Offset );
            for ( j = 1; j <= Count; j++ )
                if ( !Vec_StrEntry(p->vSidePresent, Vec_IntEntry(p->vProofDeps, Offset + j)) )
                {
                    Vec_StrWriteEntry( p->vProven, Lit, 0 );
                    break;
                }
        }
        if ( Vec_StrEntry(p->vProven, Lit) == 2 )
            Vec_IntWriteEntry( p->vProofLits, Size++, Lit );
    }
    Vec_IntShrink( p->vProofLits, Size );
    Size = 0;
    for ( i = 0; i < Vec_IntSize(p->vConditional); i += 2 )
    {
        Key = Vec_IntEntry( p->vConditional, i );
        Lit = Vec_IntEntry( p->vConditional, i + 1 );
        if ( !Vec_StrEntry(p->vProven, Lit) )
        {
            p->pProofUsers[Key] = 0;
            Cec3_Activate( p, Key % p->nObjs, Key / p->nObjs );
        }
        else
        {
            p->pProofUsers[Key] = Size + 1;
            Vec_IntWriteEntry( p->vConditional, Size++, Key );
            Vec_IntWriteEntry( p->vConditional, Size++, Lit );
        }
    }
    Vec_IntShrink( p->vConditional, Size );
    p->nCondSplits = p->nSplits;
}

/**Function*************************************************************

  Synopsis    [Records at most one current conditional proof per obligation.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Cec3_ProofUser( Cec3_Man_t * p, int Key, int Lit )
{
    if ( p->pProofUsers[Key] )
        Vec_IntWriteEntry( p->vConditional, p->pProofUsers[Key], Lit );
    else
    {
        p->pProofUsers[Key] = Vec_IntSize(p->vConditional) + 1;
        Vec_IntPushTwo( p->vConditional, Key, Lit );
    }
}

/**Function*************************************************************

  Synopsis    [Refines candidates until all remaining obligations are proved.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_Run( Cec3_Man_t * p )
{
    Vec_Int_t * vWork = Vec_IntAlloc( 1000 ), * vLits = Vec_IntAlloc( 1000 ), * vTargets = Vec_IntAlloc( 1000 );
    Vec_Int_t * vStore = Vec_IntAlloc( 1000 ), * vFail = Vec_IntAlloc( 100 ), * vDefer = Vec_IntAlloc( 100 );
    Vec_Int_t * vCare = Vec_IntAlloc( 1000 );
    int i, Key, Lit, Target, Status, Pass, n, nItems, Care, StopAt, nModels, nDeferDone, fOk = 1;
    ABC_INT64_T nDeferred = 0;
    abctime clk;
    for ( p->nRounds = 0; p->nRounds < 100000; p->nRounds++ )
    {
        ABC_INT64_T nSplitsBefore = p->nSplits;
        if ( p->pPars->pFunc && ( (int ( * )( void * ))p->pPars->pFunc )( p->pPars->pData ) )
        {
            fOk = 0;
            break;
        }
        clk = Abc_Clock();
        if ( p->nCoreInitial && Gia_ManObjNum( p->pCore ) > (ABC_INT64_T)4 * p->nCoreInitial )
            Cec3_CoreStart( p );
        Cec3_Invalidate( p );
        if ( !Vec_IntSize(p->vActive) &&
             (p->nCondSplits == p->nSplits || !Vec_IntSize(p->vConditional)) )
            break;
        Care = p->nSides == -1 ? Cec3_SidePrepare( p, vCare ) : 1;
        if ( p->nSides >= -1 && p->nCondSplits != p->nSplits )
            Cec3_ProofRefresh( p, Care );
        if ( !Vec_IntSize( p->vActive ) )
            break;
        ABC_SWAP( Vec_Int_t *, vWork, p->vActive );
        Vec_IntClear( p->vActive );
        Vec_IntClear( vLits );
        Vec_IntClear( vTargets );
        Vec_IntClear( vStore );
        Vec_IntClear( vFail );
        Vec_IntForEachEntry( vWork, Key, i )
        {
            if ( !(i & 255) && p->pPars->pFunc &&
                 ( (int ( * )( void * ))p->pPars->pFunc )( p->pPars->pData ) )
            {
                fOk = 0;
                goto finish;
            }
            p->pActive[Key] = 0;
            Lit = Cec3_Root( p, Key, &Target );
            Vec_IntPush( vLits, Lit );
            Vec_IntPush( vTargets, Target );
        }
        if ( p->nSides >= 0 ) Care = Cec3_SidePrepare( p, vCare );
        if ( !p->nCoreInitial )
            p->nCoreInitial = Gia_ManObjNum( p->pCore );
        Vec_StrFillExtra( p->vProven, 2 * Gia_ManObjNum( p->pCore ), 0 );
        Vec_IntFillExtra( p->vSeen, 2 * Gia_ManObjNum( p->pCore ), 0 );
        if ( p->nSides >= -1 )
        {
            if ( !p->pSat4 )
                p->pSat4 = Cec4_SatStart( p->fBase ? 0 : p->nSides, p->pPars->nBTLimit );
            Cec3_CoreSimulate( p );
            Cec4_SatPrepare( p->pSat4, p->pCore, p->vSides, Care, p, Cec3_SideBuild );
            if ( !p->pSat )
            {
                p->pSat = Cbs_ManAlloc( p->pCore );
                Cbs_ManSetConflictNum( p->pSat, p->pPars->nBTLimit ?
                    Abc_MaxInt(1, Abc_MinInt(p->pPars->nBTLimit / 4, CEC3_PROBE_CONFLICTS)) : CEC3_PROBE_CONFLICTS );
            }
            Cbs_ManSyncCore( p->pSat );
        }
        else
        {
            if ( !p->pSat )
            {
                p->pSat = Cbs_ManAlloc( p->pCore );
                Cbs_ManSetConflictNum( p->pSat, p->pPars->nBTLimit );
            }
            Cbs_ManSyncCore( p->pSat );
        }
        if ( !p->pSat4 ) Cec3_CoreSimulate( p );
        p->tSrm += Abc_Clock() - clk;
        clk = Abc_Clock();
        p->SolveStamp++;
        Vec_IntClear( vDefer );
        StopAt = -1;
        nModels = 0;
        nDeferDone = 0;
        for ( Pass = 0; Pass < 2; Pass++ )
        {
            if ( Pass && ( Vec_IntSize( vStore ) || Vec_IntSize( vFail ) ) )
            {
                // Deferred roots stay active.  Mark only the replay-fallback
                // list: -1 means unattempted, not proved or failed.
                nDeferred += Vec_IntSize( vDefer );
                Vec_IntForEachEntry( vDefer, i, n )
                    Vec_IntWriteEntry( vLits, i, -1 );
                break;
            }
            nItems = Pass ? Vec_IntSize( vDefer ) : Vec_IntSize( vLits );
            for ( n = 0; n < nItems; n++ )
            {
                Vec_Int_t * vAssumps = NULL;
                int fConditional = 0, nConfs = 0;
                // A portfolio winner need not wait for the entire round.
                // The caller discards all candidate classes on interruption.
                if ( p->pPars->pFunc &&
                     ( (int ( * )( void * ))p->pPars->pFunc )( p->pPars->pData ) )
                {
                    fOk = 0;
                    goto finish;
                }
                i = Pass ? Vec_IntEntry( vDefer, n ) : n;
                if ( Pass ) nDeferDone = n + 1;
                Lit = Vec_IntEntry( vLits, i );
                if ( !Lit || Vec_StrEntry( p->vProven, Lit ) )
                {
                    // Every user of a conditional proof must be reactivated
                    // if a later split removes an induction hypothesis.
                    if ( Lit && Vec_StrEntry(p->vProven, Lit) == 2 )
                        Cec3_ProofUser( p, Vec_IntEntry(vWork, i), Lit );
                    p->nReuse++;
                    continue;
                }
                Key = Vec_IntEntry( vWork, i );
                Target = Vec_IntEntry( vTargets, i );
                if ( Lit == 1 )
                {
                    Vec_IntPush( vFail, Target );
                    continue;
                }
                Cec3_Activate( p, Key % p->nObjs, Key / p->nObjs );
                if ( Vec_IntEntry( p->vSeen, Lit ) == p->SolveStamp )
                {
                    p->nReuse++;
                    continue;
                }
                // A previous expensive UNSAT proof is only a scheduling hint,
                // never evidence about a changed cone.  Try other obligations
                // first for up to CEC3_DEFER_LIMIT first-pass skips since that
                // proof.  Counterexamples and timeouts keep the count; only a
                // new UNSAT proof resets it (hard) or clears it (cheap).
                if ( !Pass && p->pHard[Key] && p->pHard[Key] <= CEC3_DEFER_LIMIT )
                {
                    p->pHard[Key]++;
                    Vec_IntPush( vDefer, i );
                    continue;
                }
                Vec_IntWriteEntry( p->vSeen, Lit, p->SolveStamp );
                if ( p->pSat4 && Cec4_SatProven(p->pSat4, Lit) )
                    goto proved;
                // A stopped proof cannot certify any prefix of the classes.
                if ( p->pHooks && p->pHooks->pQuery && !p->pHooks->pQuery(p->pHooks->pData) )
                {
                    p->pHooks->fStopped = 1;
                    fOk = 0;
                    goto finish;
                }
                if ( p->pSat4 && !p->pHard[Key] && (!p->pPars->nBTLimit || p->pPars->nBTLimit >= 8) &&
                     !(Vec_WrdEntry(p->vCoreSims, Abc_Lit2Var(Lit)) ^ -(word)Abc_LitIsCompl(Lit)) )
                {
                    p->nProbe++;
                    Status = Vec_IntSize(p->vSides) ? Cbs_ManSolveNoModel( p->pSat, Gia_ObjFromLit(p->pCore, Lit) )
                                                   : Cbs_ManSolve( p->pSat, Gia_ObjFromLit(p->pCore, Lit) );
                    if ( p->pStats )
                        p->pStats->nSolves[Status == 1 ? 0 : Status == 0 ? 2 : 1]++;
                    nConfs = Cbs_ManReadConflictNum( p->pSat );
                    if ( Status == 1 )
                    {
                        p->nProbeUnsat++;
                        goto proved;
                    }
                    if ( Status == 0 && !Vec_IntSize(p->vSides) )
                    {
                        // With no side hypotheses the CBS cube refutes the
                        // same obligation, so a second solver call adds nothing.
                        Vec_Int_t * vModel = Cbs_ReadModel( p->pSat );
                        Vec_IntPush( vStore, Vec_IntSize(vModel) );
                        Vec_IntAppend( vStore, vModel );
                        p->nProbeSat++;
                        if ( ++nModels >= CEC3_BATCH_QUERIES )
                        {
                            StopAt = Pass ? Vec_IntSize(vLits) : i + 1;
                            goto replay;
                        }
                        continue;
                    }
                }
                if ( p->pSat4 )
                {
                    vAssumps = Cec4_SatSelect( p->pSat4, Lit );
                    Cec3_CoreSimulate( p );
                }
                if ( Cec3_CoreWitness(p, Lit, vAssumps) && (!p->pSat4 || !Cec4_SatRefine(p->pSat4)) )
                {
                    Vec_IntPush( vStore, Vec_IntSize( p->vModel ) );
                    Vec_IntAppend( vStore, p->vModel );
                    if ( p->pSat4 && ++nModels >= CEC3_BATCH_QUERIES )
                    {
                        StopAt = Pass ? Vec_IntSize(vLits) : i + 1;
                        goto replay;
                    }
                    continue;
                }
                p->nSat++;
                Status = p->pSat4 ? Cec4_SatSolve( p->pSat4, p->vModel, nConfs )
                                 : Cbs_ManSolve( p->pSat, Gia_ObjFromLit(p->pCore, Lit) );
                if ( p->pStats && !p->pSat4 )
                    p->pStats->nSolves[Status == 1 ? 0 : Status == 0 ? 2 : 1]++;
                if ( Status == 1 )
                {
                    fConditional = p->pSat4 && Cec4_SatConditional(p->pSat4);
                    nConfs = p->pSat4 ? Cec4_SatConflicts(p->pSat4) : Cbs_ManReadConflictNum(p->pSat);
proved:
                    Vec_StrWriteEntry( p->vProven, Lit, fConditional ? 2 : 1 );
                    p->pHard[Key] = nConfs >= CEC3_HARD_CONFLICTS;
                    if ( fConditional )
                    {
                        Vec_IntFillExtra( p->vProofOffsets, 2 * Gia_ManObjNum(p->pCore), 0 );
                        Vec_IntWriteEntry( p->vProofOffsets, Lit, Vec_IntSize(p->vProofDeps) );
                        Cec4_SatDependencies( p->pSat4, p->vProofDeps );
                        Vec_IntPush( p->vProofLits, Lit );
                        Cec3_ProofUser( p, Key, Lit );
                    }
                }
                else if ( Status == -1 )
                {
                    p->nUnknown++;
                    Vec_IntPush( vFail, Target );
                }
                else
                {
                    Vec_Int_t * vModel = p->pSat4 ? p->vModel : Cbs_ReadModel( p->pSat );
                    Vec_IntPush( vStore, Vec_IntSize( vModel ) );
                    Vec_IntAppend( vStore, vModel );
                    if ( p->pSat4 && ++nModels >= CEC3_BATCH_QUERIES )
                    {
                        StopAt = Pass ? Vec_IntSize(vLits) : i + 1;
                        goto replay;
                    }
                }
            }
        }
replay:
        if ( StopAt >= 0 )
        {
            // Unattempted obligations remain active. Replay may invalidate
            // their cones before the next round; they are not failed proofs.
            for ( i = StopAt; i < Vec_IntSize(vLits); i++ )
            {
                Key = Vec_IntEntry( vWork, i );
                Cec3_Activate( p, Key % p->nObjs, Key / p->nObjs );
                Vec_IntWriteEntry( vLits, i, -1 );
            }
            for ( n = nDeferDone; n < Vec_IntSize(vDefer); n++ )
                Vec_IntWriteEntry( vLits, Vec_IntEntry(vDefer, n), -1 );
        }
        p->tSat += Abc_Clock() - clk;
        clk = Abc_Clock();
        if ( Vec_IntSize( vStore ) )
            Cec3_Resimulate( p, vStore );
        Vec_IntForEachEntry( vFail, Target, i )
            Cec3_Remove( p, Target );
        // A SAT cube may expose an upstream speculative assumption instead
        // of its endpoint.  If replay changed nothing, drop an unresolved
        // endpoint conservatively; never interpret a failed replay as UNSAT.
        if ( Vec_IntSize( vStore ) && p->nSplits == nSplitsBefore )
        {
            p->nReplayFallback++;
            Vec_IntForEachEntry( vLits, Lit, i )
                if ( Lit > 0 && !Vec_StrEntry( p->vProven, Lit ) )
                    Cec3_Remove( p, Vec_IntEntry( vTargets, i ) );
        }
        p->tSim += Abc_Clock() - clk;
    }
    if ( p->nRounds == 100000 )
        fOk = 0;
finish:
    if ( p->pPars->fVerbose )
    {
        if ( p->pSat4 ) Cec4_SatPrint( p->pSat4 );
        if ( p->pSat4 ) Abc_Print( 1, "scorr4 CBS probe: tried=%lld proved=%lld refuted=%lld\n",
            (long long)p->nProbe, (long long)p->nProbeUnsat, (long long)p->nProbeSat );
        Abc_Print( 1, "%s replay: deferred=%lld batches=%d dense=%d unknown=%d fallback=%d witnessed=%lld\n",
                   p->nSides >= -1 ? "scorr4" : "scorr3", (long long)nDeferred, p->nBatches,
                   p->nDense, p->nUnknown, p->nReplayFallback, (long long)p->nSimSat );
        Abc_Print( 1,
                   "%s %s: rounds=%d rebuilds=%d sat=%lld reuse=%lld invalidated=%lld sim-updates=%lld  "
                   "srm=%.3f sat=%.3f sim=%.3f sec\n",
                   p->nSides >= -1 ? "scorr4" : "scorr3", p->fBase ? "base" : "step", p->nRounds, p->nRebuilds - 1, (long long)p->nSat, (long long)p->nReuse,
                   (long long)p->nUpdates, (long long)p->nSimUpdates, Cec3_Seconds( p->tSrm ),
                   Cec3_Seconds( p->tSat ), Cec3_Seconds( p->tSim ) );
    }
    Vec_IntFree( vWork );
    Vec_IntFree( vLits );
    Vec_IntFree( vTargets );
    Vec_IntFree( vStore );
    Vec_IntFree( vFail );
    Vec_IntFree( vDefer );
    Vec_IntFree( vCare );
    return fOk;
}

// The checker deliberately reconstructs obligations through the established
// nonincremental builders, independently of the new cache and work queues.
/**Function*************************************************************

  Synopsis    [Independently audits the final base and step obligations.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_Check( Gia_Man_t * pAig, Cec_ParCor_t * pPars )
{
    extern Gia_Man_t * Gia_ManCorrSpecReduceInit( Gia_Man_t *, int, int, int, Vec_Int_t **, int );
    int Phase, Status, Out;
    for ( Phase = 0; Phase < 2; Phase++ )
    {
        Vec_Int_t * vPairs = NULL, * vCex = NULL;
        Vec_Str_t * vStatus = NULL;
        Gia_Man_t * pSrm = Phase ? Gia_ManCorrSpecReduce( pAig, pPars->nFrames, 1, &vPairs, 1, NULL )
                                 : Gia_ManCorrSpecReduceInit( pAig, pPars->nFrames, 0, 1, &vPairs, 1 );
        Status = Cec_ManCorrKissatCertify( pSrm, vPairs, &vCex, &vStatus, &Out, 0 );
        Abc_Print( 1, "scorr3 audit %s: %s\n", Phase ? "step" : "base",
                   Status == 1   ? "PASS"
                   : Status == 0 ? "FAIL"
                                 : "UNKNOWN" );
        Gia_ManStop( pSrm );
        Vec_IntFree( vPairs );
        Vec_IntFree( vCex );
        Vec_StrFree( vStatus );
        if ( Status != 1 )
            return 0;
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Compares flat signatures using portable wide loads.]

  Description [memcpy permits unsigned-word storage without alignment or
  aliasing assumptions; equal-polarity signatures use the library memcmp.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int Cec3_InitialEqual( unsigned * a, unsigned * b, int nWords )
{
    int i;
    if ( !((a[0] ^ b[0]) & 1) ) return !memcmp(a, b, sizeof(unsigned) * nWords);
    for ( i = 0; i + 1 < nWords; i += 2 )
    {
        word x, y;
        memcpy( &x, a + i, sizeof(word) );
        memcpy( &y, b + i, sizeof(word) );
        if ( x != ~y ) return 0;
    }
    return i == nWords || a[i] == ~b[i];
}

/**Function*************************************************************

  Synopsis    [Partitions a splitting simulation class in expected linear time.]

  Description [The first member of each signature group is its smallest ID.
  Open addressing only selects storage slots, so collisions do not affect
  class contents or ordering. Stable classes use the original linear scan.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_InitialRefine( Cec_ManSim_t * p, int Head, Vec_Int_t * vBins )
{
    extern int Cec_ManSimClassRefineOne( Cec_ManSim_t *, int );
    extern int Cec_ManSimCompareEqual( unsigned *, unsigned *, int );
    unsigned * pValues = p->pMems + 1;
    unsigned * pHead = pValues + p->pSimInfo[Head];
    int Count = 0, Id, Next, Size = 0, nBins = 16, Slot, Repr, * pBins;
    if ( vBins == NULL )
    {
        return Cec_ManSimClassRefineOne( p, Head );
    }
    Gia_ClassForEachObj1( p->pAig, Head, Id )
        if ( !Cec3_InitialEqual(pHead, pValues + p->pSimInfo[Id], p->nWords) ) break;
    if ( !Id ) return 0;
    Gia_ClassForEachObj( p->pAig, Head, Id ) Size++;
    if ( Size <= 8 )
    {
        return Cec_ManSimClassRefineOne( p, Head );
    }
    while ( nBins < 2 * Size ) nBins *= 2;
    Vec_IntFill( vBins, 2 * nBins, 0 );
    pBins = Vec_IntArray( vBins );
    for ( Id = Head; Id; Id = Next )
    {
        unsigned * pSig = pValues + p->pSimInfo[Id];
        Next = Gia_ObjNext( p->pAig, Id );
        Gia_ObjSetNext( p->pAig, Id, 0 );
        Slot = Cec_ManSimHashKey( pSig, p->nWords, nBins );
        while ( (Repr = pBins[2 * Slot]) &&
                !Cec3_InitialEqual(pSig, pValues + p->pSimInfo[Repr], p->nWords) )
            Slot = (Slot + 1) & (nBins - 1);
        if ( Repr )
        {
            Gia_ObjSetRepr( p->pAig, Id, Repr );
            Gia_ObjSetNext( p->pAig, pBins[2 * Slot + 1], Id );
        }
        else
        {
            Count++;
            pBins[2 * Slot] = Id;
            Gia_ObjSetRepr( p->pAig, Id, GIA_VOID );
        }
        pBins[2 * Slot + 1] = Id;
    }
    return Count - 1;
}

// Initial simulation uses fixed slices instead of allocating and releasing
// a simulation record at every gate in every round.  The established class
// comparison and splitting routines read these slices through pSimInfo.
/**Function*************************************************************

  Synopsis    [Performs one initial simulation and refinement round.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_InitialRound( Cec_ManSim_t * p, Vec_Int_t * vBins )
{
    extern int Cec_ManSimCompareConst( unsigned *, int );
    extern int Cec_ManSimClassRefineOne( Cec_ManSim_t *, int );
    Gia_Obj_t * pObj;
    int i, w, k, Size, nChanges = 0, * pTable;
    unsigned * pValues = p->pMems + 1;
    Vec_IntClear( p->vRefinedC );
    Gia_ManForEachObj1( p->pAig, pObj, i )
    {
        unsigned * pRes = pValues + p->pSimInfo[i];
        if ( Gia_ObjIsCi( pObj ) )
        {
            assert( pRes == Vec_PtrEntry( p->vCiSimInfo, Gia_ObjCioId( pObj ) ) );
            pRes[0] &= ~1u;
        }
        else if ( Gia_ObjIsCo( pObj ) )
        {
            unsigned * pInput = pValues + p->pSimInfo[Gia_ObjFaninId0( pObj, i )];
            unsigned Mask = -(unsigned)Gia_ObjFaninC0( pObj );
            if ( p->vCoSimInfo && Gia_ObjIsRi( p->pAig, pObj ) )
            {
                unsigned * pOutput = (unsigned *)Vec_PtrEntry( p->vCoSimInfo, Gia_ObjCioId( pObj ) );
                for ( w = 0; w < p->nWords; w++ )
                    pOutput[w] = pInput[w] ^ Mask;
            }
            continue;
        }
        else
        {
            unsigned * a = pValues + p->pSimInfo[Gia_ObjFaninId0( pObj, i )];
            unsigned * b = pValues + p->pSimInfo[Gia_ObjFaninId1( pObj, i )];
            unsigned Mask0 = -(unsigned)Gia_ObjFaninC0( pObj );
            unsigned Mask1 = -(unsigned)Gia_ObjFaninC1( pObj );
            w = 0;
            if ( vBins )
                for ( ; w + 1 < p->nWords; w += 2 )
                {
                    word x, y, z;
                    memcpy( &x, a + w, sizeof(word) );
                    memcpy( &y, b + w, sizeof(word) );
                    z = (x ^ -(word)Gia_ObjFaninC0(pObj)) & (y ^ -(word)Gia_ObjFaninC1(pObj));
                    memcpy( pRes + w, &z, sizeof(word) );
                }
            for ( ; w < p->nWords; w++ )
                pRes[w] = ( a[w] ^ Mask0 ) & ( b[w] ^ Mask1 );
        }
        if ( Gia_ObjIsConst( p->pAig, i ) && !Cec_ManSimCompareConst( pRes, p->nWords ) )
            Vec_IntPush( p->vRefinedC, i );
        if ( Gia_ObjIsTail( p->pAig, i ) )
            nChanges += Cec3_InitialRefine( p, Gia_ObjRepr(p->pAig, i), vBins );
    }
    if ( !Vec_IntSize( p->vRefinedC ) )
        return nChanges;
    // Match the existing candidate-constant partition, including its order,
    // without the recyclable-memory bookkeeping attached to each member.
    Size = Abc_PrimeCudd( 100 + Vec_IntSize( p->vRefinedC ) / 3 );
    pTable = ABC_CALLOC( int, Size );
    Vec_IntForEachEntry( p->vRefinedC, i, k )
    {
        int Key = Cec_ManSimHashKey( pValues + p->pSimInfo[i], p->nWords, Size );
        if ( !pTable[Key] )
            Gia_ObjSetRepr( p->pAig, i, GIA_VOID );
        else
        {
            int Repr = Gia_ObjRepr( p->pAig, pTable[Key] );
            Gia_ObjSetNext( p->pAig, pTable[Key], i );
            Gia_ObjSetRepr( p->pAig, i, Repr == GIA_VOID ? pTable[Key] : Repr );
        }
        pTable[Key] = i;
    }
    Vec_IntForEachEntry( p->vRefinedC, i, k )
        if ( Gia_ObjIsHead( p->pAig, i ) )
            Cec3_InitialRefine( p, i, vBins );
    nChanges += Vec_IntSize(p->vRefinedC);
    ABC_FREE( pTable );
    return nChanges;
}
/**Function*************************************************************

  Synopsis    [Creates initial candidate classes using flat simulation storage.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Cec3_InitialClasses( Cec_ManSim_t * p, int fFast, Vec_Bit_t * vSelect )
{
    extern void Cec_ManSimCreateInfo( Cec_ManSim_t *, Vec_Ptr_t *, Vec_Ptr_t * );
    Gia_Obj_t * pObj;
    Vec_Int_t * vBins;
    int i, Round, nStable = 0, nWords = p->pPars->nWords;
    ABC_INT64_T nSize = (ABC_INT64_T)nWords * Gia_ManObjNum( p->pAig ) + 1;
    if ( p->pAig->nSimWords || nWords < 1 || nSize > INT_MAX )
        return 0;
    vBins = fFast ? Vec_IntAlloc(1000) : NULL;
    assert( p->pMems == NULL );
    p->pMems = ABC_CALLOC( unsigned, (size_t)nSize );
    p->pAig->pReprs = ABC_CALLOC( Gia_Rpr_t, Gia_ManObjNum( p->pAig ) );
    p->pAig->pNexts = ABC_CALLOC( int, Gia_ManObjNum( p->pAig ) );
    Gia_ManCreateValueRefs( p->pAig );
    Gia_ManForEachObj( p->pAig, pObj, i )
    {
        p->pSimInfo[i] = i * nWords;
        Gia_ObjSetRepr( p->pAig, i, Gia_ObjIsAnd(pObj) && (!vSelect || Vec_BitEntry(vSelect, i)) ? 0 : GIA_VOID );
    }
    // These vectors own only pointer arrays; pMems owns the values.
    // Input generation and register carry address the flat slices directly.
    // Primary outputs are not read during candidate generation.
    Vec_PtrFree( p->vCiSimInfo );
    p->vCiSimInfo = Vec_PtrAlloc( Gia_ManCiNum(p->pAig) );
    Gia_ManForEachCi( p->pAig, pObj, i )
        Vec_PtrPush( p->vCiSimInfo, p->pMems + 1 + p->pSimInfo[Gia_ObjId(p->pAig, pObj)] );
    if ( p->vCoSimInfo )
    {
        Vec_PtrFree( p->vCoSimInfo );
        p->vCoSimInfo = Vec_PtrAlloc( Gia_ManCoNum(p->pAig) );
        Gia_ManForEachCo( p->pAig, pObj, i )
            Vec_PtrPush( p->vCoSimInfo, Gia_ObjIsRi(p->pAig, pObj) ?
                p->pMems + 1 + p->pSimInfo[Gia_ObjId(p->pAig, pObj)] : NULL );
    }
    Gia_ManForEachRo( p->pAig, pObj, i )
        if ( pObj->Value && (!vSelect || Vec_BitEntry(vSelect, Gia_ObjId(p->pAig, pObj))) )
            Gia_ObjSetRepr( p->pAig, Gia_ObjId( p->pAig, pObj ), 0 );
    p->nWords = 1;
    for ( ;; )
    {
        for ( Round = 0; Round < 4; Round++ )
        {
            Cec_ManSimCreateInfo( p, p->vCiSimInfo, p->vCoSimInfo );
            Cec3_InitialRound( p, vBins );
        }
        if ( p->nWords > ( nWords - 1 ) / 2 )
            break;
        p->nWords = 2 * p->nWords + 1;
    }
    p->nWords = nWords;
    for ( Round = 0; Round < p->pPars->nRounds; Round++ )
    {
        Cec_ManSimCreateInfo( p, p->vCiSimInfo, p->vCoSimInfo );
        if ( Cec3_InitialRound(p, vBins) ) nStable = 0;
        else if ( fFast && p->pPars->nNonRefines > 0 && ++nStable >= p->pPars->nNonRefines ) break;
    }
    Vec_IntFreeP( &vBins );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Proves signal correspondences before reduction and cleanup.]

  Description [On success the input owns the surviving classes in its
  original numbering. Optional statistics have two entries, base and
  induction. A failed or interrupted run leaves no candidate classes.]

  SideEffects [Replaces the input's equivalence data. Uses GIA scratch.]

  SeeAlso     [Cec_ManLSCorrespondenceShared]

***********************************************************************/
int Cec_ManCorProve( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int nSides, Cec_CorStats_t * pStats, Cec_CorHooks_t * pHooks )
{
    Cec_ParSim_t SimPars;
    Cec_ManSim_t * pSim;
    Cec3_Man_t * p;
    int fOwnFanout = pAig->vFanout == NULL, fOk;
    const char * pName = nSides >= -1 ? "scorr4" : "scorr3";
    Vec_Bit_t * vSelect = pHooks ? pHooks->vCandidates : NULL;
    if ( pStats )
        memset( pStats, 0, 2 * sizeof(Cec_CorStats_t) );
    if ( pHooks )
        pHooks->fStopped = 0;
    // Vec_BitStart rounds the bit count up to a word boundary.
    if ( vSelect && Vec_BitSize(vSelect) < Gia_ManObjNum(pAig) )
        return 0;
    // Representatives have the lowest object ID in their class.  Putting
    // CIs first ensures a register can only map to a register or constant
    // during counterexample replay.  Reject before modifying the input.
    if ( !Gia_ManIsNormalized( pAig ) )
    {
        Abc_Print( -1, "%s: normalize the AIG (CIs first, COs last) before correspondence.\n", pName );
        return 0;
    }
    if ( Gia_ManXorNum(pAig) || Gia_ManMuxNum(pAig) || Gia_ManBufNum(pAig) )
    {
        Abc_Print( -1, "%s: expand XORs, MUXes, and buffers into an AND/inverter graph first.\n", pName );
        return 0;
    }
    if ( pPars->nFrames < 1 || 3 * ( (ABC_INT64_T)pPars->nFrames + 2 ) * Gia_ManObjNum( pAig ) > INT_MAX - 64 )
    {
        Abc_Print( -1, "%s: timeframe/object count exceeds indexing capacity.\n", pName );
        return 0;
    }
    ABC_FREE( pAig->pReprs );
    ABC_FREE( pAig->pNexts );
    Gia_ManRandom( 1 );
    Cec_ManSimSetDefaultParams( &SimPars );
    SimPars.nWords = pPars->nWords;
    SimPars.nFrames = pPars->nFrames;
    SimPars.fSeqSimulate = 1;
    pSim = Cec_ManSimStart( pAig, &SimPars );
    if ( !Cec3_InitialClasses( pSim, nSides >= -1, vSelect ) )
    {
        if ( vSelect )
        {
            Cec_ManSimStop( pSim );
            return 0;
        }
        Cec_ManSimClassesPrepare( pSim, -1 );
        Cec_ManSimClassesRefine( pSim );
    }
    Cec_ManSimStop( pSim );
    if ( fOwnFanout )
        Gia_ManStaticFanoutStart( pAig );
    p = Cec3_Start( pAig, pPars, 1, nSides );
    p->pStats = pStats;
    p->pHooks = pHooks;
    fOk = Cec3_Run( p );
    Cec3_Stop( p );
    if ( fOk )
    {
        p = Cec3_Start( pAig, pPars, 0, nSides );
        p->pStats = pStats ? pStats + 1 : NULL;
        p->pHooks = pHooks;
        fOk = Cec3_Run( p );
        Cec3_Stop( p );
    }
    if ( fOwnFanout )
        Gia_ManStaticFanoutStop( pAig );
    if ( fOk && pPars->fKissatCert )
        fOk = nSides >= -1 ? Cec4_Check( pAig, pPars ) : Cec3_Check( pAig, pPars );
    if ( !fOk )
    {
        ABC_FREE( pAig->pReprs );
        ABC_FREE( pAig->pNexts );
        if ( (!pHooks || !pHooks->fStopped) && (pPars->fVerbose || !pPars->pFunc) )
            Abc_Print( -1, "%s: no reduction returned.\n", pName );
        return 0;
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Computes signal correspondence with persistent speculative reduction.]

  Description [The scorr commands default to their original replay and cleanup.]

  SideEffects []

  SeeAlso     [Cec_ManCorProve]

***********************************************************************/
Gia_Man_t * Cec_ManLSCorrespondenceShared( Gia_Man_t * pAig, Cec_ParCor_t * pPars, int nSides )
{
    extern Gia_Man_t * Gia_ManCorrReduce( Gia_Man_t * );
    Gia_Man_t * pNew, * pTemp;
    Gia_Obj_t * pObj;
    int i;
    const char * pName = nSides >= -1 ? "scorr4" : "scorr3";
    abctime clk = Abc_Clock();
    if ( !Cec_ManCorProve( pAig, pPars, nSides, NULL, NULL ) )
        return NULL;
    pTemp = Gia_ManCorrReduce( pAig );
    pTemp->nConstrs = pAig->nConstrs;
    pNew = Gia_ManSeqCleanup( pTemp );
    // Reduction preserves CI/CO order; cleanup leaves the surviving-object
    // map in Value.  Use that map for register names as well as PI/PO names.
    if ( pAig->vNamesIn )
    {
        pNew->vNamesIn = Vec_PtrAlloc( Gia_ManCiNum( pNew ) );
        Gia_ManForEachCi( pTemp, pObj, i )
            if ( ~pObj->Value )
                Vec_PtrPush( pNew->vNamesIn, i < Vec_PtrSize( pAig->vNamesIn )
                                                 ? Abc_UtilStrsav( (char *)Vec_PtrEntry( pAig->vNamesIn, i ) )
                                                 : NULL );
    }
    if ( pAig->vNamesOut )
    {
        pNew->vNamesOut = Vec_PtrAlloc( Gia_ManCoNum( pNew ) );
        Gia_ManForEachCo( pTemp, pObj, i )
            if ( ~pObj->Value )
                Vec_PtrPush( pNew->vNamesOut, i < Vec_PtrSize( pAig->vNamesOut )
                                                  ? Abc_UtilStrsav( (char *)Vec_PtrEntry( pAig->vNamesOut, i ) )
                                                  : NULL );
    }
    Gia_ManStop( pTemp );
    if ( pPars->fVerbose )
        Abc_Print( 1, "%s: ANDs %d -> %d  registers %d -> %d  total=%.3f sec\n", pName, Gia_ManAndNum( pAig ),
                   Gia_ManAndNum( pNew ), Gia_ManRegNum( pAig ), Gia_ManRegNum( pNew ),
                   Cec3_Seconds( Abc_Clock() - clk ) );
    return pNew;
}

/**Function*************************************************************

  Synopsis    [Runs the original lazy correspondence engine with CBS.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Cec_ManLSCorrespondence3( Gia_Man_t * pAig, Cec_ParCor_t * pPars )
{
    return Cec_ManLSCorrespondenceShared( pAig, pPars, -2 );
}

////////////////////////////////////////////////////////////////////////
///                           END OF FILE                            ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
