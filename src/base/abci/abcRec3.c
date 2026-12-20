/**CFile****************************************************************

  FileName    [abcRec2.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Network and node package.]

  Synopsis    [Record of semi-canonical AIG subgraphs.]

  Author      [Allan Yang, Alan Mishchenko]
  
  Affiliation [Fudan University in Shanghai, UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: abcRec.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include "base/abc/abc.h"
#include "map/if/if.h"
#include "bool/kit/kit.h"
#include "aig/gia/giaAig.h"
#include "misc/vec/vecMem.h"
#include "opt/dau/dau.h"
#include "misc/util/utilTruth.h"
#include "base/main/main.h"
#include "bool/lms/lmsInt.h"
#include <limits.h>

ABC_NAMESPACE_IMPL_START

#define LMS_VAR_MAX    16  // LMS_VAR_MAX >= 6
#define LMS_MAX_WORD  (1<<(LMS_VAR_MAX-6))
//#define LMS_USE_OLD_FORM

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

/*
    This LMS manager can be used in two modes:
        - library constuction
        - AIG level minimization
    To switch from library construction to AIG level minimization
    LSM manager should be restarted by dumping GIA (rec_dump3 <file>.aig) 
    and starting LMS manager again (rec_start3 <file>.aig).
*/

// Bounded direct-mapped cache for cut collection and six-input mapping.
// Collisions evict entries; full keys are checked before reusing anything.
typedef struct Lms_TargetCanon_t_
{
    word Truth;
    int Id;
    unsigned Phase;
    char Perm[6];
    unsigned char nLeaves;
} Lms_TargetCanon_t;
typedef struct Lms_TargetProfile_t_ Lms_TargetProfile_t;
struct Lms_TargetProfile_t_ { word Key; int Po; };
#define LMS_TARGET_CACHE_SIZE (1 << 17)

typedef struct Lms_Man_t_ Lms_Man_t;
struct Lms_Man_t_
{
    // parameters
    int               nVars;        // the number of variables
    int               nWords;       // the number of TT words
    int               nCuts;        // the max number of cuts to use
    int               fFuncOnly;    // record only functions
    int               fLibConstr;   // this manager is used for library construction
    // internal data for library construction
    Gia_Man_t *       pGia;         // the record
    Gia_Man_t *       pGiaNative;   // private native-XOR target library only
    Vec_Mem_t *       vTtMem;       // truth table memory and hash table
//    Vec_Mem_t *       vTtMem2;      // truth table memory and hash table
    Vec_Int_t *       vTruthIds;    // truth table IDs of each PO
    // internal data for AIG level minimization (allocated the first time it is called)
    Vec_Int_t *       vTruthPo;     // first PO where this canonicized truth table was seen
    Vec_Wrd_t *       vDelays;      // pin-to-pin delays of each PO
    Vec_Str_t *       vAreas;       // number of AND gates in each PO
    Vec_Int_t *       vFreqs;       // subgraph usage frequencies
    Vec_Int_t *       vTruthFreqs;  // truth table usage frequencies
    // temporaries
    Vec_Ptr_t *       vNodes;       // the temporary nodes
    Vec_Ptr_t *       vLabelsP;     // temporary storage for HOP node labels
    Vec_Int_t *       vLabels;      // temporary storage for AIG node labels
    Vec_Str_t *       vSupps;       // used temporarily by TT dumping
    word              pTemp1[LMS_MAX_WORD]; // copy of the truth table
    word              pTemp2[LMS_MAX_WORD]; // copy of the truth table
    // statistics 
    int               nTried;
    int               nFilterSize;
    int               nFilterRedund;
    int               nFilterVolume;
    int               nFilterTruth;
    int               nFilterError;
    int               nFilterSame;
    int               nAdded;
    int               nAddedFuncs;
    int               nHoleInTheWall;
    // runtime
    abctime           timeTruth;
    abctime           timeCanon;
    abctime           timeBuild;
    abctime           timeCheck;
    abctime           timeInsert;
    abctime           timeOther;
    abctime           timeTotal;
    Lms_Collect_t *    pCollect;
    int               fCollectHopNotice;
    int               fLateFilter;
    int               fXorCost;
    int               fFilterInvalid;
    int               fDefaultCache;
    Lms_Eval_t *      pEval;
    Lms_TargetCanon_t * pTargetCanon;
    Vec_Wec_t *       vTargetProfiles;
    int *             pTargetNext;
    int *             pTargetCounts;
};

static ABC_THREAD_LOCAL Lms_Man_t * s_pMan3Standalone = NULL;
static ABC_THREAD_LOCAL Lms_Man_t * s_pMan3XorCache = NULL;
static ABC_THREAD_LOCAL Lms_Man_t * s_pMan3XorSource = NULL;
static ABC_THREAD_LOCAL Abc_Frame_t * s_pMan3XorFrame = NULL;

static Lms_Man_t * Lms_ManCurrent()
{
    return Abc_FrameReadGlobalFrame() ? (Lms_Man_t *)Abc_FrameReadManLms() : s_pMan3Standalone;
}
static void Lms_ManSetCurrent( Lms_Man_t * pMan )
{
    if ( Abc_FrameReadGlobalFrame() )
        Abc_FrameSetManLms( pMan );
    else
        s_pMan3Standalone = pMan;
}

#define s_pMan3 Lms_ManCurrent()

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Compute delay/area profiles of POs.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int  Lms_DelayGet( word D, int v )           { assert(v >= 0 && v < LMS_VAR_MAX); return (int)((D >> (v << 2)) & 0xF);                             }
static inline void Lms_DelaySet( word * pD, int v, int d ) { assert(v >= 0 && v < LMS_VAR_MAX); assert(d >= 0 && d < LMS_VAR_MAX); *pD |= ((word)d << (v << 2)); }
static inline word Lms_DelayInit( int v )                  { assert(v >= 0 && v < LMS_VAR_MAX); return (word)1 << (v << 2);                                      }
static inline word Lms_DelayMax( word D1, word D2, int nVars )
{
    int v, Max;
    word D = 0;
    for ( v = 0; v < nVars; v++ )
        if ( (Max = Abc_MaxInt(Lms_DelayGet(D1, v), Lms_DelayGet(D2, v))) )
            Lms_DelaySet( &D, v, Abc_MinInt(Max + 1, 15) );
    return D;
}
static inline word Lms_DelayDecrement( word D1, int nVars )
{
    int v;
    word D = 0;
    for ( v = 0; v < nVars; v++ )
        if ( Lms_DelayGet(D1, v) )
            Lms_DelaySet( &D, v, Lms_DelayGet(D1, v) - 1 );
    return D;
}
static inline int Lms_DelayEqual( word D1, word D2, int nVars ) // returns 1 if D1 has the same delays than D2
{
    int v;
    for ( v = 0; v < nVars; v++ )
        if ( Lms_DelayGet(D1, v) != Lms_DelayGet(D2, v) )
            return 0;
    return 1;
}
static inline int Lms_DelayDom( word D1, word D2, int nVars ) // returns 1 if D1 has the same or smaller delays than D2
{
    int v;
    for ( v = 0; v < nVars; v++ )
        if ( Lms_DelayGet(D1, v) > Lms_DelayGet(D2, v) )
            return 0;
    return 1;
}
static inline void Lms_DelayPrint( word D, int nVars )
{
    int v;
    printf( "Delay profile = {" );
    for ( v = 0; v < nVars; v++ )
        printf( " %d", Lms_DelayGet(D, v) );
    printf( " }\n" );
}
static Vec_Wrd_t * Lms_GiaDelaysMode( Gia_Man_t * p, int fXor )
{
    Vec_Wrd_t * vDelays, * vResult;
    Gia_Obj_t * pObj;
    int i;
    // compute delay profiles of all objects
    vDelays = Vec_WrdAlloc( Gia_ManObjNum(p) );
    Vec_WrdPush( vDelays, 0 ); // const 0
    Gia_ManForEachObj1( p, pObj, i )
    {
        if ( Gia_ObjIsAnd(pObj) )
        {
            Gia_Obj_t * pA, * pB;
            Lms_GiaMetricFans(pObj, fXor, &pA, &pB);
            Vec_WrdPush( vDelays, Lms_DelayMax( Vec_WrdEntry(vDelays, Gia_ObjId(p, pA)), Vec_WrdEntry(vDelays, Gia_ObjId(p, pB)), Gia_ManCiNum(p) ) );
        }
        else if ( Gia_ObjIsCo(pObj) )
            Vec_WrdPush( vDelays, Lms_DelayDecrement( Vec_WrdEntry(vDelays, Gia_ObjFaninId0(pObj, i)), Gia_ManCiNum(p) ) );
        else if ( Gia_ObjIsCi(pObj) )
            Vec_WrdPush( vDelays, Lms_DelayInit( Gia_ObjCioId(pObj) ) );
        else assert( 0 );
    }
    // collect delay profiles of COs only
    vResult = Vec_WrdAlloc( Gia_ManCoNum(p) );
    Gia_ManForEachCo( p, pObj, i )
        Vec_WrdPush( vResult, Vec_WrdEntry(vDelays, Gia_ObjId(p, pObj)) );
    Vec_WrdFree( vDelays );
    return vResult;
}
Vec_Wrd_t * Lms_GiaDelays( Gia_Man_t * p )
{
    return Lms_GiaDelaysMode(p, 0);
}
static int Lms_ObjXorArea_rec( Gia_Man_t * p, Gia_Obj_t * pObj )
{
    Gia_Obj_t * pA, * pB;
    int Area;
    if ( !Gia_ObjIsAnd(pObj) || Gia_ObjIsTravIdCurrent(p, pObj) ) return 0;
    Gia_ObjSetTravIdCurrent(p, pObj);
    Lms_GiaMetricFans(pObj, 1, &pA, &pB);
    Area = Lms_ObjXorArea_rec(p, pA);
    return 1 + Area + Lms_ObjXorArea_rec(p, pB);
}
void Lms_ObjAreaMark_rec( Gia_Obj_t * pObj )
{
    if ( pObj->fMark0 || Gia_ObjIsCi(pObj) )
        return;
    pObj->fMark0 = 1;
    Lms_ObjAreaMark_rec( Gia_ObjFanin0(pObj) );
    Lms_ObjAreaMark_rec( Gia_ObjFanin1(pObj) );
}
int  Lms_ObjAreaUnmark_rec( Gia_Obj_t * pObj )
{
    if ( !pObj->fMark0 || Gia_ObjIsCi(pObj) )
        return 0;
    pObj->fMark0 = 0;
    return 1 + Lms_ObjAreaUnmark_rec( Gia_ObjFanin0(pObj) ) 
             + Lms_ObjAreaUnmark_rec( Gia_ObjFanin1(pObj) );
}
int Lms_ObjArea( Gia_Obj_t * pObj )
{
    assert( Gia_ObjIsAnd(pObj) );
    Lms_ObjAreaMark_rec( pObj );
    return Lms_ObjAreaUnmark_rec( pObj );    
}
Vec_Str_t * Lms_GiaAreas( Gia_Man_t * p )
{
    Vec_Str_t * vAreas;
    Gia_Obj_t * pObj;
    int i;
    vAreas = Vec_StrAlloc( Gia_ManCoNum(p) );
    Gia_ManForEachCo( p, pObj, i )
        Vec_StrPush( vAreas, (char)(Gia_ObjIsAnd(Gia_ObjFanin0(pObj)) ? Lms_ObjArea(Gia_ObjFanin0(pObj)) : 0) );
    return vAreas;
}
static Vec_Str_t * Lms_GiaXorAreas( Gia_Man_t * p )
{
    Vec_Str_t * vAreas = Vec_StrAlloc(Gia_ManCoNum(p));
    Gia_Obj_t * pObj;
    int i;
    Gia_ManForEachCo(p, pObj, i)
    {
        Gia_ManIncrementTravId(p);
        Vec_StrPush(vAreas, (char)Lms_ObjXorArea_rec(p, Gia_ObjFanin0(pObj)));
    }
    return vAreas;
}
Vec_Str_t * Lms_GiaSuppSizes( Gia_Man_t * p )
{
    Vec_Str_t * vResult;
    Vec_Str_t * vSupps;
    Gia_Obj_t * pObj;
    int i;
    vSupps = Vec_StrAlloc( Gia_ManObjNum(p) );
    Vec_StrPush( vSupps, 0 );
    Gia_ManForEachObj1( p, pObj, i )
    {
        if ( Gia_ObjIsAnd(pObj) )
            Vec_StrPush( vSupps, (char)Abc_MaxInt( Vec_StrEntry(vSupps, Gia_ObjFaninId0(pObj, i)), Vec_StrEntry(vSupps, Gia_ObjFaninId1(pObj, i)) ) );
        else if ( Gia_ObjIsCo(pObj) )
            Vec_StrPush( vSupps, Vec_StrEntry(vSupps, Gia_ObjFaninId0(pObj, i)) );
        else if ( Gia_ObjIsCi(pObj) )
            Vec_StrPush( vSupps, (char)(Gia_ObjCioId(pObj)+1) );
        else assert( 0 );
    }
    assert( Vec_StrSize(vSupps) == Gia_ManObjNum(p) );
    vResult = Vec_StrAlloc( Gia_ManCoNum(p) );
    Gia_ManForEachCo( p, pObj, i )
        Vec_StrPush( vResult, Vec_StrEntry(vSupps, Gia_ObjId(p, pObj)) );
    Vec_StrFree( vSupps );
    return vResult;
}
void Lms_GiaProfilesPrint( Gia_Man_t * p )
{
    Gia_Obj_t * pObj;
    int i;
    Vec_Wrd_t * vDelays;
    Vec_Str_t * vAreas;
    vDelays = Lms_GiaDelays( p );
    vAreas = Lms_GiaAreas( p );
    Gia_ManForEachPo( p, pObj, i )
    {
        printf( "%6d : ", i );
        printf( "A = %2d  ", Vec_StrEntry(vAreas, i) );
        Lms_DelayPrint( Vec_WrdEntry(vDelays, i), Gia_ManPiNum(p) );
//        Lms_GiaPrintSubgraph( p, pObj );
//        printf( "\n" );
    }
    Vec_WrdFree( vDelays );
    Vec_StrFree( vAreas );
}

/**Function*************************************************************

  Synopsis    [Prints one GIA subgraph.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Lms_GiaPrintSubgraph_rec( Gia_Man_t * p, Gia_Obj_t * pObj )
{
    if ( !pObj->fMark0 || Gia_ObjIsCi(pObj) )
        return;
    pObj->fMark0 = 0;
    assert( Gia_ObjIsAnd(pObj) );
    Lms_GiaPrintSubgraph_rec( p, Gia_ObjFanin0(pObj) );
    Lms_GiaPrintSubgraph_rec( p, Gia_ObjFanin1(pObj) );
    Gia_ObjPrint( p, pObj );
}
void Lms_GiaPrintSubgraph( Gia_Man_t * p, Gia_Obj_t * pObj )
{
    assert( Gia_ObjIsCo(pObj) );
    if ( Gia_ObjIsAnd(Gia_ObjFanin0(pObj)) )
    {
        Lms_ObjAreaMark_rec( Gia_ObjFanin0(pObj) );
        Lms_GiaPrintSubgraph_rec( p, Gia_ObjFanin0(pObj) ); 
    }
    else
        Gia_ObjPrint( p, Gia_ObjFanin0(pObj) );
    Gia_ObjPrint( p, pObj );
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Lms_Man_t * Lms_ManStart( Gia_Man_t * pGia, int nVars, int nCuts, int fFuncOnly, int fVerbose )
{
    Lms_Man_t * p;
    abctime clk, clk2 = Abc_Clock();
    // if GIA is given, use the number of variables from GIA
    nVars = pGia ? Gia_ManCiNum(pGia) : nVars;
    assert( nVars >= 6 && nVars <= LMS_VAR_MAX );
    // allocate manager
    p = ABC_CALLOC( Lms_Man_t, 1 );
    // parameters
    p->nVars = nVars;
    p->nCuts = nCuts;
    p->nWords = Abc_Truth6WordNum( nVars );
    p->fFuncOnly = fFuncOnly;
    p->fDefaultCache = pGia != NULL && !fFuncOnly;
    // internal data for library construction
    p->vTtMem = Vec_MemAlloc( p->nWords, 12 ); // 32 KB/page for 6-var functions
//    p->vTtMem2 = Vec_MemAlloc( p->nWords, 12 ); // 32 KB/page for 6-var functions
    Vec_MemHashAlloc( p->vTtMem, 10000 );
//    Vec_MemHashAlloc( p->vTtMem2, 10000 );
    if ( fFuncOnly )
        return p;    
    p->vTruthIds = Vec_IntAlloc( 10000 );
    if ( pGia == NULL )
    {
        int i;
        p->pGia = Gia_ManStart( 10000 );
        p->pGia->pName = Abc_UtilStrsav( "record" );
        for ( i = 0; i < nVars; i++ )
            Gia_ManAppendCi( p->pGia );
    }
    else
    {
        Gia_Obj_t * pObj;
        word * pTruth;
        int i, Index, Prev = -1;
        p->pGia = pGia;
        // populate the manager with subgraphs present in GIA
        p->nAdded = Gia_ManCoNum( p->pGia );
        Gia_ManForEachCo( p->pGia, pObj, i )
        {
            clk = Abc_Clock();
            pTruth = Gia_ObjComputeTruthTable( p->pGia, pObj );
            p->timeTruth += Abc_Clock() - clk;
            clk = Abc_Clock();
            Index = Vec_MemHashInsert( p->vTtMem, pTruth );
            p->timeInsert += Abc_Clock() - clk;
            assert( Index == Prev || Index == Prev + 1 ); // GIA subgraphs should be ordered
            Vec_IntPush( p->vTruthIds, Index );
            Prev = Index;
        }
    }
    // temporaries
    p->vNodes    = Vec_PtrAlloc( 1000 );
    p->vLabelsP  = Vec_PtrAlloc( 1000 );
    p->vLabels   = Vec_IntAlloc( 1000 );
p->timeTotal += Abc_Clock() - clk2;
    return p;    
}
void Lms_ManStop( Lms_Man_t * p )
{
    ABC_FREE(p->pTargetCanon);
    Vec_WecFreeP(&p->vTargetProfiles);
    ABC_FREE(p->pTargetNext);
    ABC_FREE(p->pTargetCounts);
    Lms_CollectStop( p->pCollect );
    Lms_EvalStop( p->pEval );
    // temporaries
    Vec_IntFreeP( &p->vLabels );
    Vec_PtrFreeP( &p->vLabelsP );
    Vec_PtrFreeP( &p->vNodes );
    // internal data for AIG level minimization
    Vec_IntFreeP( &p->vTruthPo );
    Vec_WrdFreeP( &p->vDelays );
    Vec_StrFreeP( &p->vAreas );
    Vec_IntFreeP( &p->vFreqs );
    Vec_IntFreeP( &p->vTruthFreqs );
    // internal data for library construction
    Vec_IntFreeP( &p->vTruthIds );
    Vec_MemHashFree( p->vTtMem );
//    Vec_MemHashFree( p->vTtMem2 );
    Vec_MemFree( p->vTtMem );
//    Vec_MemFree( p->vTtMem2 );
    Gia_ManStopP( &p->pGia );
    Gia_ManStopP( &p->pGiaNative );
    ABC_FREE( p );
}
void Lms_ManPrepare( Lms_Man_t * p )
{
    // compute the first PO for each semi-canonical form
    int i, Entry;
    assert( !p->fLibConstr );
    assert( p->vTruthPo == NULL );
    p->vTruthPo = Vec_IntStartFull( Vec_MemEntryNum(p->vTtMem)+1 );
    assert( Vec_IntFindMin(p->vTruthIds) >= 0 );
    assert( Vec_IntFindMax(p->vTruthIds) < Vec_MemEntryNum(p->vTtMem) );
    Vec_IntForEachEntry( p->vTruthIds, Entry, i )
        if ( Vec_IntEntry(p->vTruthPo, Entry) == -1 )
            Vec_IntWriteEntry( p->vTruthPo, Entry, i );
    Vec_IntWriteEntry( p->vTruthPo, Vec_MemEntryNum(p->vTtMem), Gia_ManCoNum(p->pGia) );
    // compute delay/area and init frequency
    assert( p->vDelays == NULL );
    assert( p->vAreas == NULL );
    assert( p->vFreqs == NULL );
    p->vDelays = p->pGiaNative ? Lms_GiaDelaysMode(p->pGiaNative, 0) : Lms_GiaDelaysMode( p->pGia, p->fXorCost );
    p->vAreas  = p->pGiaNative ? Lms_GiaAreas(p->pGiaNative) : p->fXorCost ? Lms_GiaXorAreas(p->pGia) : Lms_GiaAreas( p->pGia );
    p->vFreqs  = Vec_IntStart( Gia_ManCoNum(p->pGia) );
    if ( p->fDefaultCache )
    {
        p->fDefaultCache = 0;
        p->pEval = Lms_EvalStart(p->nVars, Vec_IntSize(p->vTruthPo)-1,
            Vec_IntArray(p->vTruthPo), Vec_WrdArray(p->vDelays), Vec_StrArray(p->vAreas));
        Lms_EvalCacheEnable(p->pEval, 1);
        p->fLateFilter = 1;
    }
}
// Samples own truth tables, not indices into the library. They remain valid
// if the library grows. Stopping the library also releases its collector.
/**Function*************************************************************

  Synopsis    [Configure or report exact LMS filtering and caching.]

  Description []

  SideEffects [Updates the active LMS manager.]

  SeeAlso     []

***********************************************************************/
int Abc_LmsFilterControl3( int Mode, FILE * pOut )
{
    Lms_Man_t * p = s_pMan3;
    if ( !p || !p->pGia || p->fLibConstr || p->fFuncOnly )
    {
        fprintf(pOut, "LMS filtering requires a loaded structure library (rec_start3).\n");
        return 1;
    }
    if ( Mode == 2 )
    {
        if ( p->fDefaultCache )
        {
            fprintf(pOut, "LMS exact winner cache enabled by default (initialized on first library use).\n");
            return 0;
        }
        fprintf(pOut, "LMS late-input filtering is %s.\n", p->fLateFilter ? "enabled" : "disabled");
        Lms_EvalStats(p->pEval, pOut);
        return 0;
    }
    if ( Mode && p->fFilterInvalid )
    {
        fprintf(pOut, "LMS filtering: reload the modified library before enabling its index.\n");
        return 1;
    }
    p->fDefaultCache = 0;
    if ( Mode && !p->pEval )
    {
        if ( !p->vTruthPo ) Lms_ManPrepare(p);
        p->pEval = Lms_EvalStart(p->nVars, Vec_IntSize(p->vTruthPo)-1,
            Vec_IntArray(p->vTruthPo), Vec_WrdArray(p->vDelays), Vec_StrArray(p->vAreas));
    }
    p->fLateFilter = Mode != 0;
    if ( p->pEval ) Lms_EvalCacheEnable(p->pEval, Mode == 3);
    if ( Mode ) Lms_EvalResetStats(p->pEval);
    fprintf(pOut, "LMS late-input filtering %s.\n", Mode ? "enabled" : "disabled");
    if ( Mode == 3 ) fprintf(pOut, "LMS winner cache enabled (empty).\n");
    return 0;
}
static void Lms_ManFilterInvalidate( Lms_Man_t * p )
{
    if ( p == s_pMan3XorSource ) Abc_RecTargetXorClear3();
    if ( p->fLateFilter )
        Abc_Print(1, "LMS filtering disabled because the library is being modified.\n");
    if ( p->pEval || p->vDelays ) p->fFilterInvalid = 1;
    Lms_EvalStop(p->pEval); p->pEval = NULL; p->fLateFilter = 0;
    p->fDefaultCache = 0;
}
/**Function*************************************************************

  Synopsis    [Start, stop, or export LMS truth/arrival collection.]

  Description []

  SideEffects [Updates the active collector or writes its samples.]

  SeeAlso     []

***********************************************************************/
int Abc_LmsCollectControl3( const char * pFileName, int Mode, FILE * pError )
{
    Lms_Man_t * p = s_pMan3;
    if ( Mode == 2 )
    {
        if ( p ) { Lms_CollectStop(p->pCollect); p->pCollect = NULL; }
        return 0;
    }
    if ( !p || p->nVars != 6 || p->fLibConstr || p->fFuncOnly )
    {
        fprintf(pError, "LMS sampling requires a loaded six-input library (rec_start3).\n");
        return 1;
    }
    if ( Mode == 1 )
    {
        Lms_CollectStop(p->pCollect);
        p->pCollect = Lms_CollectStart();
        p->fCollectHopNotice = 0;
        return 0;
    }
    if ( !p->pCollect )
    {
        fprintf(pError, "Start LMS sampling with rec_collect3 -r.\n");
        return 1;
    }
    return !Lms_CollectWrite(p->pCollect, pFileName, pError);
}
void Lms_ManPrintFuncStats( Lms_Man_t * p )
{
    Vec_Str_t * vSupps;
    int Counters[LMS_VAR_MAX+1] = {0}, CountersS[LMS_VAR_MAX+1] = {0};
    int i, Entry, Next;
    if ( p->pGia == NULL )
        return;
    if ( p->fLibConstr )
        return;
    if ( p->vTruthPo == NULL )
        Lms_ManPrepare( p );
    vSupps = Lms_GiaSuppSizes( p->pGia );
    Vec_IntForEachEntry( p->vTruthPo, Entry, i )
    {
        if ( i == Vec_IntSize(p->vTruthPo) - 1 )
            break;
        Next = Vec_IntEntry( p->vTruthPo, i+1 );
        Counters[(int)Vec_StrEntry(vSupps, Entry)]++;
        CountersS[(int)Vec_StrEntry(vSupps, Entry)] += Next - Entry;
    }
    for ( i = 0; i <= LMS_VAR_MAX; i++ )
        if ( Counters[i] )
            printf( "Inputs = %2d.  Funcs = %8d.  Subgrs = %8d.  Ratio = %6.2f.\n", i, Counters[i], CountersS[i], 1.0*CountersS[i]/Counters[i] );
    Vec_StrFree( vSupps );
}
void Lms_ManPrintFreqStats( Lms_Man_t * p )
{
    int CountDsdNpn[3]  = {0};  // full/part/none
    int CountDsdAll[3]  = {0};  // full/part/none
    int CountStepNpn[3] = {0};  // full/1step/complex
    int CountStepAll[3] = {0};  // full/1step/complex
    char pBuffer[1000];
    int nSuppSize;
    int nNonDecSize;
    word * pTruth;
    int i, Freq, Status;
    printf( "Cuts  = %10d. ",            p->nTried );
//    printf( "Funcs = %10d (%6.2f %%). ", Vec_MemEntryNum(p->vTtMem2), 100.0*Vec_MemEntryNum(p->vTtMem2)/p->nTried );
    printf( "Class = %10d (%6.2f %%). ", Vec_MemEntryNum(p->vTtMem),  100.0*Vec_MemEntryNum(p->vTtMem)/p->nTried );
    printf( "\n" );
//    return;

    Vec_IntForEachEntry( p->vTruthFreqs, Freq, i )
    {
        pTruth = Vec_MemReadEntry(p->vTtMem, i);
/*
        printf( "%6d -- %6d : ", i, Freq );
        Kit_DsdWriteFromTruth( pBuffer, (unsigned *)pTruth, p->nVars );
        printf( "%s\n", pBuffer );
*/
        nSuppSize = Abc_TtSupportSize( pTruth, p->nVars );
        nNonDecSize = Dau_DsdDecompose( pTruth, p->nVars, 0, 0, pBuffer );
        if ( nNonDecSize == 0 )
        {
            CountDsdNpn[0]++;
            CountDsdAll[0] += Freq;
        }
        else if ( nNonDecSize < nSuppSize )
        {
            CountDsdNpn[1]++;
            CountDsdAll[1] += Freq;
        }
        else // non-dec
        {
            CountDsdNpn[2]++;
            CountDsdAll[2] += Freq;
        }

        if ( nNonDecSize == 0 )
        {
            CountStepNpn[0]++;
            CountStepAll[0] += Freq;
            continue;
        }

        // check the non dec core
        Status = Dau_DsdCheck1Step( NULL, pTruth, nNonDecSize, NULL );
        if ( Status >= 0 )
        {
            CountStepNpn[1]++;
            CountStepAll[1] += Freq;
        }
        else
        {
            assert( Status == -2 );
            CountStepNpn[2]++;
            CountStepAll[2] += Freq;
        }
    }

    // print the results
    printf( "NPN: " );
    printf( "Full = %6.2f %%  ", 100.0 * CountDsdNpn[0] / Vec_MemEntryNum(p->vTtMem) );
    printf( "Part = %6.2f %%  ", 100.0 * CountDsdNpn[1] / Vec_MemEntryNum(p->vTtMem) );
    printf( "None = %6.2f %%  ", 100.0 * CountDsdNpn[2] / Vec_MemEntryNum(p->vTtMem) );
//    printf( "\n" );
    printf( "   " );
    // print the results
    printf( "All: " );
    printf( "Full = %6.2f %%  ", 100.0 * CountDsdAll[0] / p->nTried );
    printf( "Part = %6.2f %%  ", 100.0 * CountDsdAll[1] / p->nTried );
    printf( "None = %6.2f %%  ", 100.0 * CountDsdAll[2] / p->nTried );
    printf( "\n" );

    // print the results
    printf( "NPN: " );
    printf( "Full = %6.2f %%  ", 100.0 * CountStepNpn[0] / Vec_MemEntryNum(p->vTtMem) );
    printf( "1stp = %6.2f %%  ", 100.0 * CountStepNpn[1] / Vec_MemEntryNum(p->vTtMem) );
    printf( "Comp = %6.2f %%  ", 100.0 * CountStepNpn[2] / Vec_MemEntryNum(p->vTtMem) );
//    printf( "\n" );
    printf( "   " );
    // print the results
    printf( "All: " );
    printf( "Full = %6.2f %%  ", 100.0 * CountStepAll[0] / p->nTried );
    printf( "1stp = %6.2f %%  ", 100.0 * CountStepAll[1] / p->nTried );
    printf( "Comp = %6.2f %%  ", 100.0 * CountStepAll[2] / p->nTried );
    printf( "\n" );

}
void Lms_ManPrint( Lms_Man_t * p )
{
//    Gia_ManPrintStats( p->pGia, 0, 0 );
    printf( "Library with %d vars has %d classes and %d AIG subgraphs with %d AND nodes.\n", 
        p->nVars, Vec_MemEntryNum(p->vTtMem), p->nAdded, p->pGia ? Gia_ManAndNum(p->pGia) : 0 );

//    Lms_ManPrintFreqStats( p );
    Lms_ManPrintFuncStats( p );

    p->nAddedFuncs = Vec_MemEntryNum(p->vTtMem);
    printf( "Subgraphs tried                             = %10d. (%6.2f %%)\n", p->nTried,         !p->nTried? 0 : 100.0*p->nTried/p->nTried );
    printf( "Subgraphs filtered by support size          = %10d. (%6.2f %%)\n", p->nFilterSize,    !p->nTried? 0 : 100.0*p->nFilterSize/p->nTried );
    printf( "Subgraphs filtered by structural redundancy = %10d. (%6.2f %%)\n", p->nFilterRedund,  !p->nTried? 0 : 100.0*p->nFilterRedund/p->nTried );
    printf( "Subgraphs filtered by volume                = %10d. (%6.2f %%)\n", p->nFilterVolume,  !p->nTried? 0 : 100.0*p->nFilterVolume/p->nTried );
    printf( "Subgraphs filtered by TT redundancy         = %10d. (%6.2f %%)\n", p->nFilterTruth,   !p->nTried? 0 : 100.0*p->nFilterTruth/p->nTried );
    printf( "Subgraphs filtered by error                 = %10d. (%6.2f %%)\n", p->nFilterError,   !p->nTried? 0 : 100.0*p->nFilterError/p->nTried );
    printf( "Subgraphs filtered by isomorphism           = %10d. (%6.2f %%)\n", p->nFilterSame,    !p->nTried? 0 : 100.0*p->nFilterSame/p->nTried );
    printf( "Subgraphs added                             = %10d. (%6.2f %%)\n", p->nAdded,         !p->nTried? 0 : 100.0*p->nAdded/p->nTried );
    printf( "Functions added                             = %10d. (%6.2f %%)\n", p->nAddedFuncs,    !p->nTried? 0 : 100.0*p->nAddedFuncs/p->nTried );
    if ( p->nHoleInTheWall )
    printf( "Cuts whose logic structure has a hole       = %10d. (%6.2f %%)\n", p->nHoleInTheWall, !p->nTried? 0 : 100.0*p->nHoleInTheWall/p->nTried );

    p->timeOther = p->timeTotal - p->timeTruth - p->timeCanon - p->timeBuild - p->timeCheck - p->timeInsert;
    ABC_PRTP( "Runtime: Truth ", p->timeTruth,  p->timeTotal );
    ABC_PRTP( "Runtime: Canon ", p->timeCanon,  p->timeTotal );
    ABC_PRTP( "Runtime: Build ", p->timeBuild,  p->timeTotal );
    ABC_PRTP( "Runtime: Check ", p->timeCheck,  p->timeTotal );
    ABC_PRTP( "Runtime: Insert", p->timeInsert, p->timeTotal );
    ABC_PRTP( "Runtime: Other ", p->timeOther,  p->timeTotal );
    ABC_PRTP( "Runtime: TOTAL ", p->timeTotal,  p->timeTotal );
}

/**Function*************************************************************

  Synopsis    [Recanonicizes the library and add it to the current library.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_NtkRecLibMerge3( Gia_Man_t * pLib )
{
    int fCheck = 0;
    Lms_Man_t * p = s_pMan3;
    Gia_Man_t * pGia = p->pGia;
    Vec_Str_t * vSupps;
    char pCanonPerm[LMS_VAR_MAX];
    unsigned uCanonPhase;
    word * pTruth;
    int i, k, Index, iFanin0, iFanin1, nLeaves;
    Gia_Obj_t * pObjPo, * pDriver, * pTemp = NULL;
    abctime clk, clk2 = Abc_Clock();

    if ( Gia_ManCiNum(pLib) != Gia_ManCiNum(pGia) )
    {
        printf( "The number of Library inputs (%d) differs from the number of Gia inputs (%d).\n", Gia_ManCiNum(pLib), Gia_ManCiNum(pGia) );
        return;
    }
    assert( Gia_ManCiNum(pLib) == Gia_ManCiNum(pGia) );
    Lms_ManFilterInvalidate(p);

    // create hash table if not available
    if ( Vec_IntSize(&pGia->vHTable) == 0 )
        Gia_ManHashStart( pGia );

    // add AIG subgraphs
    vSupps = Lms_GiaSuppSizes( pLib );
    Gia_ManForEachCo( pLib, pObjPo, k )
    {
        // get support size
        nLeaves = Vec_StrEntry(vSupps, k);
        assert( nLeaves > 1 );

        // compute the truth table
clk = Abc_Clock();
        pTruth = Gia_ObjComputeTruthTable( pLib, Gia_ObjFanin0(pObjPo) );
p->timeTruth += Abc_Clock() - clk;
        // semi-canonicize
clk = Abc_Clock();
        memcpy( p->pTemp1, pTruth, p->nWords * sizeof(word) );
#ifdef LMS_USE_OLD_FORM
        uCanonPhase = Kit_TruthSemiCanonicize( (unsigned *)p->pTemp1, (unsigned *)p->pTemp2, nLeaves, pCanonPerm );
#else
        uCanonPhase = Abc_TtCanonicize( p->pTemp1, nLeaves, pCanonPerm );
#endif
        Abc_TtStretch5( (unsigned *)p->pTemp1, nLeaves, p->nVars );
p->timeCanon += Abc_Clock() - clk;
        // pCanonPerm and uCanonPhase show what was the variable corresponding to each var in the current truth
        if ( nLeaves == 2 && Abc_TtSupportSize(pTruth, 2) != 2 )
            continue;

clk = Abc_Clock();
        // map cut leaves into elementary variables of GIA
        for ( i = 0; i < nLeaves; i++ )
            Gia_ManCi( pLib, pCanonPerm[i] )->Value = Abc_Var2Lit( Gia_ObjId(pGia, Gia_ManPi(pGia, i)), (uCanonPhase >> i) & 1 );
        // build internal nodes
        assert( Vec_IntSize(pLib->vTtNodes) > 0 );
        Gia_ManForEachObjVec( pLib->vTtNodes, pLib, pTemp, i )
        {
            iFanin0 = Abc_LitNotCond( Gia_ObjFanin0(pTemp)->Value, Gia_ObjFaninC0(pTemp) );
            iFanin1 = Abc_LitNotCond( Gia_ObjFanin1(pTemp)->Value, Gia_ObjFaninC1(pTemp) );
            pTemp->Value = Gia_ManHashAnd( pGia, iFanin0, iFanin1 );
        }
p->timeBuild += Abc_Clock() - clk;

        // check if this node is already driving a PO
        assert( Gia_ObjIsAnd(pTemp) );
        pDriver = Gia_ManObj(pGia, Abc_Lit2Var(pTemp->Value));
        if ( pDriver->fMark1 )
        {
            p->nFilterSame++;
            continue;
        }
        pDriver->fMark1 = 1;
        // create output
        Gia_ManAppendCo( pGia, Abc_LitNotCond( pTemp->Value, (uCanonPhase >> nLeaves) & 1 ) );

        // verify truth table
        if ( fCheck )
        {
clk = Abc_Clock();
        pTemp = Gia_ManCo(pGia, Gia_ManCoNum(pGia)-1);
        pTruth = Gia_ObjComputeTruthTable( pGia, Gia_ManCo(pGia, Gia_ManCoNum(pGia)-1) );
p->timeCheck += Abc_Clock() - clk;
        if ( memcmp( p->pTemp1, pTruth, p->nWords * sizeof(word) ) != 0 )
        {
    
            Kit_DsdPrintFromTruth( (unsigned *)pTruth, nLeaves ); printf( "\n" );
            Kit_DsdPrintFromTruth( (unsigned *)p->pTemp1, nLeaves ); printf( "\n" );
            printf( "Truth table verification has failed.\n" );
    
            // drive PO with constant
            Gia_ManPatchCoDriver( pGia, Gia_ManCoNum(pGia)-1, 0 );
            // save truth table ID
            Vec_IntPush( p->vTruthIds, -1 );
            p->nFilterTruth++;
            continue;
        }
        }

clk = Abc_Clock();
        // add the resulting truth table to the hash table 
        Index = Vec_MemHashInsert( p->vTtMem, p->pTemp1 );
        // save truth table ID
        Vec_IntPush( p->vTruthIds, Index );
        assert( Gia_ManCoNum(pGia) == Vec_IntSize(p->vTruthIds) );
        p->nAdded++;
p->timeInsert += Abc_Clock() - clk;
    }
    Vec_StrFree( vSupps );
p->timeTotal += Abc_Clock() - clk2;
}


/**Function*************************************************************

  Synopsis    [Evaluates one cut during library construction.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_NtkRecAddCut3( If_Man_t * pIfMan, If_Obj_t * pRoot, If_Cut_t * pCut )
{
    Lms_Man_t * p = s_pMan3;
    char pCanonPerm[LMS_VAR_MAX];
    unsigned uCanonPhase;
    int i, Index, iFanin0, iFanin1, fHole;
    int nLeaves = If_CutLeaveNum(pCut);
    Vec_Ptr_t * vNodes = p->vNodes;
    Gia_Man_t * pGia = p->pGia;
    Gia_Obj_t * pDriver;
    If_Obj_t * pIfObj = NULL;
    word * pTruth;
    abctime clk;
    p->nTried++;

    // skip small cuts
    assert( p->nVars == (int)pCut->nLimit );
    if ( nLeaves < 2 || (nLeaves == 2 && Abc_TtSupportSize(If_CutTruthW(pIfMan, pCut), 2) != 2) )
    {
        p->nFilterSize++;
        return 1;
    }

//    if ( p->vTtMem2 )
//        Vec_MemHashInsert( p->vTtMem2, If_CutTruthW(pCut) );

    // semi-canonicize truth table
clk = Abc_Clock();
    memcpy( p->pTemp1, If_CutTruthW(pIfMan, pCut), p->nWords * sizeof(word) );
#ifdef LMS_USE_OLD_FORM
    uCanonPhase = Kit_TruthSemiCanonicize( (unsigned *)p->pTemp1, (unsigned *)p->pTemp2, nLeaves, pCanonPerm );
#else
    uCanonPhase = Abc_TtCanonicize( p->pTemp1, nLeaves, pCanonPerm );
#endif
    Abc_TtStretch5( (unsigned *)p->pTemp1, nLeaves, p->nVars );
p->timeCanon += Abc_Clock() - clk;
    // pCanonPerm and uCanonPhase show what was the variable corresponding to each var in the current truth

    if ( p->pGia == NULL )
    {
clk = Abc_Clock();
        // add the resulting truth table to the hash table 
        Index = Vec_MemHashInsert( p->vTtMem, p->pTemp1 );
/*
        if ( p->vTruthFreqs == NULL )
            p->vTruthFreqs = Vec_IntAlloc( 1000 );
        assert( Index <= Vec_IntSize(p->vTruthFreqs)  );
        if ( Index < Vec_IntSize(p->vTruthFreqs) )
            Vec_IntAddToEntry( p->vTruthFreqs, Index, 1 );
        else
            Vec_IntPush( p->vTruthFreqs, 1 );
*/
        p->nAdded++;
p->timeInsert += Abc_Clock() - clk;
        return 1;
    }

    // collect internal nodes and skip redundant cuts
clk = Abc_Clock();
    If_CutTraverse( pIfMan, pRoot, pCut, vNodes );
p->timeTruth += Abc_Clock() - clk;
    if ( Vec_PtrSize(vNodes) > 253 )
    {
        p->nFilterSize++;
        return 1;
    }

clk = Abc_Clock();
    // map cut leaves into elementary variables of GIA
    for ( i = 0; i < nLeaves; i++ )
        If_ManObj( pIfMan, pCut->pLeaves[(int)pCanonPerm[i]] )->iCopy = Abc_Var2Lit( Gia_ObjId(pGia, Gia_ManPi(pGia, i)), (uCanonPhase >> i) & 1 );
    // build internal nodes
    fHole = 0;
    assert( Vec_PtrSize(vNodes) > 0 );
    Vec_PtrForEachEntryStart( If_Obj_t *, vNodes, pIfObj, i, nLeaves )
    {
        if ( If_ObjIsCi(pIfObj) )
        {
            pIfObj->iCopy = 0;
            fHole = 1;
            continue;
        }
        iFanin0 = Abc_LitNotCond( If_ObjFanin0(pIfObj)->iCopy, If_ObjFaninC0(pIfObj) );
        iFanin1 = Abc_LitNotCond( If_ObjFanin1(pIfObj)->iCopy, If_ObjFaninC1(pIfObj) );
        pIfObj->iCopy = Gia_ManHashAnd( pGia, iFanin0, iFanin1 );
    }
    p->nHoleInTheWall += fHole;
p->timeBuild += Abc_Clock() - clk;

    // check if this node is already driving a PO
    assert( If_ObjIsAnd(pIfObj) );
    pDriver = Gia_ManObj(pGia, Abc_Lit2Var(pIfObj->iCopy));
    if ( pDriver->fMark1 )
    {
        p->nFilterSame++;
        return 1;
    }
    pDriver->fMark1 = 1;
    // create output
    Gia_ManAppendCo( pGia, Abc_LitNotCond( pIfObj->iCopy, (uCanonPhase >> nLeaves) & 1 ) );

    // verify truth table
clk = Abc_Clock();
    pTruth = Gia_ObjComputeTruthTable( pGia, Gia_ManCo(pGia, Gia_ManCoNum(pGia)-1) );
p->timeCheck += Abc_Clock() - clk;
    if ( memcmp( p->pTemp1, pTruth, p->nWords * sizeof(word) ) != 0 )
    {
/*
        Kit_DsdPrintFromTruth( pTruth, nLeaves ); printf( "\n" );
        Kit_DsdPrintFromTruth( (unsigned *)p->pTemp1, nLeaves ); printf( "\n" );
        printf( "Truth table verification has failed.\n" );
*/
        // drive PO with constant
        Gia_ManPatchCoDriver( pGia, Gia_ManCoNum(pGia)-1, 0 );
        // save truth table ID
        Vec_IntPush( p->vTruthIds, -1 );
        p->nFilterTruth++;
        return 1;
    }

clk = Abc_Clock();
    // add the resulting truth table to the hash table 
    Index = Vec_MemHashInsert( p->vTtMem, p->pTemp1 );
    // save truth table ID
    Vec_IntPush( p->vTruthIds, Index );
    assert( Gia_ManCoNum(pGia) == Vec_IntSize(p->vTruthIds) );
    p->nAdded++;
p->timeInsert += Abc_Clock() - clk;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Top level procedure for library construction.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_NtkRecAdd3( Abc_Ntk_t * pNtk, int fUseSOPB )
{
    extern Abc_Ntk_t * Abc_NtkIf( Abc_Ntk_t * pNtk, If_Par_t * pPars );
    If_Par_t Pars, * pPars = &Pars;
    Abc_Ntk_t * pNtkNew;
    int clk = Abc_Clock();
    if ( Abc_NtkGetChoiceNum( pNtk ) )
        printf( "Performing recoding structures with choices.\n" );
    // remember that the manager was used for library construction
    Lms_ManFilterInvalidate(s_pMan3);
    s_pMan3->fLibConstr = 1;
    // create hash table if not available
    if ( s_pMan3->pGia && Vec_IntSize(&s_pMan3->pGia->vHTable) == 0 )
        Gia_ManHashStart( s_pMan3->pGia );

    // set defaults
    memset( pPars, 0, sizeof(If_Par_t) );
    // user-controlable paramters
    pPars->nLutSize    =  s_pMan3->nVars;
    pPars->nCutsMax    =  s_pMan3->nCuts;
    pPars->DelayTarget = -1;
    pPars->Epsilon     =  (float)0.005;
    pPars->fArea       =  1;
    // internal parameters
    if ( fUseSOPB )
    {
        pPars->fTruth      =  1;
        pPars->fCutMin     =  0;
        pPars->fUsePerm    =  1; 
        pPars->fDelayOpt   =  1;
    }
    else
    {
        pPars->fTruth      =  1;
        pPars->fCutMin     =  1;
        pPars->fUsePerm    =  0; 
        pPars->fDelayOpt   =  0;
    }
    pPars->fSkipCutFilter = 0;
    pPars->pFuncCost   =  NULL;
    pPars->pFuncUser   =  Abc_NtkRecAddCut3;
    // perform recording
    pNtkNew = Abc_NtkIf( pNtk, pPars );
    Abc_NtkDelete( pNtkNew );
s_pMan3->timeTotal += Abc_Clock() - clk;
}

 /**Function*************************************************************

  Synopsis    [Returns min AIG level at the output fo the cut using the library.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int If_CutComputeDelay( If_Man_t * p, If_Cut_t * pCut, char * pCanonPerm, word DelayProfile )
{
    If_Obj_t* pLeaf;
    int nLeaves = If_CutLeaveNum(pCut);
    int i, delayTemp, delayMax = -ABC_INFINITY;
    for ( i = 0; i < nLeaves; i++ )
    {
        pLeaf     = If_ManObj(p, (pCut)->pLeaves[(int)pCanonPerm[i]]);
        delayTemp = If_ObjCutBest(pLeaf)->Delay + Lms_DelayGet(DelayProfile, i);
        delayMax  = Abc_MaxInt( delayMax, delayTemp );
    }
    return delayMax;
}
/**Function*************************************************************

  Synopsis    [Cache canonical matching during one target cut collection.]

  Description [The library is immutable within this scope. Entries include
  the raw truth and leaf count, and retain the deterministic phase and
  permutation as well as the library class ID (including misses). A caller
  may also enable the cache for the lifetime of a six-input cut cover.]

  SideEffects []

  SeeAlso     [Abc_RecTargetCache3]

***********************************************************************/
static int Lms_TargetCanonLookup( Lms_Man_t * p, word Truth, int nLeaves, char * pPerm, unsigned * pPhase )
{
    word T = Truth ^ ((word)nLeaves << 58);
    unsigned h = (unsigned)((T * ABC_CONST(0x9E3779B97F4A7C15)) >> 40) & (LMS_TARGET_CACHE_SIZE-1);
    Lms_TargetCanon_t * pEntry = p->pTargetCanon ? p->pTargetCanon + h : NULL;
    int Id;
    assert(p->nVars == 6 && nLeaves > 1 && nLeaves <= 6);
    if ( pEntry && pEntry->nLeaves == nLeaves && pEntry->Truth == Truth )
    {
        memcpy(pPerm, pEntry->Perm, nLeaves);
        *pPhase = pEntry->Phase;
        return pEntry->Id;
    }
    T = Truth;
#ifdef LMS_USE_OLD_FORM
    *pPhase = Kit_TruthSemiCanonicize((unsigned *)&T, (unsigned *)p->pTemp2, nLeaves, pPerm);
#else
    *pPhase = Abc_TtCanonicize(&T, nLeaves, pPerm);
#endif
    Abc_TtStretch5((unsigned *)&T, nLeaves, 6);
    Id = *Vec_MemHashLookup(p->vTtMem, &T);
    if ( !pEntry ) return Id;
    pEntry->Id = Id;
    pEntry->Truth = Truth;
    pEntry->Phase = *pPhase;
    pEntry->nLeaves = (unsigned char)nLeaves;
    memcpy(pEntry->Perm, pPerm, nLeaves);
    return pEntry->Id;
}

/**Function*************************************************************

  Synopsis    [Scope the canonical truth cache to one six-input mapping.]

  Description [A cover needs only the truth, phase, permutation and class
  ID. Return one if this call allocated the cache. A nested caller borrows
  an existing cache and leaves its release to the owner.]

***********************************************************************/
int Abc_RecMapCache3( int fStart )
{
    Lms_Man_t * p = s_pMan3;
    if ( !fStart ) { ABC_FREE(p->pTargetCanon); return 0; }
    if ( p->nVars != 6 || p->pTargetCanon ) return 0;
    p->pTargetCanon = ABC_CALLOC(Lms_TargetCanon_t, LMS_TARGET_CACHE_SIZE);
    return 1;
}

static inline int If_CutFindBestStruct( If_Man_t * pIfMan, If_Cut_t * pCut, char * pCanonPerm, unsigned * puCanonPhase, int * pBestPo )
{
    Lms_Man_t * p = s_pMan3;
    int i, TruthId, iFirstPo, iFirstPoNext, iBestPo;
    int BestDelay = ABC_INFINITY, BestArea = ABC_INFINITY, Delay, Area;
    int uSupport, nLeaves = If_CutLeaveNum( pCut );
    char * pPerm = If_CutPerm( pCut );
    word DelayProfile;
    abctime clk;
    pCut->fUser = 1;
    // compute support
    uSupport = Abc_TtSupport( If_CutTruthW(pIfMan, pCut), nLeaves );
    if ( uSupport == 0 )
    {
        pCut->Cost = 1;
        for ( i = 0; i < nLeaves; i++ )
            pPerm[i] = IF_BIG_CHAR;
        return 0;
    }
    if ( !Abc_TtSuppIsMinBase(uSupport) || uSupport == 1 )
    {
        assert( Abc_TtSuppOnlyOne(uSupport) );
        pCut->Cost = 1;
        for ( i = 0; i < nLeaves; i++ )
            pPerm[i] = IF_BIG_CHAR;
        pPerm[Abc_TtSuppFindFirst(uSupport)] = 0;
        return If_ObjCutBest(If_ManObj(pIfMan, pCut->pLeaves[Abc_TtSuppFindFirst(uSupport)]))->Delay;
    }
    assert( Gia_WordCountOnes(uSupport) == nLeaves );

    if ( p->pTargetCanon )
        TruthId = Lms_TargetCanonLookup(p, *If_CutTruthW(pIfMan, pCut), nLeaves, pCanonPerm, puCanonPhase);
    else
    {
        clk = Abc_Clock();
        memcpy( p->pTemp1, If_CutTruthW(pIfMan, pCut), p->nWords * sizeof(word) );
#ifdef LMS_USE_OLD_FORM
        *puCanonPhase = Kit_TruthSemiCanonicize( (unsigned *)p->pTemp1, (unsigned *)p->pTemp2, nLeaves, pCanonPerm );
#else
        *puCanonPhase = Abc_TtCanonicize( p->pTemp1, nLeaves, pCanonPerm );
#endif
        Abc_TtStretch5( (unsigned *)p->pTemp1, nLeaves, p->nVars );
        p->timeCanon += Abc_Clock() - clk;
        TruthId = *Vec_MemHashLookup( p->vTtMem, p->pTemp1 );
    }
    if ( TruthId == -1 )
    {
        pCut->Cost = IF_COST_MAX;
        pCut->fUseless = 1;
        return ABC_INFINITY;
    }

    // note that array p->vTruthPo contains the first PO for the given truth table
    // other POs belonging to the same equivalence class follow immediately after this one
    // to iterate through the POs, we need to perform the following steps

    // find the first PO of this class
    iFirstPo = Vec_IntEntry( p->vTruthPo, TruthId );
    // find the first PO of the next class
    iFirstPoNext = Vec_IntEntry( p->vTruthPo, TruthId+1 );
    // iterate through the subgraphs of this class
    iBestPo = -1;
    if ( p->fLateFilter && iFirstPoNext-iFirstPo > 2 )
    {
        float Times[LMS_VAR_MAX];
        for ( i = 0; i < nLeaves; ++i )
            Times[i] = If_ObjCutBest(If_ManObj(pIfMan, pCut->pLeaves[(int)pCanonPerm[i]]))->Delay;
        iBestPo = Lms_EvalFind(p->pEval, TruthId, nLeaves, Times, &BestDelay);
        BestArea = Vec_StrEntry(p->vAreas, iBestPo);
    }
    else
    for ( i = iFirstPo; i < iFirstPoNext; i++ )
    {
        Delay = If_CutComputeDelay( pIfMan, pCut, pCanonPerm, Vec_WrdEntry(p->vDelays, i) );
        Area  = Vec_StrEntry(p->vAreas, i);
        if ( iBestPo == -1 || BestDelay > Delay || (BestDelay == Delay && BestArea > Area) )
        {
            iBestPo = i;
            BestDelay = Delay;
            BestArea = Area;
        }
    }
    if ( pBestPo )
        *pBestPo = iBestPo;

    // mark as user cut.
    DelayProfile = Vec_WrdEntry(p->vDelays, iBestPo);
    pCut->Cost = Vec_StrEntry(p->vAreas, iBestPo);
    for ( i = 0; i < nLeaves; i++ )
        pPerm[(int)pCanonPerm[i]] = Lms_DelayGet(DelayProfile, i);
    if ( 0 )
    {
        int Max = 0, Two = 0, pTimes[16];
        for ( i = 0; i < nLeaves; i++ )
            pTimes[i] = (int)If_ObjCutBest(If_CutLeaf(pIfMan, pCut, i))->Delay;
        for ( i = 0; i < If_CutLeaveNum(pCut); i++ )
            Max = Abc_MaxInt( Max, pTimes[i] );
        for ( i = 0; i < If_CutLeaveNum(pCut); i++ )
            if ( pTimes[i] != Max )
                Two = Abc_MaxInt( Two, pTimes[i] );
        if ( Two + 2 < Max && Max + 3 < BestDelay )
        {
            for ( i = 0; i < If_CutLeaveNum(pCut); i++ )
                printf( "%3d ", pTimes[i] );
            for ( ; i < pIfMan->pPars->nLutSize; i++ )
                printf( "    " );
            printf( "-> %3d   ", BestDelay );
            Dau_DsdPrintFromTruth( If_CutTruthW(pIfMan, pCut), If_CutLeaveNum(pCut) );
        }
    }
    return BestDelay; 
}
int If_CutDelayRecCost3( If_Man_t * pIfMan, If_Cut_t * pCut, If_Obj_t * pObj )
{
    Lms_Man_t * p = s_pMan3;
    char pCanonPerm[LMS_VAR_MAX];
    unsigned uCanonPhase = 0;
    // make sure the cut functions match the library
    assert( p->nVars == (int)pCut->nLimit );
    // if this assertion fires, it means that LMS manager was used for library construction
    // in this case, GIA has to be written out and the manager restarted as described above
    assert( !p->fLibConstr );
    if ( p->vTruthPo == NULL )
        Lms_ManPrepare( p );
    // return the delay of the best structure
    return If_CutFindBestStruct( pIfMan, pCut, pCanonPerm, &uCanonPhase, NULL );
}

/**Function*************************************************************

  Synopsis    [Reexpresses the best structure of the cut in the HOP manager.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Hop_Obj_t * Abc_RecToHop3( Hop_Man_t * pMan, If_Man_t * pIfMan, If_Cut_t * pCut, If_Obj_t * pIfObj )
{
    Lms_Man_t * p = s_pMan3;
    char pCanonPerm[LMS_VAR_MAX];
    unsigned uCanonPhase = 0;
    Hop_Obj_t * pFan0, * pFan1, * pHopObj;
    Gia_Man_t * pGia = p->pGia;
    Gia_Obj_t * pGiaPo, * pGiaTemp = NULL;
    int i, uSupport, BestPo = -1, nLeaves = If_CutLeaveNum(pCut);
    if ( p->pCollect && !p->fCollectHopNotice )
    {
        Abc_Print(1, "LMS: sample collection requires the GIA path (&if -y); network if -y does not collect.\n");
        p->fCollectHopNotice = 1;
    }
    assert( pIfMan->pPars->fCutMin == 1 );

    // compute support
    uSupport = Abc_TtSupport( If_CutTruthW(pIfMan, pCut), nLeaves );
    if ( uSupport == 0 )
        return Hop_NotCond( Hop_ManConst0(pMan), If_CutTruthIsCompl(pCut) );
    if ( !Abc_TtSuppIsMinBase(uSupport) || uSupport == 1 )
    {
        assert( Abc_TtSuppOnlyOne(uSupport) );
        return Hop_NotCond( Hop_IthVar(pMan, Abc_TtSuppFindFirst(uSupport)), If_CutTruthIsCompl(pCut) );
    }
    assert( Gia_WordCountOnes(uSupport) == nLeaves );

    // get the best output for this node
    If_CutFindBestStruct( pIfMan, pCut, pCanonPerm, &uCanonPhase, &BestPo );
    assert( BestPo >= 0 );
    pGiaPo = Gia_ManCo( pGia, BestPo );
    // collect internal nodes into pGia->vTtNodes
    if ( pGia->vTtNodes == NULL )
        pGia->vTtNodes = Vec_IntAlloc( 256 );
    assert( Gia_ObjIsAnd( Gia_ObjFanin0(pGiaPo) ) );
    Gia_ObjCollectInternal( pGia, Gia_ObjFanin0(pGiaPo) );
    assert( Vec_IntSize(pGia->vTtNodes) > 0 );

    // collect HOP nodes for leaves
    Vec_PtrClear( p->vLabelsP );
    for ( i = 0; i < nLeaves; i++ )
        Vec_PtrPush( p->vLabelsP, Hop_NotCond(Hop_IthVar(pMan, pCanonPerm[i]), (uCanonPhase >> i) & 1) );

    // compute HOP nodes for internal nodes
    Gia_ManForEachObjVec( pGia->vTtNodes, pGia, pGiaTemp, i )
    {
        pGiaTemp->fMark0 = 0; // unmark node marked by Gia_ObjCollectInternal()
        if ( Gia_ObjIsAnd(Gia_ObjFanin0(pGiaTemp)) )
            pFan0 = (Hop_Obj_t *)Vec_PtrEntry(p->vLabelsP, Gia_ObjNum(pGia, Gia_ObjFanin0(pGiaTemp)) + nLeaves);
        else
            pFan0 = (Hop_Obj_t *)Vec_PtrEntry(p->vLabelsP, Gia_ObjCioId(Gia_ObjFanin0(pGiaTemp)));
        pFan0 = Hop_NotCond(pFan0, Gia_ObjFaninC0(pGiaTemp));
        if ( Gia_ObjIsAnd(Gia_ObjFanin1(pGiaTemp)) )
            pFan1 = (Hop_Obj_t *)Vec_PtrEntry(p->vLabelsP, Gia_ObjNum(pGia, Gia_ObjFanin1(pGiaTemp)) + nLeaves);
        else
            pFan1 = (Hop_Obj_t *)Vec_PtrEntry(p->vLabelsP, Gia_ObjCioId(Gia_ObjFanin1(pGiaTemp)));
        pFan1 = Hop_NotCond(pFan1, Gia_ObjFaninC1(pGiaTemp));

        pHopObj = Hop_And(pMan, pFan0, pFan1);
        Vec_PtrPush(p->vLabelsP, pHopObj);
    }
    // get the final result
    assert( Gia_ObjIsAnd(pGiaTemp) );
    pHopObj = (Hop_Obj_t *)Vec_PtrEntry(p->vLabelsP, Gia_ObjNum(pGia, pGiaTemp) + nLeaves);
    // complement the result if needed
    return Hop_NotCond( pHopObj,  Gia_ObjFaninC0(pGiaPo) ^ ((uCanonPhase >> nLeaves) & 1) );    
}

/**Function*************************************************************

  Synopsis    [Reexpresses the best structure of the cut in the GIA manager.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_RecToGia3( Gia_Man_t * pMan, If_Man_t * pIfMan, If_Cut_t * pCut, Vec_Int_t * vLeaves, int fHash )
{
    Lms_Man_t * p = s_pMan3;
    char pCanonPerm[LMS_VAR_MAX];
    unsigned uCanonPhase = 0;
    int iFan0, iFan1, iGiaObj;
    Gia_Man_t * pGia = p->pGia;
    Gia_Obj_t * pGiaPo, * pGiaTemp = NULL;
    int i, uSupport, BestPo = -1, nLeaves = If_CutLeaveNum(pCut);
    assert( pIfMan->pPars->fCutMin == 1 );
    assert( nLeaves == Vec_IntSize(vLeaves) );

    // compute support
    uSupport = Abc_TtSupport( If_CutTruthW(pIfMan, pCut), nLeaves );
    if ( uSupport == 0 )
        return Abc_LitNotCond( 0, If_CutTruthIsCompl(pCut) ^ pCut->fCompl );
    if ( !Abc_TtSuppIsMinBase(uSupport) || uSupport == 1 )
    {
        assert( Abc_TtSuppOnlyOne(uSupport) );
        return Abc_LitNotCond( Vec_IntEntry(vLeaves, Abc_TtSuppFindFirst(uSupport)), If_CutTruthIsCompl(pCut) ^ pCut->fCompl );
    }
    assert( Gia_WordCountOnes(uSupport) == nLeaves );

    // get the best output for this node
    If_CutFindBestStruct( pIfMan, pCut, pCanonPerm, &uCanonPhase, &BestPo );
    assert( BestPo >= 0 );
    pGiaPo = Gia_ManCo( pGia, BestPo );

    // collect internal nodes into pGia->vTtNodes
    if ( pGia->vTtNodes == NULL )
        pGia->vTtNodes = Vec_IntAlloc( 256 );
    assert( Gia_ObjIsAnd( Gia_ObjFanin0(pGiaPo) ) );
    Gia_ObjCollectInternal( pGia, Gia_ObjFanin0(pGiaPo) );
    assert( Vec_IntSize(pGia->vTtNodes) > 0 );

    // collect GIA nodes for leaves
    Vec_IntClear( p->vLabels );
    for (i = 0; i < nLeaves; i++)
        Vec_IntPush( p->vLabels, Abc_LitNotCond(Vec_IntEntry(vLeaves, pCanonPerm[i]), (uCanonPhase >> i) & 1) );

    // compute HOP nodes for internal nodes
    Gia_ManForEachObjVec( pGia->vTtNodes, pGia, pGiaTemp, i )
    {
        pGiaTemp->fMark0 = 0; // unmark node marked by Gia_ObjCollectInternal()
        if ( Gia_ObjIsAnd(Gia_ObjFanin0(pGiaTemp)) )
            iFan0 = Vec_IntEntry(p->vLabels, Gia_ObjNum(pGia, Gia_ObjFanin0(pGiaTemp)) + nLeaves);
        else
            iFan0 = Vec_IntEntry(p->vLabels, Gia_ObjCioId(Gia_ObjFanin0(pGiaTemp)));
        iFan0 = Abc_LitNotCond(iFan0, Gia_ObjFaninC0(pGiaTemp));
        if ( Gia_ObjIsAnd(Gia_ObjFanin1(pGiaTemp)) )
            iFan1 = Vec_IntEntry(p->vLabels, Gia_ObjNum(pGia, Gia_ObjFanin1(pGiaTemp)) + nLeaves);
        else
            iFan1 = Vec_IntEntry(p->vLabels, Gia_ObjCioId(Gia_ObjFanin1(pGiaTemp)));
        iFan1 = Abc_LitNotCond(iFan1, Gia_ObjFaninC1(pGiaTemp));
        if ( fHash )
            iGiaObj = Gia_ManHashAnd(pMan, iFan0, iFan1);
        else
            iGiaObj = Gia_ManAppendAnd(pMan, iFan0, iFan1);
        Vec_IntPush(p->vLabels, iGiaObj);
    }
    // get the final result
    assert( Gia_ObjIsAnd(pGiaTemp) );
    iGiaObj = Vec_IntEntry(p->vLabels, Gia_ObjNum(pGia, pGiaTemp) + nLeaves);
    // complement the result if needed
    if ( p->pCollect )
    {
        int Arrivals[6];
        word Truth = *Vec_MemReadEntry(p->vTtMem, Vec_IntEntry(p->vTruthIds, BestPo));
        for ( i = 0; i < nLeaves; ++i )
            Arrivals[i] = (int)If_ObjCutBest(If_ManObj(pIfMan, pCut->pLeaves[(int)pCanonPerm[i]]))->Delay;
        Lms_CollectAdd(p->pCollect, Truth, nLeaves, Arrivals);
    }
    return Abc_LitNotCond( iGiaObj,  Gia_ObjFaninC0(pGiaPo) ^ ((uCanonPhase >> nLeaves) & 1) ^ pCut->fCompl );    
}


/**Function*************************************************************

  Synopsis    [Reduces GIA to contain only useful COs and internal nodes.]

  Description [During library construction, redundant nodes are added.
  Some COs are found to be useless because their TT does not match the
  (semi-canonicized TT) of the cut, etc.  This procedure reduces GIA
  to contains only useful (non-redundant, non-dominated) COs and the
  corresponding internal nodes. This procedure replaces GIA by a new GIA
  and creates new vTruthIds. The COs with the same truth table have
  adjacent IDs. This procedure does not change the truth tables.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
// count how many times TT occurs
Vec_Int_t * Lms_GiaCountTruths( Lms_Man_t * p )
{
    Vec_Int_t * vCounts = Vec_IntStart( Vec_MemEntryNum(p->vTtMem) );
    int i, Entry;
    Vec_IntForEachEntry( p->vTruthIds, Entry, i )
        if ( Entry >= 0 )
            Vec_IntAddToEntry( vCounts, Entry, 1 );
    return vCounts;
}
// collect PO indexes worth visiting
Vec_Int_t * Lms_GiaCollectUsefulCos( Lms_Man_t * p )
{
    Vec_Int_t * vBegins = Vec_IntAlloc( Vec_MemEntryNum(p->vTtMem) );
    Vec_Int_t * vUseful = Vec_IntStartFull( Gia_ManCoNum(p->pGia) + Vec_MemEntryNum(p->vTtMem) );
    Vec_Int_t * vCounts = Lms_GiaCountTruths( p );
    int i, Entry, * pPlace, SumTotal = 0;
    // mark up the place for POs
    Vec_IntForEachEntry( vCounts, Entry, i )
    {
        assert( Entry > 0 );
        Vec_IntPush( vBegins, SumTotal );
        SumTotal += Entry + 1;
//        printf( "%d ", Entry );
    }
    Vec_IntPush( vBegins, SumTotal );
    // fill out POs in their places
    Vec_IntFill( vCounts, Vec_IntSize(vCounts), 0 );
    Vec_IntForEachEntry( p->vTruthIds, Entry, i )
    {
        if ( Entry < 0 )
            continue;
        pPlace = Vec_IntEntryP( vUseful, Vec_IntEntry(vBegins, Entry) + Vec_IntEntry(vCounts, Entry) );
        assert( *pPlace == -1 );
        *pPlace = i;
        Vec_IntAddToEntry( vCounts, Entry, 1 );
    }
    Vec_IntFree( vBegins );
    Vec_IntFree( vCounts );
    return vUseful;
}
// collect non-dominated COs
Vec_Int_t * Lms_GiaFindNonRedundantCos( Lms_Man_t * p )
{
    Vec_Int_t * vRemain;
    Vec_Int_t * vUseful;
    Vec_Wrd_t * vDelays;
    int i, k, EntryI, EntryK;
    word D1, D2;
    vDelays = Lms_GiaDelaysMode( p->pGia, p->fXorCost );
    vUseful = Lms_GiaCollectUsefulCos( p );
    Vec_IntForEachEntry( vUseful, EntryI, i )
    {
        if ( EntryI < 0 )
            continue;
        D1 = Vec_WrdEntry(vDelays, EntryI);
        assert( D1 > 0 );
        Vec_IntForEachEntryStart( vUseful, EntryK, k, i+1 )
        {
            if ( EntryK == -1 )
                break;
            if ( EntryK == -2 )
                continue;
            D2 = Vec_WrdEntry(vDelays, EntryK);
            assert( D2 > 0 );
            if ( Lms_DelayDom(D1, D2, Gia_ManCiNum(p->pGia)) ) // D1 dominate D2
            {
                Vec_IntWriteEntry( vUseful, k, -2 );
                continue;
            }
            if ( Lms_DelayDom(D2, D1, Gia_ManCiNum(p->pGia)) ) // D2 dominate D1
            {
                Vec_IntWriteEntry( vUseful, i, -2 );
                break;
            }
        }
    }

    vRemain = Vec_IntAlloc( 1000 );
    Vec_IntForEachEntry( vUseful, EntryI, i )
        if ( EntryI >= 0 )
            Vec_IntPush( vRemain, EntryI );
    Vec_IntFree( vUseful );
    Vec_WrdFree( vDelays );
    return vRemain;
}
// replace GIA and vTruthIds by filtered ones
void Lms_GiaNormalize( Lms_Man_t * p )
{
    Gia_Man_t * pGiaNew;
    Gia_Obj_t * pObj;
    Vec_Int_t * vRemain;
    Vec_Int_t * vTruthIdsNew;
    int i, Entry, Prev = -1, Next;
    Lms_ManFilterInvalidate(p);
    // collect non-redundant COs
    vRemain = Lms_GiaFindNonRedundantCos( p );
    // change these to be useful literals
    vTruthIdsNew = Vec_IntAlloc( Vec_IntSize(vRemain) );
    Vec_IntForEachEntry( vRemain, Entry, i )
    {
        pObj = Gia_ManCo(p->pGia, Entry);
        assert( Gia_ObjIsAnd(Gia_ObjFanin0(pObj)) );
        Vec_IntWriteEntry( vRemain, i, Gia_ObjFaninLit0p(p->pGia, pObj) );
        // create new truth IDs
        Next = Vec_IntEntry(p->vTruthIds, Gia_ObjCioId(pObj));
        assert( Prev <= Next );
        Vec_IntPush( vTruthIdsNew, Next );
        Prev = Next;
    }
    // create a new GIA
    Gia_ManForEachObj( p->pGia, pObj, i )
        assert( pObj->fMark0 == 0 );
    for ( i = 0; i < Gia_ManCoNum(p->pGia); i++ )
        Gia_ManPatchCoDriver( p->pGia, i, 0 );
    Vec_IntForEachEntry( vRemain, Entry, i )
        Gia_ManAppendCo( p->pGia, Entry );
//    pGiaNew = Gia_ManCleanup( p->pGia );
    pGiaNew = Gia_ManCleanupOutputs( p->pGia, Gia_ManCoNum(p->pGia) - Vec_IntSize(vRemain) );
    Gia_ManStop( p->pGia );
    p->pGia = pGiaNew;
    Vec_IntFree( vRemain );
    // update truth IDs
    Vec_IntFree( p->vTruthIds );
    p->vTruthIds = vTruthIdsNew;
//    Vec_IntPrint( vTruthIdsNew );
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_NtkRecTruthCompare( int * p1, int * p2 ) 
{
    int Diff = Vec_StrEntry( s_pMan3->vSupps, *p1 ) - Vec_StrEntry( s_pMan3->vSupps, *p2 );
    if ( Diff )
        return Diff;
    return memcmp( Vec_MemReadEntry(s_pMan3->vTtMem, *p1), Vec_MemReadEntry(s_pMan3->vTtMem, *p2), sizeof(word) * s_pMan3->nWords ); 
}
void Abc_NtkRecDumpTt3( char * pFileName, int fBinary )
{
    FILE * pFile;
    char pBuffer[1000];
    Lms_Man_t * p = s_pMan3;
    Vec_Int_t * vEntries;
    word * pTruth;
    int i, Entry, nVars = p->nVars;
    int nEntries = Vec_MemEntryNum(p->vTtMem);
    if ( nEntries == 0 )
    {
        printf( "There is not truth tables.\n" );
        return;
    }
    pFile = fopen( pFileName, "wb" );
    if ( pFile == NULL )
    {
        printf( "The file cannot be opened.\n" );
        return;
    }
    p->vSupps = Vec_StrAlloc( nEntries );
    Vec_MemForEachEntry( p->vTtMem, pTruth, i )
        Vec_StrPush( p->vSupps, (char)Abc_TtSupportSize(pTruth, nVars) );
    vEntries = Vec_IntStartNatural( nEntries );
    qsort( (void *)Vec_IntArray(vEntries), (size_t)nEntries, sizeof(int), (int(*)(const void *,const void *))Abc_NtkRecTruthCompare );
    Vec_StrFreeP( &p->vSupps );
    // write the file
    Vec_IntForEachEntry( vEntries, Entry, i )
    {
        pTruth = Vec_MemReadEntry(p->vTtMem, Entry);
        if ( fBinary )
        {
            fwrite( pTruth, 1, sizeof(word) * p->nWords, pFile );
            continue;
        }
        Extra_PrintHex( pFile, (unsigned *)pTruth, nVars );
        fprintf( pFile, "  " );
//        Kit_DsdWriteFromTruth( pBuffer, (unsigned *)pTruth, nVars );
        Dau_DsdDecompose( pTruth, p->nVars, 0, (int)(nVars <= 10), pBuffer );
        fprintf( pFile, "%s\n", pBuffer );
    }
    fclose( pFile );
    Vec_IntFree( vEntries );
}

/**Function*************************************************************

  Synopsis    [Limit collector/profile caches to one target optimization.]

  Description [Storage is released when target optimization finishes.
  Profile links remain available for lazy union expansion. Repeated commands
  and library replacement cannot reuse stale class IDs or phases.]

  SideEffects []

  SeeAlso     [Lms_TargetPerform]

***********************************************************************/
void Abc_RecTargetCache3( int fStart )
{
    Lms_Man_t * p = s_pMan3;
    assert(p && p->nVars == 6);
    ABC_FREE(p->pTargetCanon);
    Vec_WecFreeP(&p->vTargetProfiles);
    ABC_FREE(p->pTargetNext);
    ABC_FREE(p->pTargetCounts);
    if ( !fStart ) return;
    if ( !p->vTruthPo ) Lms_ManPrepare(p);
    p->pTargetCanon = ABC_CALLOC(Lms_TargetCanon_t, LMS_TARGET_CACHE_SIZE);
    p->vTargetProfiles = Vec_WecStart(Vec_IntSize(p->vTruthPo)-1);
    p->pTargetNext = ABC_ALLOC(int, Gia_ManCoNum(p->pGia));
    p->pTargetCounts = ABC_ALLOC(int, Gia_ManCoNum(p->pGia));
}

/**Function*************************************************************

  Synopsis    [Order library outputs by area/depth profile and output index.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Lms_TargetProfileCompare( const void * pA, const void * pB )
{
    const Lms_TargetProfile_t * a = (const Lms_TargetProfile_t *)pA, * b = (const Lms_TargetProfile_t *)pB;
    if ( a->Key != b->Key ) return a->Key < b->Key ? -1 : 1;
    return (a->Po > b->Po) - (a->Po < b->Po);
}

/**Function*************************************************************

  Synopsis    [Group structures with identical area and pin-depth profiles.]

  Description [Equal profiles have identical DP and macro-cover costs. Retain
  the last PO, which wins the original reverse-chain tie, and link all of
  its structural alternatives for expansion only at a live union root.]

  SideEffects [Caches profile representatives and structural links.]

  SeeAlso     [Abc_RecTargetNext3]

***********************************************************************/
static Vec_Int_t * Lms_TargetProfiles( Lms_Man_t * p, int Class )
{
    Vec_Int_t * vReprs = Vec_WecEntry(p->vTargetProfiles, Class);
    Lms_TargetProfile_t * pSort;
    int i, Prev = -1, First = Vec_IntEntry(p->vTruthPo, Class);
    int Count = Vec_IntEntry(p->vTruthPo, Class+1) - First;
    if ( Vec_IntSize(vReprs) ) return vReprs;
    assert(Count > 0);
    pSort = ABC_ALLOC(Lms_TargetProfile_t, Count);
    for ( i = 0; i < Count; ++i )
    {
        pSort[i].Po = First+i;
        pSort[i].Key = (Vec_WrdEntry(p->vDelays, First+i) << 8) | (unsigned char)Vec_StrEntry(p->vAreas, First+i);
    }
    qsort(pSort, Count, sizeof(Lms_TargetProfile_t), Lms_TargetProfileCompare);
    for ( i = 0; i < Count; ++i )
    {
        int Po = pSort[i].Po;
        if ( i && pSort[i].Key != pSort[i-1].Key )
        { Vec_IntPush(vReprs, Prev); Prev = -1; }
        p->pTargetNext[Po] = Prev;
        p->pTargetCounts[Po] = Prev < 0 ? 1 : p->pTargetCounts[Prev]+1;
        Prev = Po;
    }
    Vec_IntPush(vReprs, Prev);
    Vec_IntSort(vReprs, 0);
    ABC_FREE(pSort);
    return vReprs;
}
/**Function*************************************************************

  Synopsis    [Return the next structure with the same area/depth profile.]

  Description []

  SideEffects []

  SeeAlso     [Lms_TargetProfiles]

***********************************************************************/
int Abc_RecTargetNext3( int Po )
{
    return Po < 0 ? -1 : s_pMan3->pTargetNext[Po];
}
/**Function*************************************************************

  Synopsis    [Return the number of structures linked from a representative.]

  Description []

  SideEffects []

  SeeAlso     [Lms_TargetProfiles]

***********************************************************************/
int Abc_RecTargetCount3( int Po )
{
    return Po < 0 ? 1 : s_pMan3->pTargetCounts[Po];
}
/**Function*************************************************************

  Synopsis    [Borrow library areas and packed pin depths for target selection.]

  Description [Arrays remain valid until the active library is replaced.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_RecTargetData3( const unsigned char ** ppAreas, const word ** ppDelays )
{
    *ppAreas = (const unsigned char *)Vec_StrArray(s_pMan3->vAreas);
    *ppDelays = Vec_WrdArray(s_pMan3->vDelays);
    return Gia_ManCoNum(s_pMan3->pGia);
}

// Borrow the profile representatives for a previously matched class. The
// one-level selector uses the same immutable library bank as target LMS.
/**Function*************************************************************

  Synopsis    [Borrow the cached profile representatives for a truth class.]

***********************************************************************/
int Abc_RecTargetProfiles3( int Class, const int ** ppPos )
{
    Vec_Int_t * vProfiles = Lms_TargetProfiles(s_pMan3, Class);
    *ppPos = Vec_IntArray(vProfiles);
    return Vec_IntSize(vProfiles);
}

/**Function*************************************************************

  Synopsis    [Evaluate a cut's library delay and area without mapper objects.]

  Description [The truth has minimal support and includes output polarity.
  Arrivals use the enumerator's sorted leaf order. Preserve the mapper's
  initial delay/area ranking, including unit cost for degenerate cuts.
  Reserve ABC_INFINITY for missing functions; cap matched delays below it.]

  SideEffects [Updates the canonical matching and library winner caches.]

  SeeAlso     [Abc_RecTargetCollect3]

***********************************************************************/
int Abc_RecTargetCost3( word Truth, int nLeaves, const int * pTimes, int * pArea, Lms_CutMatch_t * pMatch )
{
    Lms_Man_t * p = s_pMan3;
    unsigned Phase;
    float Times[6];
    int k, Id, Po, First, Last, Delay, Area, BestDelay = INT_MAX;
    *pArea = 1;
    pMatch->Class = -1;
    pMatch->Perm[0] = 0;
    pMatch->Phase = (unsigned char)(Truth & 1);
    if ( nLeaves < 2 ) return nLeaves ? Abc_MinInt(ABC_INFINITY-1, pTimes[0]) : 0;
    pMatch->Class = Id = Lms_TargetCanonLookup(p, Truth, nLeaves, pMatch->Perm, &Phase);
    pMatch->Phase = (unsigned char)Phase;
    *pArea = ABC_INFINITY;
    if ( Id < 0 ) return ABC_INFINITY;
    First = Vec_IntEntry(p->vTruthPo, Id);
    Last = Vec_IntEntry(p->vTruthPo, Id+1);
    if ( p->fLateFilter && Last-First > 2 )
    {
        int Base = 0;
        // Pin depths are at most 15. Normalize before conversion to float
        // so large integer arrivals retain their one-level differences.
        // Clipped early inputs cannot dominate the latest input, even when
        // subtracting the minimum alone would leave a large arrival span.
        for ( k = 0; k < nLeaves; ++k ) Base = Abc_MaxInt(Base, pTimes[k]-15);
        for ( k = 0; k < nLeaves; ++k ) Times[k] = (float)Abc_MaxInt(0, pTimes[(int)pMatch->Perm[k]]-Base);
        Po = Lms_EvalFind(p->pEval, Id, nLeaves, Times, &BestDelay);
        *pArea = (unsigned char)Vec_StrEntry(p->vAreas, Po);
        return Abc_MinInt(ABC_INFINITY-1, BestDelay+Base);
    }
    for ( Po = First; Po < Last; ++Po )
    {
        word Profile = Vec_WrdEntry(p->vDelays, Po);
        Delay = 0;
        for ( k = 0; k < nLeaves; ++k )
            Delay = Abc_MaxInt(Delay, pTimes[(int)pMatch->Perm[k]] + Lms_DelayGet(Profile, k));
        Area = (unsigned char)Vec_StrEntry(p->vAreas, Po);
        if ( BestDelay > Delay || (BestDelay == Delay && *pArea > Area) )
        { BestDelay = Delay; *pArea = Area; }
    }
    return Abc_MinInt(ABC_INFINITY-1, BestDelay);
}

/**Function*************************************************************

  Synopsis    [Check that the active library supports target-delay selection.]

  Description [Requires a prepared six-input library with unit AND costs.]

  SideEffects []

  SeeAlso     [Lms_TargetPerform]

***********************************************************************/
int Abc_RecTargetReady3( void )
{
    return s_pMan3 && s_pMan3->pGia && !s_pMan3->fFuncOnly &&
        !s_pMan3->fLibConstr && !s_pMan3->fXorCost && s_pMan3->nVars == 6;
}
/**Function*************************************************************

  Synopsis    [Check that the active library supports native XOR selection.]

***********************************************************************/
int Abc_RecTargetXorReady3( void )
{
    return s_pMan3 && s_pMan3->pGiaNative && s_pMan3->fXorCost &&
        !s_pMan3->fFuncOnly && !s_pMan3->fLibConstr && s_pMan3->nVars == 6;
}

/**Function*************************************************************

  Synopsis    [Merge AND and XOR banks, grouping outputs by exact truth.]

  Description [Keep identical structures once. Measure native costs after
  conversion, preserving the truth-class order required by Lms_ManStart.]

***********************************************************************/
static Gia_Man_t * Lms_GiaMergeTargetBanks( Gia_Man_t * pXor, Gia_Man_t * pAnd )
{
    Gia_Man_t * pGia = Gia_ManStart(Gia_ManObjNum(pXor)+Gia_ManObjNum(pAnd)), * pResult;
    Vec_Mem_t * vTruths = Vec_MemAlloc(1, 12);
    Vec_Wec_t * vGroups = Vec_WecAlloc(2000);
    Vec_Int_t * vSeen, * vGroup;
    Gia_Obj_t * pObj;
    int i, k, Lit, Class, nCos;
    assert(Gia_ManCiNum(pXor) == Gia_ManCiNum(pAnd));
    Gia_ManHashStart(pGia);
    Gia_ManConst0(pXor)->Value = Gia_ManConst0(pAnd)->Value = 0;
    Gia_ManForEachCi(pXor, pObj, i)
        pObj->Value = Gia_ManCi(pAnd, i)->Value = Gia_ManAppendCi(pGia);
    Gia_ManForEachAnd(pXor, pObj, i)
        pObj->Value = Gia_ManHashAnd(pGia, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj));
    Gia_ManForEachAnd(pAnd, pObj, i)
        pObj->Value = Gia_ManHashAnd(pGia, Gia_ObjFanin0Copy(pObj), Gia_ObjFanin1Copy(pObj));
    Gia_ManForEachCo(pXor, pObj, i)
        Gia_ManAppendCo(pGia, Gia_ObjFanin0Copy(pObj));
    Gia_ManForEachCo(pAnd, pObj, i)
        Gia_ManAppendCo(pGia, Gia_ObjFanin0Copy(pObj));
    Gia_ManHashStop(pGia);
    nCos = Gia_ManCoNum(pGia);
    vSeen = Vec_IntStart(2*Gia_ManObjNum(pGia));
    Vec_MemHashAlloc(vTruths, 10000);
    Gia_ManForEachCo(pGia, pObj, i)
    {
        Lit = Gia_ObjFaninLit0p(pGia, pObj);
        if ( Vec_IntEntry(vSeen, Lit) ) continue;
        Vec_IntWriteEntry(vSeen, Lit, 1);
        Class = Vec_MemHashInsert(vTruths, Gia_ObjComputeTruthTable(pGia, pObj));
        Vec_WecPush(vGroups, Class, Lit);
    }
    for ( i = 0; i < nCos; ++i ) Gia_ManPatchCoDriver(pGia, i, 0);
    Vec_WecForEachLevel(vGroups, vGroup, i)
        Vec_IntForEachEntry(vGroup, Lit, k)
            Gia_ManAppendCo(pGia, Lit);
    pResult = Gia_ManCleanupOutputs(pGia, nCos);
    Gia_ManStop(pGia);
    Vec_IntFree(vSeen);
    Vec_WecFree(vGroups);
    Vec_MemHashFree(vTruths);
    Vec_MemFree(vTruths);
    return pResult;
}

/**Function*************************************************************

  Synopsis    [Release the cached native library of the current thread/frame.]

  Description [Library mutation, frame changes, and ABC shutdown clear it.
  The caller's active manager must already have been restored.]

***********************************************************************/
void Abc_RecTargetXorClear3( void )
{
    if ( s_pMan3XorCache )
    {
        assert(s_pMan3 != s_pMan3XorCache);
        Lms_ManStop(s_pMan3XorCache);
        s_pMan3XorCache = NULL;
    }
    s_pMan3XorSource = NULL;
    s_pMan3XorFrame = NULL;
}

/**Function*************************************************************

  Synopsis    [Borrow a native library and save the caller-owned manager.]

  Description [An explicit XOR-cost library takes precedence over built-ins.]

***********************************************************************/
int Abc_RecTargetXorStart3( void ** ppSaved, int fVerbose )
{
    Lms_Man_t * pSaved = s_pMan3, * pSource = pSaved && pSaved->fXorCost ? pSaved : NULL, * p;
    Gia_Man_t * pGia, * pAnd;
    int nBytes;
    char * pData;
    *ppSaved = NULL;
    if ( pSaved && pSaved->pGiaNative )
    { Abc_Print(-1, "LMS XOR: a native optimization is already active.\n"); return 0; }
    if ( s_pMan3XorCache && (s_pMan3XorSource != pSource || s_pMan3XorFrame != Abc_FrameReadGlobalFrame()) )
        Abc_RecTargetXorClear3();
    if ( s_pMan3XorCache )
    {
        Lms_ManSetCurrent(s_pMan3XorCache);
        *ppSaved = pSaved;
        if ( fVerbose ) Abc_Print(1, "LMS XOR: reusing private %s library, %d structures.\n",
            pSource ? "user" : "combined built-in AND/XOR", Gia_ManCoNum(s_pMan3XorCache->pGia));
        return 1;
    }
    if ( pSource )
    {
        if ( !pSaved->pGia || pSaved->fLibConstr || pSaved->fFuncOnly || pSaved->nVars != 6 )
        { Abc_Print(-1, "LMS XOR: requires a six-input structure library.\n"); return 0; }
        pGia = Gia_ManDup(pSaved->pGia);
    }
    else
    {
        pData = Lms_BuiltinDecodeXor(&nBytes);
        if ( !pData )
        { Abc_Print(-1, "LMS XOR: cannot decode the built-in XOR library.\n"); return 0; }
        pGia = Gia_AigerReadFromMemory(pData, nBytes, 0, 1, 0);
        ABC_FREE(pData);
        pData = Lms_BuiltinDecode(&nBytes);
        pAnd = pData ? Gia_AigerReadFromMemory(pData, nBytes, 0, 1, 0) : NULL;
        ABC_FREE(pData);
        if ( !pGia || !pAnd )
        {
            Gia_ManStopP(&pGia);
            Gia_ManStopP(&pAnd);
            Abc_Print(-1, "LMS XOR: cannot load the combined built-in libraries.\n");
            return 0;
        }
        {
            Gia_Man_t * pMerged = Lms_GiaMergeTargetBanks(pGia, pAnd);
            Gia_ManStop(pGia);
            Gia_ManStop(pAnd);
            pGia = pMerged;
        }
    }
    if ( !pGia || Gia_ManCiNum(pGia) != 6 || Gia_ManRegNum(pGia) || !Gia_ManCoNum(pGia) ||
         Gia_ManXorNum(pGia) || pGia->pMuxes || Gia_ManBufNum(pGia) )
    {
        Gia_ManStopP(&pGia);
        Abc_Print(-1, "LMS XOR: invalid serialized XOR structure library.\n");
        return 0;
    }
    // Register truth/class IDs from the ordinary AIG, then measure the
    // actual native topology. Native hashing can reduce per-output area.
    p = Lms_ManStart(pGia, 6, 32, 0, 0);
    p->pGiaNative = Gia_ManDupMuxes(pGia, 0);
    p->fXorCost = 1;
    s_pMan3XorCache = p;
    s_pMan3XorSource = pSource;
    s_pMan3XorFrame = Abc_FrameReadGlobalFrame();
    Lms_ManSetCurrent(p);
    *ppSaved = pSaved;
    if ( fVerbose ) Abc_Print(1, "LMS XOR: private %s library, %d structures; unit AND/XOR area and delay.\n",
        pSource ? "user" : "combined built-in AND/XOR", Gia_ManCoNum(pGia));
    return 1;
}
/**Function*************************************************************

  Synopsis    [Restore the caller's manager after a native-library borrow.]

***********************************************************************/
void Abc_RecTargetXorStop3( void * pSaved )
{
    Lms_Man_t * p = s_pMan3;
    assert(p && p->pGiaNative && p == s_pMan3XorCache);
    (void)p;
    Lms_ManSetCurrent((Lms_Man_t *)pSaved);
}
/**Function*************************************************************

  Synopsis    [Collect library alternatives without selecting a mapping.]

  Description [Reuse the match saved during costing. Canonical leaf literals
  carry input phases. The saved PO and output phase identify the exact
  structure used in reconstruction.]

  SideEffects [Adds bindings and profiles to the target candidate bank.]

  SeeAlso     [Lms_TargetPerform]

***********************************************************************/
int Abc_RecTargetCollect3( void * pData, int Root, int n, const int * pLeaves, word Truth, const Lms_CutMatch_t * pMatch )
{
    Lms_Man_t * p = s_pMan3;
    Vec_Int_t * vProfiles;
    int k, Leaves[6];
    if ( n < 2 )
    {
        if ( n ) Leaves[0] = Abc_Var2Lit(pLeaves[0], 0);
        Lms_TargetCut(pData, Root, n, Leaves, (int)(Truth & 1), NULL, 1);
        return 1;
    }
    if ( pMatch->Class < 0 ) return 1;
    for ( k = 0; k < n; ++k )
        Leaves[k] = Abc_Var2Lit(pLeaves[(int)pMatch->Perm[k]], (pMatch->Phase >> k) & 1);
    vProfiles = Lms_TargetProfiles(p, pMatch->Class);
    Lms_TargetCut(pData, Root, n, Leaves, (pMatch->Phase >> n) & 1,
        Vec_IntArray(vProfiles), Vec_IntSize(vProfiles));
    return 1;
}

/**Function*************************************************************

  Synopsis    [Compile a saved library structure without rematching.]

  Description []

  SideEffects [Uses the library's temporary node labels.]

  SeeAlso     [Abc_RecTargetCollect3]

***********************************************************************/
void Abc_RecTargetRecipe3( int Po, Vec_Int_t * vProgram )
{
    Lms_Man_t * p = s_pMan3;
    Gia_Man_t * pLib = p->pGia;
    Gia_Obj_t * pObj, * pCo;
    int i, k;
    pCo = Gia_ManCo(pLib, Po);
    if ( pLib->vTtNodes == NULL ) pLib->vTtNodes = Vec_IntAlloc(256);
    Gia_ObjCollectInternal(pLib, Gia_ObjFanin0(pCo));
    // Six local input slots, then the ANDs in the same DFS order as emission.
    Vec_IntPush(vProgram, Vec_IntSize(pLib->vTtNodes));
    Gia_ManForEachObjVec(pLib->vTtNodes, pLib, pObj, i)
    {
        pObj->fMark0 = 0;
        for ( k = 0; k < 2; ++k )
        {
            Gia_Obj_t * pFan = k ? Gia_ObjFanin1(pObj) : Gia_ObjFanin0(pObj);
            int Index = Gia_ObjIsAnd(pFan) ? Gia_ObjNum(pLib, pFan) + 6 : Gia_ObjCioId(pFan);
            assert(Gia_ObjIsAnd(pFan) || Gia_ObjIsCi(pFan));
            Vec_IntPush(vProgram, Abc_Var2Lit(Index, k ? Gia_ObjFaninC1(pObj) : Gia_ObjFaninC0(pObj)));
        }
    }
    assert(Vec_IntSize(pLib->vTtNodes) > 0);
    Vec_IntPush(vProgram, Abc_Var2Lit(6+Vec_IntSize(pLib->vTtNodes)-1, Gia_ObjFaninC0(pCo)));
}

// Native recipes retain the two-literal format. Local fanins are sorted
// ascending for AND and descending for XOR, independently of DFS numbering.
/**Function*************************************************************

  Synopsis    [Encode a native structure using ordered AND/XOR fanin pairs.]

***********************************************************************/
void Abc_RecTargetRecipeXor3( int Po, Vec_Int_t * vProgram )
{
    Gia_Man_t * pLib = s_pMan3->pGiaNative;
    Gia_Obj_t * pObj, * pCo = Gia_ManCo(pLib, Po);
    int i, k, Lits[2];
    if ( pLib->vTtNodes == NULL ) pLib->vTtNodes = Vec_IntAlloc(256);
    if ( pLib->vTtNums == NULL ) pLib->vTtNums = Vec_IntStart(Gia_ManObjNum(pLib));
    Gia_ObjCollectInternal(pLib, Gia_ObjFanin0(pCo));
    Vec_IntPush(vProgram, Vec_IntSize(pLib->vTtNodes));
    Gia_ManForEachObjVec(pLib->vTtNodes, pLib, pObj, i)
    {
        pObj->fMark0 = 0;
        for ( k = 0; k < 2; ++k )
        {
            Gia_Obj_t * pFan = k ? Gia_ObjFanin1(pObj) : Gia_ObjFanin0(pObj);
            int Index = Gia_ObjIsAnd(pFan) ? Gia_ObjNum(pLib, pFan) + 6 : Gia_ObjCioId(pFan);
            assert(Gia_ObjIsAnd(pFan) || Gia_ObjIsCi(pFan));
            Lits[k] = Abc_Var2Lit(Index, k ? Gia_ObjFaninC1(pObj) : Gia_ObjFaninC0(pObj));
        }
        if ( (Lits[0] > Lits[1]) != Gia_ObjIsXor(pObj) ) ABC_SWAP(int, Lits[0], Lits[1]);
        Vec_IntPushTwo(vProgram, Lits[0], Lits[1]);
    }
    assert(Vec_IntSize(pLib->vTtNodes) > 0);
    Vec_IntPush(vProgram, Abc_Var2Lit(6+Vec_IntSize(pLib->vTtNodes)-1, Gia_ObjFaninC0(pCo)));
}

/**Function*************************************************************

  Synopsis    [Return the loaded library's input count.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_NtkRecInputNum3()
{
    return Gia_ManCiNum(s_pMan3->pGia);
}
int Abc_NtkRecIsRunning3()
{
    return s_pMan3 != NULL;
}
Gia_Man_t * Abc_NtkRecGetGia3()
{
    abctime clk = Abc_Clock();
    printf( "Before normalizing: Library has %d classes and %d AIG subgraphs with %d AND nodes.\n", 
        Vec_MemEntryNum(s_pMan3->vTtMem), Gia_ManPoNum(s_pMan3->pGia), Gia_ManAndNum(s_pMan3->pGia) );
    Lms_GiaNormalize( s_pMan3 );
    printf( "After normalizing:  Library has %d classes and %d AIG subgraphs with %d AND nodes.\n", 
        Vec_MemEntryNum(s_pMan3->vTtMem), Gia_ManPoNum(s_pMan3->pGia), Gia_ManAndNum(s_pMan3->pGia) );
    Abc_PrintTime( 1, "Normalization runtime", Abc_Clock() - clk );
    s_pMan3->fLibConstr = 0;
    return s_pMan3->pGia;
}
void Abc_NtkRecPs3(int fPrintLib)
{
    Lms_ManPrint( s_pMan3 );
}
void Abc_NtkRecStart3( Gia_Man_t * p, int nVars, int nCuts, int fFuncOnly, int fVerbose )
{
    assert( s_pMan3 == NULL );
    Lms_ManSetCurrent( Lms_ManStart(p, nVars, nCuts, fFuncOnly, fVerbose) );
}
// Invoked only by &if -y when no manager was explicitly installed. Parsing
// needs writable storage because the AIGER reader edits symbol delimiters.
/**Function*************************************************************

  Synopsis    [Lazily load the compiled-in six-input LMS library.]

  Description [Returns 1 on success and 0 on failure. An existing manager
  takes precedence; messages and errors use their respective streams.]

  SideEffects [Decodes the library and installs an LMS manager.]

  SeeAlso     [Abc_NtkRecStart3 Abc_NtkRecStop3]

***********************************************************************/
int Abc_NtkRecStartBuiltin3( FILE * pOut, FILE * pError )
{
    char * pCopy;
    int nBytes;
    Gia_Man_t * pGia;
    if ( s_pMan3 ) return 1;
    pCopy = Lms_BuiltinDecode(&nBytes);
    if ( !pCopy )
    {
        fprintf(pError, "Error: could not decode the built-in LMS library.\n");
        return 0;
    }
    pGia = Gia_AigerReadFromMemory(pCopy, nBytes, 0, 1, 0);
    ABC_FREE(pCopy);
    if ( !pGia || Gia_ManCiNum(pGia) != 6 || Gia_ManRegNum(pGia) || !Gia_ManCoNum(pGia) )
    {
        Gia_ManStopP(&pGia);
        fprintf(pError, "Error: could not load the built-in LMS library.\n");
        return 0;
    }
    ABC_FREE(pGia->pName);
    pGia->pName = Abc_UtilStrsav((char *)"lms_builtin");
    Abc_NtkRecStart3(pGia, 6, 32, 0, 0);
    fprintf(pOut, "LMS: using built-in generated library (%d bytes); exact winner cache enabled.\n", nBytes);
    return 1;
}
/**Function*************************************************************

  Synopsis    [Select unit XOR costs before preparing the loaded library.]

  Description []

  SideEffects [Updates the active LMS manager.]

  SeeAlso     [Abc_NtkRecStart3]

***********************************************************************/
void Abc_NtkRecXorMode3( void )
{
    assert(s_pMan3 && !s_pMan3->vDelays);
    Abc_RecTargetXorClear3();
    s_pMan3->fXorCost = 1;
    Abc_Print(1, "LMS: unit AND/XOR cost model; library and results remain ordinary AIGs.\n");
}

void Abc_NtkRecStop3()
{
    assert( s_pMan3 != NULL );
    Abc_RecTargetXorClear3();
    Lms_ManStop( s_pMan3 );
    Lms_ManSetCurrent( NULL );
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
