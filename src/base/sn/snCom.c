/**CFile****************************************************************

  FileName    [snCom.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [ABC command handlers and manager ownership for the SN design interface.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: snCom.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

// Expose the buffered FILE adapters for gzip output before including stdio.
#if defined(__linux__) && !defined(_GNU_SOURCE) && !defined(ABC_STDIO_REDIRECT)
#define _GNU_SOURCE
#elif defined(__APPLE__) && !defined(_DARWIN_C_SOURCE) && !defined(ABC_STDIO_REDIRECT)
#define _DARWIN_C_SOURCE
#endif

// Expose POSIX declarations (notably readlink) in strict C99 builds. Feature-test
// macros must precede every system header; respect an explicitly selected level.
#if !defined(_MSC_VER) && !defined(__MINGW32__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#define SN_LIBERTY_USE_ZLIB
#include "sn.h"
#include "snCom.h"
#include "snMiniAig.h"
#include "snBlast.h"
#include "snGia.h"
#include "snRead.h"
#include "snRetime.h"
#include <errno.h>
#include "snLowerMem.h"
#include "snCheck.h"
#include "snAigCost.h"
#include "base/parter/parterRun.h"
#include "snMiniGate.h"
#include "snMiniLut.h"
#include "snMapDff.h"
#include "snMapFf.h"
#include "snMapLut.h"
#include "snMapTech.h"
#include "snMux.h"
#include "snMux4.h"
#include "snOptArith.h"
#include "base/main/mainInt.h"
#include "map/mio/mio.h"
#include "misc/util/utilNam.h"
#include "snMio.h"
#include "snNtk.h"
#include "snMapCell.h"
#include "snStitch.h"
#include "snClock.h"
#include "map/scl/sclLib.h"
#include "map/amap/amap.h"
#include "map/mapper/mapper.h"

#include <ctype.h>
#include <limits.h>

#if defined(_MSC_VER) || defined(__MINGW32__)
#include <io.h>
#include <process.h>
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/types.h>
#if !defined(__wasm)
#include <sys/wait.h>
#endif
#include <unistd.h>
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif
#endif

ABC_NAMESPACE_IMPL_START

/**Function*************************************************************

  Synopsis    [Selects aggregate SN profiling for the current ABC frame.]

***********************************************************************/
static int Sn_CompactProfile( Abc_Frame_t * pAbc )
{
    const char * pFlag = Cmd_FlagReadByName(pAbc, "snprofile");
    return pFlag && (!*pFlag || !strcmp(pFlag,"1"));
}

static int64_t Sn_ProfileTimeNs( void )
{
    return (int64_t)Abc_ClockHr();
}

static sn_profile_t * Sn_ProfileStart( sn_profile_t * p, Abc_Frame_t * pAbc, const char * command, int verbose )
{
    int compact = Sn_CompactProfile(pAbc);
    if ( !compact && !verbose ) return NULL;
    memset(p,0,sizeof(*p));
    p->command = command;
    p->out = Abc_FrameReadOut(pAbc);
    p->compact = compact != 0;
    p->now = Sn_ProfileTimeNs;
    p->last = p->stamp = p->start = p->now();
    p->keys[p->count++] = "setup";
    return p;
}

typedef struct Sn_TargetIdentity_t_
{
    uint64_t Size, Hash;
} Sn_TargetIdentity_t;

enum
{
    SN_COMMAND_TECH_GENERIC = 0,
    SN_COMMAND_TECH_XILINX_ULTRASCALE
};

static int Sn_CommandRead( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandReadLib( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandWriteLib( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapCell( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandSlang( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandGen( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandCollapse( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandOptArith( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandWrapArith( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandOptMux4( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandRetime( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandCheck( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapMem( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandLowerMem( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapDsp( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapAdd( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapDff( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapFf( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapSrl( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandOptMux( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandBlast( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandStitch( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandPut( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandMapLut( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandWrite( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandPs( Abc_Frame_t * pAbc, int argc, char ** argv );
static int Sn_CommandStatus( Abc_Frame_t * pAbc, int argc, char ** argv );
static const char * Sn_ManPutStatus( const Sn_Man_t * p, Gia_Man_t * pGia );
static const char * Sn_ManPutNtkStatus( const Sn_Man_t * p, Abc_Ntk_t * pNtk );

extern int tmpFile( const char * pPrefix, const char * pSuffix, char ** ppFileName );

/**Function*************************************************************

  Synopsis    [Borrows the SN manager owned by this ABC frame.]

***********************************************************************/
Sn_Man_t * Sn_AbcGetMan( Abc_Frame_t * pAbc )
{
    return (Sn_Man_t *)pAbc->pAbcSn;
}

/**Function*************************************************************

  Synopsis    [Destroys the manager, optional attachment and owned design.]

***********************************************************************/
void Sn_ManFree( Sn_Man_t * p )
{
    if ( p == NULL )
        return;
    if ( p->fBoundary )
        sn_blast_boundary_destroy( &p->Boundary );
    if ( p->pExtra ) p->pExtraHooks->destroy(p->pExtra);
    sn_design_destroy( p->pDesign );
    sn_design_destroy( p->pCecSpec );
    Sn_CecLowerFree( p->vCecLower );
    sn_vec_destroy( &p->TargetModels );
    Vec_StrFreeP( &p->vTargetScl );
    Vec_IntFreeP(&p->vCecDescriptor);
    ABC_FREE( p );
}

/**Function*************************************************************

  Synopsis    [Publishes a manager while retaining selected mapping identities.]

***********************************************************************/
static void Sn_AbcUpdateMan( Abc_Frame_t * pAbc, Sn_Man_t * p )
{
    Sn_Man_t * pOld = Sn_AbcGetMan(pAbc);
    // Reading another design invalidates extraction, not the selected target
    // identities. Actual model membership is checked again before legalization.
    if ( p && pOld && !p->TargetModels.size )
    {
        sn_vec_dup(Sn_TargetIdentity_t, &p->TargetModels, &pOld->TargetModels);
        p->TargetGenlibSignature = pOld->TargetGenlibSignature;
    }
    // Move the snapshot only on publication. Work copies borrow no timing
    // storage and cannot invalidate the current target on failure.
    if ( p && pOld )
    {
        p->vTargetScl = pOld->vTargetScl;
        pOld->vTargetScl = NULL;
        p->TargetFlags = pOld->TargetFlags;
    }
    // Reads start at revision one. Successful copy-on-write edits can keep
    // the old design as the reference without copying it again.
    if ( p && pOld && p->Revision > 1 )
        p->CecWrap = pOld->CecWrap;
    if ( p && pOld && p->Revision > 1 && pOld->fCecSave &&
         (pOld->pCecSpec || pOld->Revision == pOld->CecReadRevision) )
    {
        p->fCecSave = 1;
        p->CecTop = pOld->pCecSpec ? pOld->CecTop : pOld->Top;
        p->pCecSpec = pOld->pCecSpec ? pOld->pCecSpec : pOld->pDesign;
        if ( pOld->pCecSpec ) pOld->pCecSpec = NULL;
        else pOld->pDesign = NULL;
        p->vCecLower = pOld->vCecLower;
        pOld->vCecLower = NULL;
    }
    Sn_ManFree( Sn_AbcGetMan(pAbc) );
    pAbc->pAbcSn = p;
}

/**Function*************************************************************

  Synopsis    [Adopts a design and initializes its command provenance.]

***********************************************************************/
static Sn_Man_t * Sn_ManAlloc( sn_design_t * pDesign, sn_module_id_t Top )
{
    Sn_Man_t * p;
    size_t i;
    assert( pDesign != NULL );
    assert( Top < pDesign->modules.size );
    p = ABC_CALLOC( Sn_Man_t, 1 );
    assert( p != NULL );
    p->pDesign = pDesign;
    p->Top = Top;
    p->Name = sn_design_get_module_const( pDesign, Top )->name;
    p->Revision = p->CecReadRevision = 1;
    for ( i = 0; i < pDesign->modules.size; i++ )
        if ( !(sn_design_get_module_const(pDesign, (sn_module_id_t)i)->flags & SN_MODULE_PRIMITIVE) &&
             sn_module_is_technology_primitive(sn_design_get_module_const(pDesign, (sn_module_id_t)i)) )
        {
            p->Technology = SN_COMMAND_TECH_XILINX_ULTRASCALE;
            break;
        }
    p->BlastModule = SN_INVALID_ID;
    p->BlastName = SN_INVALID_ID;
    p->LastBlastModule = SN_INVALID_ID;
    p->LastBlastName = SN_INVALID_ID;
    sn_blast_boundary_init( &p->Boundary );
    p->fBoundary = 1;
    return p;
}

/**Function*************************************************************

  Synopsis    [Invalidates extraction provenance after a logical edit.]

***********************************************************************/
void Sn_ManAdvanceRevision( Sn_Man_t * p )
{
    assert( p && p->Revision != ULLONG_MAX );
    p->Revision++;
    p->fBlasted = 0;
    Vec_IntFreeP(&p->vCecDescriptor);
    p->pLastAnalysis = NULL;
    p->BlastModule = SN_INVALID_ID;
    p->BlastName = SN_INVALID_ID;
}

static int Sn_FileHasSuffix( const char * pFileName, const char * pSuffix )
{
    size_t nFileName = strlen( pFileName );
    size_t nSuffix = strlen( pSuffix );
    return nFileName >= nSuffix && strcmp( pFileName + nFileName - nSuffix, pSuffix ) == 0;
}

/**Function*************************************************************

  Synopsis    [Checks that this frame has a current SN design.]

***********************************************************************/
int Sn_CommandCheckDesign( Abc_Frame_t * pAbc )
{
    if ( Sn_AbcGetMan(pAbc) != NULL )
        return 1;
    Abc_Print( -1, "There is no current SN design.\n" );
    return 0;
}

/**Function*************************************************************

  Synopsis    [Resolves a literal module name or a decimal module ID.]

***********************************************************************/
sn_module_id_t Sn_CommandModuleId( const sn_design_t * d, const char * name )
{
    sn_module_id_t id = sn_design_find_module(d,name);
    unsigned value = 0;
    const unsigned char * digit;
    if ( id != SN_INVALID_ID || name[0] != 'm' ) return id;
    if ( !name[1] ) return SN_INVALID_ID;
    for ( digit = (const unsigned char *)name+1; *digit; ++digit )
    {
        if ( *digit < '0' || *digit > '9' || value > (UINT_MAX-(*digit-'0'))/10 ) return SN_INVALID_ID;
        value = 10*value+(*digit-'0');
    }
    if ( value >= d->modules.size ) return SN_INVALID_ID;
    return (sn_module_id_t)value;
}

static void Sn_AigCostPrintProfile( const sn_design_t * d, const Sn_AigCost_t * p, FILE * out, const char * prefix );

/**Function*************************************************************

  Synopsis    [Reports measured local logic and occurrence-weighted storage costs.]

***********************************************************************/
void Sn_AigCostPrint( const sn_design_t * d, const Sn_AigCost_t * cost, int verbose, FILE * out )
{
    unsigned i;
    if ( verbose )
        for ( i = 0; i < cost->nModules; ++i )
        {
            const Sn_AigCostModule_t * m = cost->pModules+i;
            const char * name;
            if ( !m->fSelected ) continue;
            name = sn_name_get(&d->names,sn_design_get_module_const(d,i)->name);
            if ( !m->Known )
                fprintf(out,"  %s (m%u): area unknown (%s); %llu occurrences.\n",name,i,
                    m->UnknownReason[0] ? m->UnknownReason : "no supported model",(unsigned long long)m->Occurrences);
            else
                fprintf(out,"  %s (m%u): %llu ANDs, %u local levels, %llu flop bits, %llu SRAM bits, area %.9g; %llu occurrences.\n",
                    name,i,(unsigned long long)m->Ands,m->Levels,(unsigned long long)m->FlopBits,
                    (unsigned long long)m->SramBits,m->LocalArea,(unsigned long long)m->Occurrences);
        }
    fprintf(out,"AIG characterization: %u characterized masters, %u unknown; %llu unique ANDs, %u maximum local levels, %llu flop bits, %llu SRAM bits, known area %.9g.\n",
        cost->nCharacterized,cost->nOpaque,(unsigned long long)cost->Ands,cost->MaxLevels,
        (unsigned long long)cost->FlopBits,(unsigned long long)cost->SramBits,cost->LocalArea);
    fprintf(out,"Expanded AIG costs: %llu ANDs, %llu flop bits, %llu SRAM bits, known area %.9g AND equivalents; unknown masters excluded.\n",
        (unsigned long long)cost->ExpandedAnds,(unsigned long long)cost->ExpandedFlopBits,
        (unsigned long long)cost->ExpandedSramBits,cost->ExpandedArea);
    if ( verbose ) Sn_AigCostPrintProfile( d, cost, out, "" );
}

/**Function*************************************************************

  Synopsis    [Characterizes each master without flattening hierarchy or changing logic.]

***********************************************************************/
static int Sn_CommandAigCost( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc);
    Sn_AigCost_t * cost = NULL;
    const char * name = NULL;
    char error[512] = {0};
    double flop = 8, sram = 0.5;
    unsigned top;
    int i, all = 0, verbose = 0;
    sn_profile_t Timer, * monitor;
    abctime start = Abc_Clock();
    for ( i = 1; i < argc; ++i )
    {
        if ( !strcmp(argv[i],"-a") ) all = 1;
        else if ( !strcmp(argv[i],"-v") ) verbose = 1;
        else if ( !strcmp(argv[i],"-M") && i+1 < argc ) name = argv[++i];
        else if ( (!strcmp(argv[i],"-D") || !strcmp(argv[i],"-R")) && i+1 < argc )
        {
            int isFlop = argv[i][1] == 'D';
            const char * text = argv[++i];
            char * end;
            double value = strtod(text,&end);
            if ( !*text || *end || !isfinite(value) || value <= 0 ) goto usage;
            if ( isFlop ) flop = value; else sram = value;
        }
        else goto usage;
    }
    if ( name && all ) goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) ) return 1;
    top = name ? Sn_CommandModuleId(p->pDesign,name) : p->Top;
    if ( top == SN_INVALID_ID )
    { fprintf(Abc_FrameReadErr(pAbc),"Unknown module: %s\n",name); return 1; }
    monitor = Sn_ProfileStart(&Timer,pAbc,"@aig_cost",verbose);
    if ( !Sn_AigCostComputeMonitored(p->pDesign,top,all,monitor,
                                 flop,sram,&cost,error,sizeof(error)) )
    { fprintf(Abc_FrameReadErr(pAbc),"AIG characterization: %s\n",error); return 1; }
    Sn_AigCostPrint(p->pDesign,cost,monitor && !monitor->compact,Abc_FrameReadOut(pAbc));
    if ( monitor && monitor->compact )
    {
        Sn_AigCostPrintProfile(p->pDesign,cost,monitor->out,sn_profile_prefix(monitor));
        fprintf(monitor->out,"[snprofile] @aig_cost characterized=%u unknown=%u local_ANDs=%llu "
                "expanded_ANDs=%llu levels=%u flop_bits=%llu sram_bits=%llu\n",cost->nCharacterized,
                cost->nOpaque,(unsigned long long)cost->Ands,(unsigned long long)cost->ExpandedAnds,
                cost->MaxLevels,(unsigned long long)cost->ExpandedFlopBits,(unsigned long long)cost->ExpandedSramBits);
    }
    fprintf(Abc_FrameReadOut(pAbc),"AIG characterization time: %.6f s. Levels are local to each master, with child and storage boundaries cut.\n",
        (double)(Abc_Clock()-start)/CLOCKS_PER_SEC);
    Sn_AigCostFree(cost);
    return 0;
usage:
    Abc_Print(-2,"usage: @aig_cost [-M module | -a] [-D flop_area] [-R sram_area] [-vh]\n");
    Abc_Print(-2,"\t         measure local structurally hashed AIG nodes and levels without changing the design\n");
    Abc_Print(-2,"\t-M str : module name or mID [default = current top and its reachable masters]\n");
    Abc_Print(-2,"\t-a     : characterize all definitions; expanded totals still use the current top\n");
    Abc_Print(-2,"\t-D num : positive area per flop bit [default = 8]\n");
    Abc_Print(-2,"\t-R num : positive area per SRAM bit [default = 0.5]\n");
    Abc_Print(-2,"\t-v     : report local costs, occurrences, operator costs, structural duplicates and shift tables\n");
    Abc_Print(-2,"\t         set snprofile for compact aggregate profiling without per-module listings\n");
    Abc_Print(-2,"\t         local levels are not full-hierarchy delay; unsupported or opaque areas remain unknown\n");
    return 1;
}

/**Function*************************************************************

  Synopsis    [Partitions local workloads or previews their indivisible groups.]

***********************************************************************/
static int Sn_CommandPartition( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc);
    Sn_AigCost_t * cost = NULL;
    Prt_SnModel_t * model = NULL;
    Prt_RunOptions_t options;
    Prt_RunStats_t stats;
    sn_design_t * result = NULL;
    const char * name = NULL;
    char error[512] = {0};
    double cap = 100000, flop = 8, sram = 0.5, blocked = 0, total = 0;
    unsigned top, id, v, known = 0, unknown = 0, oversized = 0;
    int i, all = 0, verbose = 0, preview = 0, ok = 0;
    abctime start = Abc_Clock();
    Prt_RunOptionsDefault(&options);
    for ( i = 1; i < argc; ++i )
    {
        if ( !strcmp(argv[i],"-a") ) all = 1;
        else if ( !strcmp(argv[i],"-v") ) verbose = 1;
        else if ( !strcmp(argv[i],"-p") ) preview = 1;
        else if ( !strcmp(argv[i],"-M") && i+1 < argc ) name = argv[++i];
        else if ( (!strcmp(argv[i],"-A") || !strcmp(argv[i],"-D") || !strcmp(argv[i],"-R") || !strcmp(argv[i],"-B")) && i+1 < argc )
        {
            int option = argv[i][1];
            const char * text = argv[++i];
            char * end;
            double value = strtod(text,&end);
            if ( !*text || *end || !isfinite(value) || value < 0 || (value == 0 && option != 'B') ) goto usage;
            if ( option == 'B' ) { if ( value > 100 ) goto usage; options.Partition.BalanceTolerance = value/100; }
            else if ( option == 'A' ) cap = value;
            else if ( option == 'D' ) flop = value;
            else sram = value;
        }
        else if ( (!strcmp(argv[i],"-S") || !strcmp(argv[i],"-P") || !strcmp(argv[i],"-J") || !strcmp(argv[i],"-C")) && i+1 < argc )
        {
            int option = argv[i][1];
            const unsigned char * text = (const unsigned char *)argv[++i];
            unsigned value = 0;
            if ( !*text ) goto usage;
            for ( ; *text; ++text )
            {
                if ( *text < '0' || *text > '9' || value > (UINT_MAX-(*text-'0'))/10 ) goto usage;
                value = 10*value+(*text-'0');
            }
            if ( option == 'S' ) options.Partition.Seed = value;
            else if ( option == 'C' ) { if ( value > 16 ) goto usage; options.nCoarseLevels = value; }
            else if ( option == 'P' ) { if ( value > 1000 ) goto usage; options.Partition.nPasses = value; }
            else { if ( value > 1000000 ) goto usage; options.nMaxSplits = value; }
        }
        else goto usage;
    }
    if ( name && all ) goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) ) return 1;
    top = name ? Sn_CommandModuleId(p->pDesign,name) : p->Top;
    if ( top == SN_INVALID_ID )
    { fprintf(Abc_FrameReadErr(pAbc),"Unknown module: %s\n",name); return 1; }
    if ( !sn_design_check(p->pDesign,Abc_FrameReadErr(pAbc),false) ) return 1;
    if ( !preview )
    {
        Sn_Man_t * next;
        options.Top = top; options.fAll = all;
        options.MaxArea = cap; options.FlopArea = flop; options.SramArea = sram;
        options.pLog = verbose ? Abc_FrameReadOut(pAbc) : NULL;
        if ( !Prt_SnPartition(p->pDesign,&options,&result,&stats,error,sizeof(error)) )
        { fprintf(Abc_FrameReadErr(pAbc),"Partition: %s\n",error); return 1; }
        next = Sn_ManAlloc(result,p->Top);
        next->Revision = p->Revision;
        // Preserve diagnostic history without keeping a usable stale boundary.
        next->fLastBlast = p->fLastBlast;
        next->LastBlastModule = p->LastBlastModule;
        next->LastBlastName = p->LastBlastName;
        next->LastBlastRevision = p->LastBlastRevision;
        next->BlastMode = p->BlastMode;
        next->BlastBoundarySignature = p->BlastBoundarySignature;
        next->pExtra = p->pExtra;
        next->pExtraHooks = p->pExtraHooks;
        p->pExtra = NULL;
        p->pExtraHooks = NULL;
        Sn_ManAdvanceRevision(next);
        Sn_AbcUpdateMan(pAbc,next);
        fprintf(Abc_FrameReadOut(pAbc),"Partition: %u splits, %u added part masters, %u relaxed splits, %u unknown and %u indivisible masters retained; known local area %.9g -> %.9g; cap %.9g verified for remaining masters.\n",
            stats.nSplits,stats.nParts,stats.nRelaxed,stats.nUnknown,stats.nIndivisible,stats.InitialArea,stats.FinalArea,cap);
        fprintf(Abc_FrameReadOut(pAbc),"Generated interfaces: %llu input bits, %llu output bits (cumulative); CPU %.6f s.\n",
            (unsigned long long)stats.InputBits,(unsigned long long)stats.OutputBits,(double)(Abc_Clock()-start)/CLOCKS_PER_SEC);
        return 0;
    }
    if ( !Sn_AigCostCompute(p->pDesign,top,all,flop,sram,&cost,error,sizeof(error)) ) goto done;
    for ( id = 0; id < cost->nModules; ++id )
    {
        const Sn_AigCostModule_t * cm = cost->pModules+id;
        const sn_module_t * m = sn_design_get_module_const(p->pDesign,id);
        const char * module = sn_name_get(&p->pDesign->names,m->name);
        double over = 0;
        if ( !cm->fSelected ) continue;
        if ( !cm->Known )
        {
            ++unknown;
            fprintf(Abc_FrameReadOut(pAbc),"  %s (m%u): skipped unknown cost (%s).\n",module,id,cm->UnknownReason);
            continue;
        }
        if ( !Prt_SnBuild(m,cm,&model,error,sizeof(error)) ) goto done;
        ++known;
        total += cm->LocalArea;
        for ( v = 0; v < model->pGraph->nObjs; ++v )
            if ( model->pGraph->pObjWeight[v] > cap ) over += model->pGraph->pObjWeight[v];
        blocked += over;
        oversized += cm->LocalArea > cap;
        if ( verbose || cm->LocalArea > cap )
            fprintf(Abc_FrameReadOut(pAbc),"  %s (m%u): local %.9g; %u objects, %u groups, %u SCCs; largest group %.9g (o%u), SCC %.9g (o%u); over-cap SCC area %.9g.\n",
                module,id,cm->LocalArea,model->nMovable,model->nGroups,model->nScc,
                model->MaxGroupWeight,model->MaxGroupObject,model->MaxSccWeight,model->MaxSccObject,over);
        Prt_SnFree(model);
        model = NULL;
    }
    fprintf(Abc_FrameReadOut(pAbc),"Partition preview: %u known masters, %u unknown, %u above local cap %.9g; indivisible over-cap area %.9g of %.9g (%.3f%%).\n",
        known,unknown,oversized,cap,blocked,total,total > 0 ? 100*blocked/total : 0);
    fprintf(Abc_FrameReadOut(pAbc),"Partition preview CPU: %.6f s. Design unchanged.\n",(double)(Abc_Clock()-start)/CLOCKS_PER_SEC);
    ok = 1;
done:
    if ( !ok ) fprintf(Abc_FrameReadErr(pAbc),"Partition preview: %s\n",error);
    Prt_SnFree(model);
    Sn_AigCostFree(cost);
    return !ok;
usage:
    Abc_Print(-2,"usage: @partition [-M module | -a] [-A area] [-B percent] [-P passes] [-S seed] [-J splits] [-C levels] [-D flop_area] [-R sram_area] [-pvh]\n");
    Abc_Print(-2,"\t         split local workloads into acyclic blocks and verify the measured area cap\n");
    Abc_Print(-2,"\t-M str : module name or mID [default = current top and its reachable masters]\n");
    Abc_Print(-2,"\t-a     : examine all definitions\n");
    Abc_Print(-2,"\t-A num : positive local area cap [default = 100000]\n");
    Abc_Print(-2,"\t-D num : positive area per flop bit [default = 8]\n");
    Abc_Print(-2,"\t-R num : positive area per SRAM bit [default = 0.5]\n");
    Abc_Print(-2,"\t-B num : relative balance tolerance in percent [default = 10]\n");
    Abc_Print(-2,"\t-P num : FM passes per bisection, 0..1000 [default = 4]\n");
    Abc_Print(-2,"\t-S num : deterministic seed; zero uses fixed ready order [default = 1]\n");
    Abc_Print(-2,"\t-C num : optional coarsening levels, 0..16 [default = 0]\n");
    Abc_Print(-2,"\t-J num : maximum accepted bisections, 0..1000000 [default = 1024]\n");
    Abc_Print(-2,"\t-p     : preview costs and indivisible groups; leave design unchanged\n");
    Abc_Print(-2,"\t-v     : print split details, or every master in preview\n");
    Abc_Print(-2,"\t         unknown and indivisible over-cap masters are retained and reported\n");
    Abc_Print(-2,"\t         port-limit failures and exhausted work budgets leave the design unchanged\n");
    Abc_Print(-2,"\t-h     : print the command usage\n");
    return 1;
}

Sn_Man_t * Sn_ManReadBinary( const char * pFileName, const char * pTopName, FILE * pError )
{
    sn_design_t * pDesign;
    sn_module_id_t Top;
    FILE * pFile = fopen( pFileName, "rb" );
    int c, Status;
    if ( pFile == NULL )
    {
        Abc_Print( -1, "Cannot open input file \"%s\".\n", pFileName );
        return NULL;
    }
    pDesign = sn_design_read_binary_checked( pFile, pError );
    if ( pDesign == NULL )
    {
        fclose( pFile );
        Abc_Print( -1, "Cannot read SN design from \"%s\".\n", pFileName );
        return NULL;
    }
    c = fgetc( pFile );
    Status = ferror( pFile );
    Status |= fclose( pFile ) != 0;
    if ( c != EOF || Status )
    {
        Abc_Print( -1, "Cannot finish reading input file \"%s\".\n", pFileName );
        sn_design_destroy( pDesign );
        return NULL;
    }
    if ( pDesign->modules.size == 0 )
    {
        Abc_Print( -1, "SN design \"%s\" contains no modules.\n", pFileName );
        sn_design_destroy( pDesign );
        return NULL;
    }
    Top = pTopName ? sn_design_find_module( pDesign, pTopName ) : (sn_module_id_t)(pDesign->modules.size - 1);
    if ( Top == SN_INVALID_ID )
    {
        Abc_Print( -1, "Cannot find top module \"%s\" in SN design \"%s\".\n", pTopName, pFileName );
        sn_design_destroy( pDesign );
        return NULL;
    }
    if ( !sn_design_is_topo(pDesign) )
    {
        Abc_Print( -1, "SN design \"%s\" is not topologically ordered.\n", pFileName );
        sn_design_destroy( pDesign );
        return NULL;
    }
    return Sn_ManAlloc( pDesign, Top );
}

/**Function*************************************************************

  Synopsis    [Duplicates an owned design and its command configuration.]

***********************************************************************/
static Sn_Man_t * Sn_ManDup( const Sn_Man_t * p )
{
    sn_design_t * pDesign;
    Sn_Man_t * pNew;
    if ( p == NULL )
        return NULL;
    pDesign = sn_design_dup( p->pDesign );
    if ( pDesign == NULL )
        return NULL;
    assert( p->Top < pDesign->modules.size );
    pNew = Sn_ManAlloc( pDesign, p->Top );
    pNew->Name = p->Name;
    pNew->Revision = p->Revision;
    pNew->Technology = p->Technology;
    pNew->pExtraHooks = p->pExtraHooks;
    if ( p->pExtra )
    {
        pNew->pExtra = p->pExtraHooks->duplicate(p->pExtra);
        if ( !pNew->pExtra ) { Sn_ManFree(pNew); return NULL; }
    }
    pNew->fLastBlast = p->fLastBlast;
    pNew->pLastAnalysis = p->pLastAnalysis;
    pNew->LastBlastModule = p->LastBlastModule;
    pNew->LastBlastName = p->LastBlastName;
    pNew->LastBlastRevision = p->LastBlastRevision;
    pNew->BlastMode = p->BlastMode;
    pNew->BlastBoundarySignature = p->BlastBoundarySignature;
    pNew->BlastInterfaceSignature = p->BlastInterfaceSignature;
    pNew->BlastToken = p->BlastToken;
    pNew->BlastGenlibSignature = p->BlastGenlibSignature;
    pNew->TargetGenlibSignature = p->TargetGenlibSignature;
    sn_vec_dup(Sn_TargetIdentity_t, &pNew->TargetModels, &p->TargetModels);
    return pNew;
}

// Installs a freshly reconstructed module at the stable ID selected by @blast -M. Parent insts therefore continue to
// reference the same module, and modules outside the selected hierarchy remain untouched. The temporary append-only
// module is removed from the design vector after its storage is moved into the selected slot.
static void Sn_ManReplaceModule( Sn_Man_t * p, sn_module_id_t Module, sn_name_id_t Name,
                                 sn_module_id_t Temporary )
{
    assert( p );
    sn_design_replace_appended_module( p->pDesign, Module, Name, Temporary );
}

static void Sn_ManReplaceBlastedModule( Sn_Man_t * p, sn_module_id_t Temporary )
{
    Sn_ManReplaceModule( p, p->BlastModule, p->BlastName, Temporary );
}


static int Sn_DesignHasType( const sn_design_t * pDesign, sn_obj_type_t Type )
{
    size_t i;
    for ( i = 0; i < pDesign->modules.size; i++ )
        if ( sn_design_get_module_const(pDesign, (sn_module_id_t)i)->type_objects[Type].size )
            return 1;
    return 0;
}

static int Sn_CommandRejectLatches( const sn_design_t * pDesign, sn_module_id_t Root, const char * pCommand )
{
    sn_module_id_t LatchModule = sn_design_find_reachable_latch( pDesign, Root, NULL );
    const sn_module_t * pModule;
    if ( LatchModule == SN_INVALID_ID )
        return 0;
    pModule = sn_design_get_module_const( pDesign, LatchModule );
    Abc_Print( -1, "Cannot %s: reachable module \"%s\" contains a level-sensitive latch; "
                   "latch blasting is not supported.\n",
               pCommand, sn_name_get(&pDesign->names, pModule->name) );
    return 1;
}

static void Sn_FormatMemory( size_t Bytes, char * pBuffer, size_t BufferSize )
{
    static const char * pUnits[] = { "", "K", "M", "G" };
    double Value = (double)Bytes;
    int Unit = 0;
    while ( Value >= 1000.0 && Unit < 3 )
    {
        Value /= 1000.0;
        Unit++;
    }
    if ( Unit == 0 )
        snprintf( pBuffer, BufferSize, "%zu", Bytes );
    else
        snprintf( pBuffer, BufferSize, "%.1f%s", Value, pUnits[Unit] );
}

static void Sn_ModulePrintStats( FILE * pOut, const sn_module_t * pModule, int fMem, int fLut, int fGate )
{
    uint64_t nRegBits = 0;
    uint64_t nMemBits = 0;
    size_t i;
    for ( i = 0; i < pModule->type_objects[SN_REG_OUT].size; i++ )
    {
        sn_obj_id_t Obj = sn_vec_at( sn_obj_id_t, &pModule->type_objects[SN_REG_OUT], i );
        nRegBits += sn_obj_width( pModule, Obj );
    }
    for ( i = 0; i < pModule->type_objects[SN_MEM_OUT].size; i++ )
    {
        sn_obj_id_t Obj = sn_vec_at( sn_obj_id_t, &pModule->type_objects[SN_MEM_OUT], i );
        nMemBits += (uint64_t)sn_obj_width( pModule, Obj ) * sn_obj_mem_depth( pModule, Obj );
    }
    fprintf( pOut, "%-24s : obj = %8zu  pi = %6zu  po = %6zu  reg = %6zu/%llu  inst = %6zu",
             sn_name_get( &pModule->design->names, pModule->name ), pModule->obj_types.size,
             pModule->type_objects[SN_PI].size, pModule->type_objects[SN_PO].size,
             pModule->type_objects[SN_REG_OUT].size, (unsigned long long)nRegBits,
             pModule->type_objects[SN_INST].size );
    if ( fMem )
        fprintf( pOut, "  mem = %5zu/%llu", pModule->type_objects[SN_MEM_OUT].size,
                 (unsigned long long)nMemBits );
    if ( fLut )
        fprintf( pOut, "  lut = %6zu", pModule->type_objects[SN_LUT].size );
    if ( fGate )
        fprintf( pOut, "  gate = %6zu", pModule->type_objects[SN_GATE].size );
    if ( pModule->type_objects[SN_LOOP_OUT].size )
        fprintf( pOut, "  loop = %6zu", pModule->type_objects[SN_LOOP_OUT].size );
    fprintf( pOut, "\n" );
}

typedef struct Sn_DistribEntry_t_ Sn_DistribEntry_t;
struct Sn_DistribEntry_t_
{
    uint32_t OutWidth;
    uint32_t In0Width;
    uint32_t In1Width;
    uint32_t FaninNum;
    uint64_t Occur;
    unsigned char Signs;
};

static const char * Sn_ObjTypeNames[SN_OBJ_TYPE_COUNT] = {
    "none", "pi", "po", "const0", "const1", "const", "buf", "fan", "inst",
    "reg_out", "reg_in", "mem_out", "mem_in", "mem_read", "mem_write", "loop_out", "loop_in",
    "+u", "-u", "~", "!", "&r", "~&r", "|r", "~|r", "^r", "~^r",
    "+", "-", "*", "/", "%", "**", "&", "|", "^", "~^", "&&", "||",
    "==", "!=", "===", "!==", "==?", "!=?", "<", "<=", ">", ">=", "<<", ">>", "<<<", ">>>",
    "mux", "bmux", "pmux", "{,}", "repeat", "slice", "cast", "lut", "gate", "fa"
};

// Print the biggest contributors first. Preserve type order on ties.
static void Sn_ProfileOrder( const uint64_t * pCounts, int * pOrder )
{
    int i, k;
    for ( i = 0; i < SN_OBJ_TYPE_COUNT; ++i )
    {
        for ( k = i; k && pCounts[pOrder[k-1]] < pCounts[i]; --k )
            pOrder[k] = pOrder[k-1];
        pOrder[k] = i;
    }
}

/**Function*************************************************************

  Synopsis    [Breaks down cleaned local ANDs without re-blasting any module.]

***********************************************************************/
static void Sn_AigCostPrintProfile( const sn_design_t * d, const Sn_AigCost_t * p, FILE * out, const char * prefix )
{
    uint64_t Unique[SN_OBJ_TYPE_COUNT] = {0}, Expanded[SN_OBJ_TYPE_COUNT] = {0};
    uint64_t Max[SN_OBJ_TYPE_COUNT] = {0}, Total = 0;
    unsigned Id[SN_OBJ_TYPE_COUNT] = {0}, i, k;
    int Order[SN_OBJ_TYPE_COUNT], t;
    for ( i = 0; i < p->nModules; ++i )
    {
        const Sn_AigCostModule_t * m = p->pModules + i;
        const sn_module_t * pMod;
        uint64_t Local[SN_OBJ_TYPE_COUNT] = {0};
        if ( !m->Known || !m->Ands ) continue;
        pMod = sn_design_get_module_const(d, i);
        // Storage is the only non-AND charge in pObjectAreas. Its outputs
        // are cuts, including Liberty flops and latches after @map_ff.
        for ( k = 0; k < m->nObjects; ++k )
        {
            t = sn_obj_type(pMod, k);
            if ( t == SN_REG_OUT || t == SN_MEM_OUT || !m->pObjectAreas[k] ) continue;
            if ( t == SN_GATE && (sn_library_ff_boundary(d->library, sn_obj_gate_id(pMod,k)) ||
                                  sn_library_latch_boundary(d->library, sn_obj_gate_id(pMod,k))) ) continue;
            Local[t] += (uint64_t)m->pObjectAreas[k];
        }
        for ( t = 0; t < SN_OBJ_TYPE_COUNT; ++t )
        {
            uint64_t Count = Local[t] * m->Occurrences;
            Unique[t] += Local[t];
            Expanded[t] += Count;
            Total += Local[t];
            if ( Count > Max[t] )
                Max[t] = Count, Id[t] = i;
        }
    }
    if ( Total != p->Ands )
    {
        fprintf( out, "%s@aig_cost profile unavailable (inconsistent ownership totals).\n", prefix );
        return;
    }
    Sn_ProfileOrder( Expanded, Order );
    fprintf( out, "%s@aig_cost profile   op          unique_ANDs  expanded_ANDs    share  largest_contributor\n", prefix );
    for ( k = 0; k < SN_OBJ_TYPE_COUNT; ++k )
    {
        t = Order[k];
        if ( !Unique[t] ) continue;
        fprintf( out, "%s@aig_cost profile   %-10s %12llu %14llu %7.2f%%", prefix, Sn_ObjTypeNames[t],
            (unsigned long long)Unique[t], (unsigned long long)Expanded[t],
            p->ExpandedAnds ? 100.0*Expanded[t]/p->ExpandedAnds : 0.0 );
        if ( Max[t] ) fprintf( out, "  m%u (%llu)", Id[t], (unsigned long long)Max[t] );
        fprintf( out, "\n" );
    }
    fprintf( out, "%s@aig_cost profile   total      %12llu %14llu\n", prefix,
        (unsigned long long)Total, (unsigned long long)p->ExpandedAnds );
}

/**Function*************************************************************

  Synopsis    [Shows the first creator and exclusive evaluation time by type.]

***********************************************************************/
static void Sn_BlastPrintProfile( FILE * out, const char * name, const Sn_GiaProfile_t * p )
{
    int Order[SN_OBJ_TYPE_COUNT], i, t;
    uint64_t Calls = 0, Built = 0, Live = 0;
    abctime Time = 0;
    if ( p->Capacity < 0 )
    {
        fprintf( out, "%s profile unavailable (allocation failed).\n", name );
        return;
    }
    Sn_ProfileOrder( p->Live, Order );
    for ( t = 0; t < SN_OBJ_TYPE_COUNT; ++t )
    {
        Calls += p->Calls[t];
        Built += p->Built[t];
        Live += p->Live[t];
        Time += p->TimeNs[t];
    }
    fprintf( out, "%s profile   op                calls   built_ANDs    live_ANDs    share       self_s\n", name );
    for ( i = 0; i < SN_OBJ_TYPE_COUNT; ++i )
    {
        t = Order[i];
        if ( !p->Calls[t] && !p->Built[t] ) continue;
        fprintf( out, "%s profile   %-10s %12llu %12llu %12llu %7.2f%% %12.6f\n",
            name, t ? Sn_ObjTypeNames[t] : "boundary", (unsigned long long)p->Calls[t],
            (unsigned long long)p->Built[t], (unsigned long long)p->Live[t],
            Live ? 100.0*p->Live[t]/Live : 0.0, p->TimeNs[t] * 1e-9 );
    }
    fprintf( out, "%s profile   total      %12llu %12llu %12llu          %12.6f\n", name,
        (unsigned long long)Calls, (unsigned long long)Built, (unsigned long long)Live, Time * 1e-9 );
}

static int Sn_DistribEntryCompare( const void * pLeft, const void * pRight )
{
    const Sn_DistribEntry_t * pL = (const Sn_DistribEntry_t *)pLeft;
    const Sn_DistribEntry_t * pR = (const Sn_DistribEntry_t *)pRight;
    if ( pL->Occur != pR->Occur )
        return pL->Occur < pR->Occur ? 1 : -1;
    if ( pL->OutWidth != pR->OutWidth )
        return pL->OutWidth < pR->OutWidth ? 1 : -1;
    if ( pL->In0Width != pR->In0Width )
        return pL->In0Width < pR->In0Width ? 1 : -1;
    if ( pL->In1Width != pR->In1Width )
        return pL->In1Width < pR->In1Width ? 1 : -1;
    if ( pL->FaninNum != pR->FaninNum )
        return pL->FaninNum < pR->FaninNum ? 1 : -1;
    return (int)pL->Signs - (int)pR->Signs;
}

static int Sn_DistribAdd( Sn_DistribEntry_t ** ppEntries, size_t * pnEntries, size_t * pnCap,
                          const sn_module_t * pModule, sn_obj_id_t Obj, uint64_t Mult )
{
    Sn_DistribEntry_t Entry;
    uint32_t nFanins = sn_obj_fanin_count( pModule, Obj );
    uint32_t i;
    memset( &Entry, 0, sizeof(Entry) );
    Entry.OutWidth = sn_obj_width( pModule, Obj );
    Entry.FaninNum = nFanins;
    Entry.Signs = (unsigned char)sn_obj_is_signed( pModule, Obj );
    for ( i = 0; i < nFanins && i < 2; i++ )
    {
        sn_obj_id_t Fanin = sn_obj_fanin( pModule, Obj, i );
        if ( Fanin == SN_INVALID_ID )
            continue;
        if ( i == 0 )
            Entry.In0Width = sn_obj_width( pModule, Fanin );
        else
            Entry.In1Width = sn_obj_width( pModule, Fanin );
        Entry.Signs |= (unsigned char)(sn_obj_is_signed( pModule, Fanin ) << (i + 1));
    }
    for ( i = 0; i < *pnEntries; i++ )
    {
        Sn_DistribEntry_t * pOld = *ppEntries + i;
        if ( pOld->OutWidth == Entry.OutWidth && pOld->In0Width == Entry.In0Width &&
             pOld->In1Width == Entry.In1Width && pOld->FaninNum == Entry.FaninNum && pOld->Signs == Entry.Signs )
        {
            if ( UINT64_MAX - pOld->Occur < Mult )
                return 0;
            pOld->Occur += Mult;
            return 1;
        }
    }
    if ( *pnEntries == *pnCap )
    {
        Sn_DistribEntry_t * pNew;
        if ( *pnCap > SIZE_MAX / 2 / sizeof(Sn_DistribEntry_t) )
            return 0;
        *pnCap = *pnCap ? 2 * *pnCap : 8;
        pNew = ABC_REALLOC( Sn_DistribEntry_t, *ppEntries, *pnCap );
        if ( pNew == NULL )
            return 0;
        *ppEntries = pNew;
    }
    Entry.Occur = Mult;
    (*ppEntries)[(*pnEntries)++] = Entry;
    return 1;
}

static int Sn_ModuleCollectDistrib( const sn_design_t * pDesign, sn_module_id_t ModuleId, uint64_t Mult,
                                    Sn_DistribEntry_t ** ppEntries, size_t * pnEntries, size_t * pnCaps,
                                    uint64_t * pTypeCounts )
{
    const sn_module_t * pModule = sn_design_get_module_const( pDesign, ModuleId );
    sn_obj_id_t Obj;
    for ( Obj = 0; Obj < pModule->obj_types.size; Obj++ )
    {
        sn_obj_type_t Type = sn_obj_type( pModule, Obj );
        if ( UINT64_MAX - pTypeCounts[Type] < Mult )
            return 0;
        pTypeCounts[Type] += Mult;
        if ( !Sn_DistribAdd(ppEntries + Type, pnEntries + Type, pnCaps + Type, pModule, Obj, Mult) )
            return 0;
    }
    return 1;
}

typedef struct Sn_DistribFrame_t_
{
    sn_module_id_t Module;
    size_t          NextInst;
} Sn_DistribFrame_t;

/**Function*************************************************************

  Synopsis    [Counts occurrences of each module reachable from the selected top.]

  Description [Propagates multiplicities in reverse postorder on the
  definition DAG without expanding repeated instances. The caller owns
  the resulting array. A cycle or count overflow returns NULL.]

***********************************************************************/
uint64_t * Sn_DesignCountModuleOccurrences( const sn_design_t * pDesign, sn_module_id_t Top )
{
    unsigned char * pStates;
    uint64_t * pMults;
    sn_vec_t Stack, Postorder;
    Sn_DistribFrame_t * pFrame;
    size_t i;
    if ( pDesign == NULL || Top >= pDesign->modules.size )
        return NULL;
    pStates = ABC_CALLOC( unsigned char, pDesign->modules.size );
    pMults = ABC_CALLOC( uint64_t, pDesign->modules.size );
    if ( pStates == NULL || pMults == NULL )
    {
        ABC_FREE( pStates );
        ABC_FREE( pMults );
        return NULL;
    }
    sn_vec_init( &Stack );
    sn_vec_init( &Postorder );
    pStates[Top] = 1;
    pFrame = sn_vec_push( Sn_DistribFrame_t, &Stack );
    pFrame->Module = Top;
    pFrame->NextInst = 0;
    while ( Stack.size )
    {
        const sn_module_t * pModule;
        pFrame = &sn_vec_at( Sn_DistribFrame_t, &Stack, Stack.size - 1 );
        pModule = sn_design_get_module_const( pDesign, pFrame->Module );
        if ( pFrame->NextInst < pModule->type_objects[SN_INST].size )
        {
            sn_module_id_t Child = sn_inst_module_id(pModule, sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_INST], pFrame->NextInst++));
            if ( Child >= pDesign->modules.size || pStates[Child] == 1 )
                goto fail;
            if ( pStates[Child] == 0 )
            {
                pStates[Child] = 1;
                pFrame = sn_vec_push( Sn_DistribFrame_t, &Stack );
                pFrame->Module = Child;
                pFrame->NextInst = 0;
            }
            continue;
        }
        pStates[pFrame->Module] = 2;
        *sn_vec_push( sn_module_id_t, &Postorder ) = pFrame->Module;
        Stack.size--;
    }
    pMults[Top] = 1;
    for ( i = Postorder.size; i-- > 0; )
    {
        sn_module_id_t Module = sn_vec_at( sn_module_id_t, &Postorder, i );
        const sn_module_t * pModule = sn_design_get_module_const( pDesign, Module );
        uint64_t Mult = pMults[Module];
        if ( Mult == 0 )
            continue;
        for ( size_t k = 0; k < pModule->type_objects[SN_INST].size; k++ )
        {
            sn_module_id_t Child = sn_inst_module_id(pModule, sn_vec_at(sn_obj_id_t, &pModule->type_objects[SN_INST], k));
            if ( Child >= pDesign->modules.size || UINT64_MAX - pMults[Child] < Mult )
                goto fail;
            pMults[Child] += Mult;
        }
    }
    sn_vec_destroy( &Postorder );
    sn_vec_destroy( &Stack );
    ABC_FREE( pStates );
    return pMults;

fail:
    sn_vec_destroy( &Postorder );
    sn_vec_destroy( &Stack );
    ABC_FREE( pStates );
    ABC_FREE( pMults );
    return NULL;
}

static int Sn_ModulePortBits( const sn_module_t * pModule, sn_obj_type_t Type, uint64_t * pBits )
{
    uint64_t Bits = 0;
    size_t i;
    assert( Type == SN_PI || Type == SN_PO );
    for ( i = 0; i < pModule->type_objects[Type].size; i++ )
    {
        uint32_t Width = sn_obj_width( pModule, sn_vec_at(sn_obj_id_t, &pModule->type_objects[Type], i) );
        if ( UINT64_MAX - Bits < Width )
            return 0;
        Bits += Width;
    }
    *pBits = Bits;
    return 1;
}

static int Sn_DesignPrintCellArea( FILE * pOut, const sn_design_t * pDesign, sn_module_id_t Top, int compact )
{
    sn_library_t * pLibrary = pDesign->library;
    uint64_t * pMults = Sn_DesignCountModuleOccurrences(pDesign, Top);
    uint64_t * pCounts = pLibrary ? ABC_CALLOC(uint64_t, pLibrary->cell_count) : NULL;
    uint64_t Counts[4] = {0}, Missing = 0, External = 0, Legacy = 0, Operators = 0, RegBits = 0;
    uint64_t Constants = 0, Ties = 0, ClockGates = 0, ClockPins = 0, PowerPins = 0;
    double Areas[4] = {0}; // combinational, sequential, opaque scalar, macro
    const char * prefix = compact ? "[snprofile] @ps " : "";
    const char * Kinds[4] = {"comb", "seq", "opaque", "macro"};
    if ( !pMults || (pLibrary && (!pCounts || !sn_library_compile(pLibrary))) )
        goto failed;
    for ( size_t i = 0; i < pDesign->modules.size; ++i )
    {
        const sn_module_t * pModule = sn_design_get_module_const(pDesign, (sn_module_id_t)i);
        uint64_t Mult = pMults[i];
        if ( !Mult ) continue;
        if ( sn_module_is_blackbox(pModule) )
        {
            uint32_t Cell = sn_module_is_library_interface(pModule) ?
                sn_library_find_cell(pLibrary, sn_name_get(&pDesign->names, pModule->name)) : SN_LIB_NONE;
            uint64_t * pCount = Cell == SN_LIB_NONE ? &External : &pCounts[Cell];
            if ( !compact && Cell == SN_LIB_NONE )
                fprintf(pOut, "external %s count=%llu area=unavailable\n",
                    sn_name_get(&pDesign->names, pModule->name), (unsigned long long)Mult);
            if ( UINT64_MAX - *pCount < Mult ) goto failed;
            *pCount += Mult;
            continue;
        }
        for ( sn_obj_id_t Obj = 0; Obj < pModule->obj_types.size; ++Obj )
        {
            sn_obj_type_t Type = sn_obj_type(pModule, Obj);
            uint64_t * pCount = NULL, Weight = Mult;
            if ( Type == SN_GATE )
                pCount = pLibrary ? &pCounts[sn_obj_gate_id(pModule, Obj)] : &Legacy;
            else if ( Type == SN_REG_OUT )
            {
                if ( Mult > UINT64_MAX / sn_obj_width(pModule, Obj) ) goto failed;
                Weight *= sn_obj_width(pModule, Obj);
                pCount = &RegBits;
            }
            else if ( Type >= SN_POS && Type <= SN_PMUX )
                pCount = &Operators;
            else if ( Type == SN_LUT || Type == SN_FA )
                pCount = &Operators;
            else if ( Type == SN_CONST0 || Type == SN_CONST1 || Type == SN_CONST )
                pCount = &Constants;
            if ( pCount )
            {
                if ( UINT64_MAX - *pCount < Weight ) goto failed;
                *pCount += Weight;
            }
        }
    }
    if ( !compact ) fprintf(pOut, "Cell histogram (physical owners, hierarchy occurrences; native Liberty area units):\n");
    for ( uint32_t i = 0; pLibrary && i < pLibrary->cell_count; ++i )
    {
        const sn_library_cell_t * pEntry = &pLibrary->cells[i];
        const sn_lib_cell_t * pCell = &pEntry->model->cells[pEntry->local_id];
        int Kind = !pEntry->scalar || pCell->is_macro ? 3 :
            sn_lib_cell_is_sequential(pEntry->model, pEntry->local_id) ? 1 :
            sn_expr_check(&pLibrary->functions[i]) ? 0 : 2;
        double Area = pCell->area * (double)pCounts[i];
        if ( !pCounts[i] ) continue;
        // Annotation inventory, not clock-tree recognition or power analysis.
        const sn_expr_t * pFunction = &pLibrary->functions[i];
        if ( !pEntry->input_count && pEntry->output_count == 1 &&
             sn_expr_check(pFunction) && pFunction->roots[0] <= 1 )
        {
            if ( UINT64_MAX - Ties < pCounts[i] ) goto failed;
            Ties += pCounts[i];
        }
        if ( pCell->clock_gating_integrated )
        {
            if ( UINT64_MAX - ClockGates < pCounts[i] ) goto failed;
            ClockGates += pCounts[i];
        }
        for ( uint32_t k = 0; k < pCell->pin_count; ++k )
        {
            const sn_lib_pin_t * pPin = &pEntry->model->pins[pCell->pin_first + k];
            if ( pPin->clock )
            {
                if ( UINT64_MAX - ClockPins < pCounts[i] ) goto failed;
                ClockPins += pCounts[i];
            }
            if ( pPin->kind == SN_LIB_PIN_PG )
            {
                if ( UINT64_MAX - PowerPins < pCounts[i] ) goto failed;
                PowerPins += pCounts[i];
            }
        }
        if ( UINT64_MAX - Counts[Kind] < pCounts[i] ) goto failed;
        Counts[Kind] += pCounts[i];
        if ( !compact ) fprintf(pOut, "cell %u %s %s count=%llu area=", i, sn_library_cell_name(pLibrary, i), Kinds[Kind],
            (unsigned long long)pCounts[i]);
        if ( !isfinite(pCell->area) || pCell->area < 0 )
        {
            if ( UINT64_MAX - Missing < pCounts[i] ) goto failed;
            Missing += pCounts[i];
            if ( !compact ) fprintf(pOut, "unavailable\n");
        }
        else
        {
            if ( !isfinite(Area) || !isfinite(Areas[Kind] + Area) ) goto failed;
            Areas[Kind] += Area;
            if ( !compact ) fprintf(pOut, "%.12g\n", Area);
        }
    }
    {
        uint64_t Total = 0;
        double Area = 0;
        for ( int i = 0; i < 4; ++i )
        {
            if ( UINT64_MAX - Total < Counts[i] || !isfinite(Area + Areas[i]) ) goto failed;
            Total += Counts[i];
            Area += Areas[i];
        }
        fprintf(pOut, "%sSN cell count: total=%llu comb=%llu seq=%llu opaque=%llu macro=%llu\n", prefix,
            (unsigned long long)Total, (unsigned long long)Counts[0], (unsigned long long)Counts[1],
            (unsigned long long)Counts[2], (unsigned long long)Counts[3]);
        fprintf(pOut, "%sSN cell area: total=%.12g comb=%.12g seq=%.12g opaque=%.12g macro=%.12g missing=%llu\n", prefix,
            Area, Areas[0], Areas[1], Areas[2], Areas[3], (unsigned long long)Missing);
        fprintf(pOut, "%sSN unmapped: operators=%llu register_bits=%llu legacy_gates=%llu external_boxes=%llu\n", prefix,
            (unsigned long long)Operators, (unsigned long long)RegBits, (unsigned long long)Legacy,
            (unsigned long long)External);
        fprintf(pOut, "%sSN inventory: constant_objects=%llu physical_ties=%llu clock_gating_cells=%llu clock_pin_annotations=%llu pg_pins=%llu\n", prefix,
            (unsigned long long)Constants, (unsigned long long)Ties, (unsigned long long)ClockGates,
            (unsigned long long)ClockPins, (unsigned long long)PowerPins);
        fprintf(pOut, "Power is nominal/on; PG connectivity, clock-tree classification and dynamic/leakage power are not analyzed.\n");
        if ( Missing || External )
            fprintf(pOut, "Area totals exclude unavailable areas and external boxes; not a complete design area.\n");
    }
    ABC_FREE(pCounts);
    ABC_FREE(pMults);
    return 1;
failed:
    ABC_FREE(pCounts);
    ABC_FREE(pMults);
    fprintf(pOut, "Cannot report cell area: invalid hierarchy, allocation failure or overflow.\n");
    return 0;
}

static void Sn_DesignPrintBlackboxes( FILE * pOut, const sn_design_t * pDesign, sn_module_id_t Top )
{
    const sn_module_t * pTop = sn_design_get_module_const( pDesign, Top );
    uint64_t * pMults = Sn_DesignCountModuleOccurrences( pDesign, Top );
    uint64_t nOccurrences = 0, nAigInputs = 0, nAigOutputs = 0;
    size_t nTypes = 0, i;
    if ( pMults == NULL )
    {
        fprintf( pOut, "Cannot count black-box occurrences: hierarchy is invalid or the count overflows.\n" );
        return;
    }
    fprintf( pOut, "Black boxes reachable from \"%s\":\n", sn_name_get(&pDesign->names, pTop->name) );
    fprintf( pOut, "Module                          occurrences   PI ports/bits   PO ports/bits   "
                   "AIG inputs   AIG outputs\n" );
    for ( i = 0; i < pDesign->modules.size; i++ )
    {
        const sn_module_t * pModule = sn_design_get_module_const( pDesign, (sn_module_id_t)i );
        uint64_t Mult = pMults[i], PiBits, PoBits, AigInputs, AigOutputs;
        if ( Mult == 0 || !sn_module_is_blackbox(pModule) )
            continue;
        if ( !Sn_ModulePortBits(pModule, SN_PI, &PiBits) || !Sn_ModulePortBits(pModule, SN_PO, &PoBits) ||
             (PoBits != 0 && Mult > UINT64_MAX / PoBits) ||
             (PiBits != 0 && Mult > UINT64_MAX / PiBits) )
            goto overflow;
        AigInputs = Mult * PoBits;
        AigOutputs = Mult * PiBits;
        if ( UINT64_MAX - nOccurrences < Mult || UINT64_MAX - nAigInputs < AigInputs ||
             UINT64_MAX - nAigOutputs < AigOutputs )
            goto overflow;
        nTypes++;
        nOccurrences += Mult;
        nAigInputs += AigInputs;
        nAigOutputs += AigOutputs;
        fprintf( pOut, "%-32s %10llu   %6zu/%-6llu   %6zu/%-6llu   %10llu   %11llu\n",
                 sn_name_get(&pDesign->names, pModule->name), (unsigned long long)Mult,
                 pModule->type_objects[SN_PI].size, (unsigned long long)PiBits,
                 pModule->type_objects[SN_PO].size, (unsigned long long)PoBits,
                 (unsigned long long)AigInputs, (unsigned long long)AigOutputs );
    }
    fprintf( pOut, "Black-box totals: types = %zu  occurrences = %llu  AIG inputs = %llu  AIG outputs = %llu\n",
             nTypes, (unsigned long long)nOccurrences, (unsigned long long)nAigInputs,
             (unsigned long long)nAigOutputs );
    ABC_FREE( pMults );
    return;

overflow:
    fprintf( pOut, "Cannot print black-box statistics: a bit or occurrence total overflows 64 bits.\n" );
    ABC_FREE( pMults );
}

static void Sn_DesignPrintDistrib( FILE * pOut, const sn_design_t * pDesign, sn_module_id_t Top )
{
    Sn_DistribEntry_t * pEntries[SN_OBJ_TYPE_COUNT] = { NULL };
    size_t nEntries[SN_OBJ_TYPE_COUNT] = { 0 };
    size_t nCaps[SN_OBJ_TYPE_COUNT] = { 0 };
    uint64_t TypeCounts[SN_OBJ_TYPE_COUNT] = { 0 };
    uint64_t * pMults = Sn_DesignCountModuleOccurrences( pDesign, Top );
    size_t i;
    int Type;
    if ( pMults == NULL )
    {
        fprintf( pOut, "Cannot print object distribution: hierarchy is invalid or the occurrence count overflows.\n" );
        return;
    }
    for ( i = 0; i < pDesign->modules.size; i++ )
        if ( pMults[i] && !Sn_ModuleCollectDistrib(pDesign, (sn_module_id_t)i, pMults[i], pEntries,
                                                   nEntries, nCaps, TypeCounts) )
        {
            fprintf( pOut, "Cannot print object distribution: a count overflows or allocation failed.\n" );
            for ( Type = 0; Type < SN_OBJ_TYPE_COUNT; Type++ )
                ABC_FREE( pEntries[Type] );
            ABC_FREE( pMults );
            return;
        }
    fprintf( pOut, "ID  :  name       occurrence  (occurrence)<output_width>=<input0_width>.<input1_width> ...\n" );
    for ( Type = 0; Type < SN_OBJ_TYPE_COUNT; Type++ )
    {
        size_t k;
        if ( TypeCounts[Type] == 0 )
            continue;
        qsort( pEntries[Type], nEntries[Type], sizeof(Sn_DistribEntry_t), Sn_DistribEntryCompare );
        fprintf( pOut, "%2d  :  %-10s %10llu  ", Type, Sn_ObjTypeNames[Type],
                 (unsigned long long)TypeCounts[Type] );
        for ( k = 0; k < nEntries[Type]; k++ )
        {
            const Sn_DistribEntry_t * pEntry = pEntries[Type] + k;
            if ( k && k % 6 == 0 )
                fprintf( pOut, "\n                              " );
            fprintf( pOut, "(%llu)%s%u", (unsigned long long)pEntry->Occur,
                     (pEntry->Signs & 1) ? "-" : "", pEntry->OutWidth );
            if ( pEntry->FaninNum )
                fprintf( pOut, "=%s%u", (pEntry->Signs & 2) ? "-" : "", pEntry->In0Width );
            if ( pEntry->FaninNum > 1 )
                fprintf( pOut, ".%s%u", (pEntry->Signs & 4) ? "-" : "", pEntry->In1Width );
            if ( pEntry->FaninNum > 2 )
                fprintf( pOut, "[%u]", pEntry->FaninNum );
            fprintf( pOut, " " );
        }
        fprintf( pOut, "\n" );
        ABC_FREE( pEntries[Type] );
    }
    ABC_FREE( pMults );
}

void Sn_Init( Abc_Frame_t * pAbc )
{
    extern int Sn_CommandSec( Abc_Frame_t *, int, char ** );
    Cmd_CommandAdd( pAbc, "ABC9", "&sec", Sn_CommandSec, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@slang", Sn_CommandSlang, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@gen", Sn_CommandGen, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@cec",   Sn_CommandCec,   0 );
    Cmd_CommandAdd( pAbc, "New word level", "@read",  Sn_CommandRead,  0 );
    Cmd_CommandAdd( pAbc, "New word level", "@check", Sn_CommandCheck, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@aig_cost", Sn_CommandAigCost, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@partition", Sn_CommandPartition, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@collapse", Sn_CommandCollapse, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@opt_arith", Sn_CommandOptArith, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@wrap_arith", Sn_CommandWrapArith, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@opt_mux4", Sn_CommandOptMux4, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@retime", Sn_CommandRetime, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_mem", Sn_CommandMapMem, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@lower_mem", Sn_CommandLowerMem, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_dsp", Sn_CommandMapDsp, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_add", Sn_CommandMapAdd, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_dff", Sn_CommandMapDff, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_ff", Sn_CommandMapFf, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_srl", Sn_CommandMapSrl, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@opt_mux", Sn_CommandOptMux, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@blast", Sn_CommandBlast, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@blast2", Sn_CommandBlast, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@stitch", Sn_CommandStitch, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@put", Sn_CommandPut, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@read_lib", Sn_CommandReadLib, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@write_lib", Sn_CommandWriteLib, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_cell", Sn_CommandMapCell, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@map_lut", Sn_CommandMapLut, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@write", Sn_CommandWrite, 0 );
    Cmd_CommandAdd( pAbc, "New word level", "@ps",    Sn_CommandPs,    0 );
    Cmd_CommandAdd( pAbc, "New word level", "@status", Sn_CommandStatus, 0 );
}

void Sn_End( Abc_Frame_t * pAbc )
{
    Sn_AbcUpdateMan( pAbc, NULL );
}

static int Sn_CommandRead( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    char * pTopName = NULL;
    char * pFileName;
    Sn_Man_t * p;
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "Mvh")) != EOF )
    {
        switch ( c )
        {
        case 'M':
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-M\" should be followed by a module name.\n" );
                goto usage;
            }
            pTopName = argv[globalUtilOptind++];
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc - globalUtilOptind != 1 )
        goto usage;
    pFileName = argv[globalUtilOptind];
    p = Sn_ManReadBinary( pFileName, pTopName, Abc_FrameReadErr(pAbc) );
    if ( p == NULL )
        return 1;
    Sn_AbcUpdateMan( pAbc, p );
    if ( Sn_CompactProfile(pAbc) )
        fprintf(pAbc->Out,"[snprofile] @read definitions=%zu\n",p->pDesign->modules.size);
    else if ( fVerbose )
        Abc_Print( 1, "Read SN design \"%s\" with %zu modules. Top module is \"%s\".\n", pFileName,
                   p->pDesign->modules.size,
                   sn_name_get(&p->pDesign->names, sn_design_get_module_const(p->pDesign, p->Top)->name) );
    return 0;

usage:
    Abc_Print( -2, "usage: @read [-Mvh] <file.sn>\n" );
    Abc_Print( -2, "\t         reads a binary SN design\n" );
    Abc_Print( -2, "\t-M name : select the top module [default = last module]\n" );
    Abc_Print( -2, "\t-v      : print verbose output\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Shows mini-Verilog expansions with the line numbers used in Slang diagnostics.]

***********************************************************************/
static void Sn_GenReport( FILE * pError, const char * pText )
{
    int i = 1;
    fprintf( pError, "@gen: generated SystemVerilog follows.\n" );
    while ( *pText )
    {
        const char * pNext = strchr( pText, '\n' );
        if ( !pNext )
            pNext = pText + strlen(pText);
        fprintf( pError, "%4d | %.*s\n", i++, (int)(pNext - pText), pText );
        pText = pNext + (*pNext != 0);
    }
}

/**Function*************************************************************

  Synopsis    [Writes mini-Verilog output or imports it through the SN reader.]

  Description [The temporary source belongs to this invocation. Replace the
               current SN design only after successful elaboration.]

***********************************************************************/
static int Sn_GenLoad( Abc_Frame_t * pAbc, const char * pFileName, const char * pText, int fShowSource )
{
    char Prefix[512], * pTemp = NULL;
    FILE * pFile = NULL, * pError = Abc_FrameReadErr( pAbc );
    int Fd, fFailed = 1;
    if ( pFileName )
        pFile = fopen( pFileName, "wb" );
    else if ( Sn_TempPrefix(Prefix, sizeof(Prefix), "sn_gen_") && (Fd = tmpFile(Prefix, ".sv", &pTemp)) >= 0 )
    {
#if defined(_MSC_VER) || defined(__MINGW32__)
        pFile = _fdopen( Fd, "wb" );
        if ( !pFile )
            _close( Fd );
#else
        pFile = fdopen( Fd, "wb" );
        if ( !pFile )
            close( Fd );
#endif
    }
    if ( pFile )
    {
        fFailed = fputs( pText, pFile ) == EOF;
        fFailed |= fclose( pFile ) != 0;
    }
    if ( fFailed )
        fprintf( pError, "@gen: cannot write %s.\n", pFileName ? pFileName : "temporary SystemVerilog source" );
    else if ( pTemp )
    {
        Sn_ReadOptions_t Options = {0};
        sn_module_id_t Top;
        sn_design_t * pDesign;
        Options.fStrictModules = 1;
        pDesign = Sn_ReadHdl( 1, &pTemp, &Options, &Top, pError );
        if ( pDesign && sn_design_get_module_const(pDesign, Top)->type_objects[SN_LOOP_OUT].size )
        {
            fprintf( pError, "@gen: combinational feedback in the generated module.\n" );
            sn_design_destroy( pDesign );
            pDesign = NULL;
        }
        if ( pDesign )
        {
            Sn_AbcUpdateMan( pAbc, Sn_ManAlloc(pDesign, Top) );
            Sn_GenInterface( Abc_FrameReadOut(pAbc), pDesign, Top );
        }
        else
        {
            if ( fShowSource )
                Sn_GenReport( pError, pText );
            else
                fprintf( pError, "@gen: use -F file.sv to inspect the generated block.\n" );
            fFailed = 1;
        }
    }
    if ( pTemp )
    {
        remove( pTemp );
        ABC_FREE( pTemp );
    }
    return fFailed;
}

/**Function*************************************************************

  Synopsis    [Creates a combinational or single-clock SN design from one argument.]

***********************************************************************/
static int Sn_CommandGen( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    const char * pArch = NULL, * pFileName = NULL;
    char * pText, * pSketch = NULL;
    int c, fVerbose = 0, fDraw = 0, Status;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "A:F:dvh")) != EOF )
    {
        switch ( c )
        {
        case 'A': pArch = globalUtilOptarg; break;
        case 'F': pFileName = globalUtilOptarg; break;
        case 'd': fDraw ^= 1; break;
        case 'v': fVerbose ^= 1; break;
        default: goto usage;
        }
    }
    if ( globalUtilOptind + 1 != argc )
        goto usage;
    pText = Sn_GenVerilog( argv[globalUtilOptind], pArch, Abc_FrameReadErr(pAbc), fDraw || fVerbose ? &pSketch : NULL );
    if ( !pText )
        return 1;
    // Every valid mini-Verilog spec assigns an output. Built-in calls contain no '='.
    Status = Sn_GenLoad( pAbc, pFileName, pText, strchr(argv[globalUtilOptind], '=') != NULL );
    if ( fVerbose && !Status )
        fputs( pText, Abc_FrameReadOut(pAbc) );
    if ( pSketch && !Status )
        fputs( pSketch, Abc_FrameReadOut(pAbc) );
    ABC_FREE( pSketch );
    ABC_FREE( pText );
    return Status;

usage:
    Abc_Print( -2, "usage: @gen [-A arch] [-F file.sv] [-dvh] \"spec\"\n" );
    Abc_Print( -2, "\t          creates a combinational or clocked SN module via @slang\n" );
    Abc_Print( -2, "\t-A arch : select mul/smul/mac/smac architecture [default = auto]\n" );
    Abc_Print( -2, "\t-F file : write SystemVerilog only, keep current SN [default = load]\n" );
    Abc_Print( -2, "\t-d      : toggle drawing (120 columns x 100 lines) [default = no]\n" );
    Abc_Print( -2, "\t-v      : toggle printing RTL and schematic [default = no]\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    Abc_Print( -2, "\tspec    : mini-Verilog clauses or one built-in block\n" );
    Abc_Print( -2, "\n" );
    Abc_Print( -2, "Mini-Verilog: separate clauses with ';'. Quote specs with ';' or spaces.\n" );
    Abc_Print( -2, "  mNAME               module name (once, optional, default top)\n" );
    Abc_Print( -2, "  i[s][N][names]      comma-separated inputs or one auto-name a,b,...,z,a0,...\n" );
    Abc_Print( -2, "  w[s][N]name=expr    intermediate wire, reusable in expressions\n" );
    Abc_Print( -2, "  r[s][N]name=expr    register, expr gives its next value\n" );
    Abc_Print( -2, "  o[s][N][name]=expr  output, repeat as needed (auto-names o,o1,o2,...)\n" );
    Abc_Print( -2, "  [] means optional. Width N is 1..65536 (default 1), s before N means signed.\n" );
    Abc_Print( -2, "  Use i1s0 for a scalar named s0. Default is unsigned. Declare an output.\n" );
    Abc_Print( -2, "  Names start with a letter or _ and may then include digits and $.\n" );
    Abc_Print( -2, "  Use unique names without spaces. Auto-names skip all explicit names.\n" );
    Abc_Print( -2, "  Registers start at zero and update together on rising clk (implied input).\n" );
    Abc_Print( -2, "  Feedback must cross a register. Use @blast -a for clocked designs.\n" );
    Abc_Print( -2, "  Use SystemVerilog expressions with normal sizing, nested operators, ?:,\n" );
    Abc_Print( -2, "  slices, {concats} and reductions. Omit directives, strings and comments.\n" );
    Abc_Print( -2, "  Use # for the apostrophe in constants and casts, e.g. 8#hFF, #0, 4#(a).\n" );
    Abc_Print( -2, "\n" );
    Abc_Print( -2, "Built-in blocks: N,M,K = 1..1024, output z except rca. Prefix with\n" );
    Abc_Print( -2, "  s for signed inputs and result (smul, sadd, smac, ssum, sdot).\n" );
    Abc_Print( -2, "  mul(N[,M])  N-bit a times M-bit b, N+M bits (M defaults to N)\n" );
    Abc_Print( -2, "  add(N)      N-bit a,b, N+1 bit sum including carry\n" );
    Abc_Print( -2, "  mac(N)      N-bit a,b, 2N-bit c, 2N+1 bit a*b+c\n" );
    Abc_Print( -2, "  sum(N,K)    K N-bit inputs a0,a1,..., N+ceil(log2(K)) bits\n" );
    Abc_Print( -2, "  dot(N,K)    K N-bit pairs a0,b0,..., dot product in 2N+ceil(log2(K)) bits\n" );
    Abc_Print( -2, "  rca(N)      N full adders, a + b + cin gives N-bit s and cout\n" );
    Abc_Print( -2, "  mux(N)      N-bit a,b, scalar s, result s ? b : a\n" );
    Abc_Print( -2, "  popcount(N) count ones in a using ceil(log2(N+1)) bits\n" );
    Abc_Print( -2, "  -A auto uses *, array uses carry-save rows, wallace uses a compressor tree,\n" );
    Abc_Print( -2, "  booth uses radix-4 recoding and a tree. MAC includes c in the reduction.\n" );
    Abc_Print( -2, "  @blast chooses the final adder (Brent-Kung by default, ripple with -r).\n" );
    Abc_Print( -2, "\n" );
    Abc_Print( -2, "Examples:\n" );
    Abc_Print( -2, "  @gen -d rca(4)\n" );
    Abc_Print( -2, "  @gen -v \"mdot;i8a,b,c,d;o17z=a*b+c*d\"; @blast2; &ps\n" );
    Abc_Print( -2, "  @gen -d \"is8a,b;i1sel;os9z=sel ? a+b : a-b\"\n" );
    Abc_Print( -2, "  @gen \"i8a,b;w9t=a+b;o8=t[7:0];o=t[8]\"\n" );
    Abc_Print( -2, "  @gen \"i8a,b;r16p=a*b;r16q=p;o16z=q\"; @blast -a; &ps\n" );
    Abc_Print( -2, "  @gen \"i8a;r16acc=acc+a;o16z=acc\"; @blast -a; &ps\n" );
    Abc_Print( -2, "  @gen \"i4a,b,c;r4x=a;r4y=b;r4w=c;o9z=x*y+w\"; @retime; @blast -a; &ps\n" );
    Abc_Print( -2, "  @gen -A booth \"smac(8)\"; @blast -r; &ps\n" );
    Abc_Print( -2, "  @gen \"sdot(8,4)\"; @blast2; &ps\n" );
    Abc_Print( -2, "  @gen -A wallace -F mul.sv \"mul(16)\"\n" );
    return 1;
}

static int Sn_CommandSlang( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    char * pTopName = NULL, * pExtraFile = NULL;
    Vec_Ptr_t * vDefines = Vec_PtrAlloc(4), * vFiles;
    Vec_Ptr_t * vBlackboxes = Vec_PtrAlloc(4);
    Sn_ReadOptions_t Options;
    sn_design_t * pDesign;
    sn_module_id_t Top;
    Sn_Man_t * p;
    int c, fVerbose = 0, fPreserve = 0, nFiles, i;
    memset(&Options, 0, sizeof(Options));
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "MFDBIpsvh")) != EOF )
    {
        switch ( c )
        {
        case 'M':
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-%c\" should be followed by a module name.\n", c );
                goto usage;
            }
            pTopName = argv[globalUtilOptind++];
            break;
        case 'F':
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-F\" should be followed by a file name.\n" );
                goto usage;
            }
            pExtraFile = argv[globalUtilOptind++];
            break;
        case 'D':
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-D\" should be followed by definitions.\n" );
                goto usage;
            }
            Vec_PtrPush( vDefines, argv[globalUtilOptind++] );
            break;
        case 'p':
            fPreserve ^= 1;
            break;
        case 's':
            Options.fStrictModules ^= 1;
            break;
        case 'B':
            if (globalUtilOptind >= argc) goto usage;
            Vec_PtrPush(vBlackboxes, argv[globalUtilOptind++]);
            break;
        case 'I':
            Abc_Print( -1, "Command line switch \"-%c\" is not supported by the external SN frontend yet.\n", c );
            Vec_PtrFree( vDefines );
            Vec_PtrFree( vBlackboxes );
            return 1;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    nFiles = argc - globalUtilOptind + (pExtraFile != NULL);
    if ( nFiles == 0 )
        goto usage;
    vFiles = Vec_PtrAlloc(nFiles);
    for ( i = globalUtilOptind; i < argc; ++i ) Vec_PtrPush(vFiles, argv[i]);
    if ( pExtraFile ) Vec_PtrPush(vFiles, pExtraFile);
    Options.pTop = pTopName;
    Options.vDefines = vDefines;
    Options.vBlackboxes = vBlackboxes;
    Options.fVerbose = fVerbose;
    Options.fPreserveState = fPreserve;
    pDesign = Sn_ReadHdl(Vec_PtrSize(vFiles), (char **)Vec_PtrArray(vFiles), &Options, &Top,
                         Abc_FrameReadErr(pAbc));
    Vec_PtrFree(vFiles);
    Vec_PtrFree(vDefines);
    Vec_PtrFree(vBlackboxes);
    if ( !pDesign ) return 1;
    p = Sn_ManAlloc(pDesign, Top);
    Sn_AbcUpdateMan(pAbc, p);
    if ( fVerbose ) Abc_Print(1, "Loaded SN design with %zu modules.\n", pDesign->modules.size);
    return 0;
usage:
    Vec_PtrFree( vDefines );
    Vec_PtrFree( vBlackboxes );
    Abc_Print( -2, "usage: @slang [-M <module>] [-D <definition>] [-B <module>] [-F <file>] [-psvh] <file_name>...\n" );
    Abc_Print( -2, "\t         reads Verilog or SystemVerilog using the external sn frontend\n" );
    Abc_Print( -2, "\t         accepts plain and gzip-compressed sources (.v.gz, .sv.gz)\n" );
    Abc_Print( -2, "\t         based on Mike Popoloski's slang: https://github.com/MikePopoloski/slang\n" );
    Abc_Print( -2, "\t-M name : select the top module\n" );
    Abc_Print( -2, "\t-D def  : define one macro as NAME or NAME=value; may be repeated\n" );
    Abc_Print( -2, "\t-B name : import a declared module as an opaque black box; may be repeated\n" );
    Abc_Print( -2, "\t-F file : add another Verilog/SystemVerilog input file\n" );
    Abc_Print( -2, "\t-p      : preserve constant and unused state for CEC [default = no]\n" );
    Abc_Print( -2, "\t-s      : reject undeclared modules during import [default = no]\n" );
    Abc_Print( -2, "\t-v      : print the external command and frontend timing\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Preserves named arithmetic operators as real child modules.]

***********************************************************************/
static int Sn_CommandWrapArith( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc), * pWork;
    int c, Mode = SN_WRAP_MUL, Status;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "arh")) != EOF )
    {
        if ( c == 'a' ) Mode ^= SN_WRAP_ADD;
        else if ( c == 'r' ) Mode ^= SN_WRAP_MOD;
        else goto usage;
    }
    if ( argc != globalUtilOptind ) goto usage;
    if ( !p ) { Abc_Print(-1, "There is no current SN design.\n"); return 1; }
    if ( p->CecWrap ) { Abc_Print(-1, "Arithmetic operators have already been wrapped.\n"); return 1; }
    pWork = Sn_ManDup(p);
    if ( !pWork ) return 1;
    Status = Sn_CecWrapArith(pWork->pDesign, &pWork->Top, Mode, Abc_FrameReadOut(pAbc), Abc_FrameReadErr(pAbc));
    if ( Status <= 0 ) { Sn_ManFree(pWork); return Status < 0; }
    Sn_ManAdvanceRevision(pWork);
    Sn_AbcUpdateMan(pAbc, pWork);
    pWork->CecWrap = Mode;
    return 0;
usage:
    Abc_Print(-2, "usage: @wrap_arith [-arh]\n"
                  "\t       place multipliers in named modules before hierarchical synthesis\n"
                  "\t-a   : toggle wrapping binary adders too [default = no]\n"
                  "\t-r   : toggle wrapping remainder operators too [default = no]\n"
                  "\t-h   : print the command usage\n"
                  "\tExample: @cec -s; @wrap_arith -a; @cec -e -T 15; @map_ff; @map_cell -N 2 -r; @cec -m -k\n");
    return 1;
}

/**Function*************************************************************

  Synopsis    [Retimes the selected SN module transactionally.]

***********************************************************************/
static int Sn_CommandRetime( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * current, * work;
    sn_module_id_t module;
    const char * name = NULL;
    int c, preview = 0, ignore_init = 0, direction = 0, verbose = 0, steps = 1000, result;
    int growth = 0, conflicts = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "M:L:G:C:abinvh")) != EOF )
    {
        switch (c) {
        case 'M': name = globalUtilOptarg; break;
        case 'L': case 'G': case 'C': {
            char * end;
            long value;
            errno = 0;
            value = strtol(globalUtilOptarg, &end, 10);
            if (!*globalUtilOptarg || *end || errno == ERANGE || value < 0 || value > INT_MAX) goto usage;
            if (c == 'L') { if (value < 1 || value > 100000) goto usage; steps = (int)value; }
            if (c == 'G') { if (value && (value < 100 || value > 100000)) goto usage; growth = (int)value; }
            if (c == 'C') conflicts = (int)value;
            break;
        }
        case 'i': ignore_init ^= 1; break;
        case 'a': if (direction) goto usage; direction = 2; break;
        case 'b': if (direction) goto usage; direction = 1; break;
        case 'n': preview ^= 1; break;
        case 'v': verbose ^= 1; break;
        default: goto usage;
        }
    }
    if (argc != globalUtilOptind) goto usage;
    if (!Sn_CommandCheckDesign(pAbc)) return 1;
    current = Sn_AbcGetMan(pAbc);
    module = current->Top;
    if (name) {
        module = SN_INVALID_ID;
        for (size_t i = 0; i < current->pDesign->modules.size; ++i)
            if (!strcmp(name, sn_name_get(&current->pDesign->names,
                       sn_design_get_module(current->pDesign, (sn_module_id_t)i)->name))) { module = (sn_module_id_t)i; break; }
        if (module == SN_INVALID_ID) { fprintf(pAbc->Err, "@retime: module '%s' not found.\n", name); return 1; }
    }
    work = Sn_ManDup(current);
    if (!work) return 1;
    result = Sn_DesignRetimeWithLimits(work->pDesign, module, preview, steps, ignore_init, direction, verbose,
                                      growth, conflicts, pAbc->Out, pAbc->Err);
    if (!result || !sn_design_check(work->pDesign, pAbc->Err, false)) { Sn_ManFree(work); return 1; }
    if (preview || result == 1) { Sn_ManFree(work); return 0; }
    Sn_ManAdvanceRevision(work);
    Sn_AbcUpdateMan(pAbc, work);
    return 0;
usage:
    Abc_Print(-2, "usage: @retime [-M module] [-L steps] [-G percent] [-C conflicts] [-abinvh]\n"
                 "         retiming of registers with matching clock/reset/set/enable controls\n"
                 "  -M name : selected module definition (default: current top); children unchanged\n"
                 "  -L num  : maximum nonempty guidance batches per clock/edge domain, 1..100000 (default: 1000)\n"
                 "  -G num  : maximum register bits as percent of input, 100..100000 (default: 0 = unlimited)\n"
                 "  -C num  : maximum conflicts per initial/reset SAT query (default: 0 = unlimited)\n"
                 "  -i      : treat moved state as don't-care; skip initial-state computation\n"
                 "  -b      : backward only; default is forward only\n"
                 "  -a      : allow both directions; cannot combine with -b\n"
                 "  -n      : preview only; leave SN and GIA unchanged\n"
                 "  -v      : print detailed WLN guidance\n"
                 "  -h      : print usage\n"
                 "Default: move only fully initialized registers and compute their new initial values.\n"
                 "Backward moves solve initial values with SAT; infeasible moves are skipped.\n"
                 "SAT time and conflict limits default to zero (unlimited); -C optionally limits conflicts.\n"
                 "A batch exceeding -G is discarded; the best earlier legal prefix is kept.\n"
                 "With -i, known initial bits may be lost and new registers are uninitialized.\n"
                 "Sync and async controls are preserved; different control classes never move together.\n"
                 "Reset values are computed even with -i; infeasible reset/set moves are skipped.\n"
                 "Clock/edge domains are visited separately; clock cones are fixed.\n"
                 "Latches, LOOP pairs and opaque objects are fixed boundaries with zero output arrival.\n"
                 "All RTL operators contribute AIG-level delay (minimum 1), including fixed operators.\n"
                 "The estimate is maximum segment delay between boundaries, not delay through them.\n");
    return 1;
}

/**Function*************************************************************

  Synopsis    [Rewrites word-level addition and subtraction trees.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Sn_CommandOptArith( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * current, * work;
    sn_module_id_t root;
    sn_opt_arith_stats_t stats;
    const char * name = NULL;
    int c, preview = 0, verbose = 0;
    Extra_UtilGetoptReset();
    while ((c = Extra_UtilGetopt(argc, argv, "M:nvh")) != EOF) {
        if (c == 'M') name = globalUtilOptarg;
        else if (c == 'n') preview ^= 1;
        else if (c == 'v') verbose ^= 1;
        else goto usage;
    }
    if (argc != globalUtilOptind) goto usage;
    if (!Sn_CommandCheckDesign(pAbc)) return 1;
    current = Sn_AbcGetMan(pAbc);
    root = name ? sn_design_find_module(current->pDesign, name) : current->Top;
    if (root == SN_INVALID_ID) { fprintf(pAbc->Err, "@opt_arith: module '%s' not found.\n", name); return 1; }
    work = Sn_ManDup(current);
    if (!work) return 1;
    stats = sn_design_opt_arith(work->pDesign, root, verbose ? pAbc->Out : NULL);
    if (!sn_design_check(work->pDesign, pAbc->Err, false)) { Sn_ManFree(work); return 1; }
    fprintf(pAbc->Out, "@opt_arith: %zu carry-in additions in %zu module definitions%s.\n",
            stats.carry_adds, stats.modules, preview ? " (preview; design unchanged)" : "");
    fprintf(pAbc->Out, "@opt_arith: %zu CSA trees using %zu vector full adders%s.\n",
            stats.csa_trees, stats.compressors, preview ? " (preview)" : "");
    fprintf(pAbc->Out, "@opt_arith: %zu scalar carry-ins absorbed in CSA trees.\n", stats.absorbed_carries);
    if (preview || (!stats.carry_adds && !stats.csa_trees)) { Sn_ManFree(work); return 0; }
    Sn_ManAdvanceRevision(work);
    Sn_AbcUpdateMan(pAbc, work);
    return 0;
usage:
    Abc_Print(-2, "usage: @opt_arith [-M module] [-nvh]\n"
                 "\t         fuses carry-ins and compresses word-level add/sub trees\n"
                 "\t-M name : select module and reachable hierarchy [default = current top]\n"
                 "\t-n      : toggle preview without changing SN or GIA [default = %s]\n"
                 "\t-v      : toggle per-module rewrite counts [default = %s]\n"
                 "\t-h      : print the command usage\n", preview ? "yes" : "no", verbose ? "yes" : "no");
    return 1;
}

/**Function*************************************************************

  Synopsis    [Balances word-level muxes and compresses LUT4 data cones.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Sn_CommandOptMux4( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * current, * work;
    sn_module_id_t root;
    sn_mux4_stats_t stats;
    const char * name = NULL;
    int c, preview = 0, verbose = 0, area_only = 0, threshold = 0;
    Extra_UtilGetoptReset();
    while ((c = Extra_UtilGetopt(argc, argv, "M:L:anvh")) != EOF) {
        if (c == 'M') name = globalUtilOptarg;
        else if (c == 'L') {
            char * end;
            long value;
            errno = 0;
            value = strtol(globalUtilOptarg, &end, 10);
            if (!*globalUtilOptarg || *end || errno == ERANGE || value < 0 || value > INT_MAX || value == 1) goto usage;
            threshold = (int)value;
        }
        else if (c == 'n') preview ^= 1;
        else if (c == 'v') verbose ^= 1;
        else if (c == 'a') area_only ^= 1;
        else goto usage;
    }
    if (argc != globalUtilOptind) goto usage;
    if (!Sn_CommandCheckDesign(pAbc)) return 1;
    current = Sn_AbcGetMan(pAbc);
    root = name ? sn_design_find_module(current->pDesign, name) : current->Top;
    if (root == SN_INVALID_ID) { fprintf(pAbc->Err, "@opt_mux4: module '%s' not found.\n", name); return 1; }
    work = Sn_ManDup(current);
    if (!work) return 1;
    stats = sn_design_mux4_config(work->pDesign, root, verbose ? pAbc->Out : NULL, area_only != 0, (unsigned)threshold);
    if (!sn_design_check(work->pDesign, pAbc->Err, false)) { Sn_ManFree(work); return 1; }
    fprintf(pAbc->Out, "@opt_mux4: %zu triplets in %zu module definitions; %llu bus bits; estimated LUT4 saving %llu%s.\n",
        stats.triplets, stats.modules, (unsigned long long)stats.bits, (unsigned long long)stats.savings,
        preview ? " (preview; design unchanged)" : "");
    fprintf(pAbc->Out, "@opt_mux4: %zu priority chains balanced; %s.\n", stats.chains,
        area_only ? "area-only mode" : "depth-aware compression");
    fprintf(pAbc->Out, "@opt_mux4: %zu delay-improving rotations.\n", stats.rotations);
    fprintf(pAbc->Out, "@opt_mux4: %zu slice/replicate views exposed; %zu constant/repeated-leaf groups folded.\n", stats.views, stats.folds);
    if (preview || (!stats.triplets && !stats.chains && !stats.rotations && !stats.views && !stats.folds)) { Sn_ManFree(work); return 0; }
    Sn_ManAdvanceRevision(work);
    Sn_AbcUpdateMan(pAbc, work);
    return 0;
usage:
    Abc_Print(-2, "usage: @opt_mux4 [-M module] [-L num] [-anvh]\n"
                 "\t         balances mux trees and compresses triplets for LUT4 mapping\n"
                 "\t-M name : select module and reachable hierarchy [default = current top]\n"
                 "\t-L num  : minimum priority-chain mux count; 0 chooses 8 for buses, 32 for scalars [default = 0]\n"
                 "\t-a      : toggle area-only compression without depth guard [default = %s]\n"
                 "\t-n      : toggle preview without changing SN or GIA [default = %s]\n"
                 "\t-v      : toggle per-module rewrite counts [default = %s]\n"
                 "\t-h      : print the command usage\n", area_only ? "yes" : "no", preview ? "yes" : "no", verbose ? "yes" : "no");
    return 1;
}
static int Sn_CommandCollapse( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        switch ( c )
        {
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_ManDup( Sn_AbcGetMan(pAbc) );
    if ( p == NULL )
    {
        Abc_Print( -1, "Cannot duplicate the current SN design.\n" );
        return 1;
    }
    p->Top = sn_design_collapse_module_tech( p->pDesign, p->Top );
    assert( sn_design_is_topo(p->pDesign) );
    Sn_ManAdvanceRevision( p );
    Sn_AbcUpdateMan( pAbc, p );
    if ( fVerbose )
        Abc_Print( 1, "Collapsed SN design into module \"%s\".\n",
                   sn_name_get(&p->pDesign->names, sn_design_get_module_const(p->pDesign, p->Top)->name) );
    return 0;

usage:
    Abc_Print( -2, "usage: @collapse [-vh]\n" );
    Abc_Print( -2, "\t         flattens user hierarchy while preserving mapped technology primitives\n" );
    Abc_Print( -2, "\t-v      : print the resulting flat module name\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandMapTech( Abc_Frame_t * pAbc, int fMapMem, int fMapDsp, int fMapAdd, int fMapSrl,
                              int MinAddWidth, int fVerbose )
{
    Sn_Man_t * p = Sn_ManDup( Sn_AbcGetMan(pAbc) );
    sn_tech_t Tech = sn_tech_xilinx_ultrascale();
    sn_tech_map_options_t Options = sn_tech_map_default_options();
    sn_tech_map_stats_t Stats;
    memset(&Stats, 0, sizeof(Stats));
    Options.map_memories = fMapMem != 0;
    Options.map_multipliers = fMapDsp != 0;
    Options.map_adders = fMapAdd != 0;
    Options.map_shift_registers = fMapSrl != 0;
    Options.add.min_width = MinAddWidth > 0 ? (uint32_t)MinAddWidth : Options.add.min_width;
    if ( p == NULL )
    {
        Abc_Print( -1, "Cannot duplicate the current SN design.\n" );
        return 1;
    }
    if ( !sn_design_check(p->pDesign, Abc_FrameReadErr(pAbc), false) )
    {
        Sn_ManFree( p );
        return 1;
    }
    p->Top = sn_design_map_tech_hierarchy( p->pDesign, p->Top, &Tech, &Options, &Stats );
    if ( p->Top == SN_INVALID_ID )
    {
        Abc_Print( -1, "Technology mapping cannot honor the requested hard-block constraints.\n" );
        Sn_ManFree( p );
        return 1;
    }
    if ( !sn_design_check(p->pDesign, Abc_FrameReadErr(pAbc), false) )
    {
        Sn_ManFree( p );
        return 1;
    }
    p->Technology = SN_COMMAND_TECH_XILINX_ULTRASCALE;
    Sn_ManAdvanceRevision( p );
    Sn_AbcUpdateMan( pAbc, p );
    if ( fVerbose )
        Abc_Print( 1, "Mapped SN design: memory instances = %zu  DSP instances = %zu  CARRY4 instances = %zu  "
                   "SRL instances = %zu.\n",
                   Stats.mem_insts, Stats.dsp_insts, Stats.carry_insts, Stats.srl_insts );
    return 0;
}

static int Sn_CommandCheck( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    if ( !sn_design_check(Sn_AbcGetMan(pAbc)->pDesign, Abc_FrameReadErr(pAbc), fVerbose != 0) )
        return 1;
    if ( !fVerbose )
        Abc_Print( 1, "SN design is consistent.\n" );
    return 0;

usage:
    Abc_Print( -2, "usage: @check [-vh]\n" );
    Abc_Print( -2, "\t         checks the complete SN design for structural consistency\n" );
    Abc_Print( -2, "\t-v      : print per-module and design summaries\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Previews or lowers the selected SN memories to registers.]

  Description [With -c the highest-numbered enabled port writing a word wins. Only
               -a -c skips selected memories that cannot be lowered.]

***********************************************************************/
static int Sn_CommandLowerMem( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    sn_lower_mem_t Ctx;
    Vec_Ptr_t * vPaths = Vec_PtrAlloc(4);
    const char * pModule = NULL;
    int c, Ret = 1, fPreview = 0, fVerbose = 0;
    sn_profile_t Timer;
    Sn_Man_t * p, * pNew = NULL;
    sn_module_id_t Root;
    memset(&Ctx, 0, sizeof(Ctx));
    Extra_UtilGetoptReset();
    while ((c = Extra_UtilGetopt(argc, argv, "MSIacnvh")) != EOF)
    {
        if (c == 'a') Ctx.all = true;
        else if (c == 'c') Ctx.multi_writers = !Ctx.multi_writers;
        else if (c == 'n') fPreview = 1;
        else if (c == 'v') fVerbose ^= 1;
        else if (c == 'M' || c == 'S' || c == 'I')
        {
            if (globalUtilOptind == argc) goto usage;
            const char * Value = argv[globalUtilOptind++];
            if (c == 'M') pModule = Value;
            else if (c == 'I') Vec_PtrPush(vPaths, (void *)Value);
            else
            {
                char * End;
                unsigned long long Bits = strtoull(Value, &End, 10);
                if (*Value < '0' || *Value > '9' || *End || !Bits || Bits > UINT32_MAX) goto usage;
                Ctx.max_bits = (uint64_t)Bits;
            }
        }
        else goto usage;
    }
    if (globalUtilOptind != argc || (!Ctx.all && !Ctx.max_bits && !Vec_PtrSize(vPaths))) goto usage;
    if (!Sn_CommandCheckDesign(pAbc)) goto done;
    p = Sn_AbcGetMan(pAbc);
    Root = pModule ? sn_design_find_module(p->pDesign, pModule) : p->Top;
    if (Root == SN_INVALID_ID) { Abc_Print(-1, "Unknown SN module '%s'.\n", pModule); goto done; }
    Ctx.design = p->pDesign;
    Ctx.root_name = sn_name_get(&Ctx.design->names, sn_design_get_module(Ctx.design, Root)->name);
    Ctx.paths = (const char **)Vec_PtrArray(vPaths);
    Ctx.path_count = Vec_PtrSize(vPaths);
    Ctx.matched = ABC_CALLOC(unsigned char, Ctx.path_count + 1);
    Ctx.out = Abc_FrameReadOut(pAbc);
    Ctx.preview = Ctx.valid = true;
    Ctx.profile = Sn_ProfileStart(&Timer,pAbc,"@lower_mem",fVerbose);
    sn_profile_phase(Ctx.profile,"preview");
    sn_lower_mem_visit(&Ctx, Root, "");
    for (size_t i = 0; i < Ctx.path_count; i++)
        if (!Ctx.matched[i])
        {
            Abc_Print(-1, "Unmatched memory or memory-containing instance path '%s'.\n", Ctx.paths[i]);
            Ctx.valid = false;
        }
    Abc_Print(1, "Selected %llu memory occurrences: %llu storage flop bits, %llu read-register bits, "
                 "%llu decoded read-mux data bits.\n",
              (unsigned long long)Ctx.memories, (unsigned long long)Ctx.storage_bits,
              (unsigned long long)Ctx.read_reg_bits, (unsigned long long)Ctx.mux_bits);
    if (!(Ctx.profile && Ctx.profile->compact) && Ctx.memories > 32) Abc_Print(1, "  %llu additional selections omitted.\n",
                                   (unsigned long long)(Ctx.memories - 32));
    if (!(Ctx.profile && Ctx.profile->compact) && Ctx.excluded > 10) Abc_Print(1, "  %llu additional selections excluded by -S.\n",
                                    (unsigned long long)(Ctx.excluded - 10));
    if (Ctx.storage_bits + Ctx.read_reg_bits >= 1048576 || Ctx.mux_bits >= 8388608)
        Abc_Print(1, "Warning: large memory expansion; consider -S or narrower -I selection.\n");
    if (!Ctx.valid) goto done;
    if (fPreview || !Ctx.memories) { Ret = 0; goto done; }
    sn_profile_phase(Ctx.profile,"copy");
    pNew = Sn_ManDup(p);
    if (!pNew) goto done;
    Ctx.design = pNew->pDesign;
    if (!sn_lower_mem_commit(&Ctx, Root, &pNew->Top)) goto done;
    sn_profile_phase(Ctx.profile,"check");
    if (!sn_design_check(Ctx.design, Abc_FrameReadErr(pAbc), false)) goto done;
    sn_profile_phase(Ctx.profile,"install");
    Sn_ManAdvanceRevision(pNew);
    Sn_AbcUpdateMan(pAbc, pNew);
    if ( pNew->pCecSpec )
        Sn_CecLowerSave(pNew, pModule, vPaths, Ctx.max_bits, Ctx.all, Ctx.multi_writers);
    pNew = NULL;
    Abc_Print(1, "Selected memories lowered; remaining memories are unchanged.\n");
    Ret = 0;
    goto done;
usage:
    Abc_Print(-2, "usage: @lower_mem [-M module] [-I path]... [-S max_bits] [-acnvh]\n"
                  "\t         lower selected native arrays to registers and read muxes\n"
                  "\t-M <str> : selected module and hierarchy [default = current top]\n"
                  "\t-I <str> : memory path or instance subtree, relative to selected root\n"
                  "\t-S <num> : limit width times declared depth per array, intersecting path selection\n"
                  "\t-a       : explicitly select all native memories\n"
                  "\t-c       : toggle multiple writers on one clock [default = no]\n"
                  "\t-n       : preview expansion and unsupported memories\n"
                  "\t-v       : print phase times and progress\n"
                  "\t-h       : print the command usage\n"
                  "\t         at least one of -I, -S, -a is required\n"
                  "\t         preview and lowering omit trailing words beyond all port addresses\n"
                  "\t         -c gives the highest enabled SN port priority on collisions\n"
                  "\t         -a -c skips unsupported memories and reports each skip\n"
                  "\t         out-of-range reads are zero; writes are ignored\n");

done:
    if (pNew) Sn_ManFree(pNew);
    ABC_FREE(Ctx.cache);
    ABC_FREE(Ctx.matched);
    if (Ctx.profile)
    {
        fprintf(Ctx.profile->out,"%s@lower_mem profile selected=%llu storage_bits=%llu read_register_bits=%llu "
                "mux_bits=%llu expanded=%llu rebuilt=%llu visits=%llu skipped=%llu excluded=%llu multi_writer=%llu\n",sn_profile_prefix(Ctx.profile),
                (unsigned long long)Ctx.memories,(unsigned long long)Ctx.storage_bits,
                (unsigned long long)Ctx.read_reg_bits,(unsigned long long)Ctx.mux_bits,
                (unsigned long long)Ctx.expanded,(unsigned long long)Ctx.rebuilt,(unsigned long long)Ctx.visits,
                (unsigned long long)Ctx.skipped,(unsigned long long)Ctx.excluded,(unsigned long long)Ctx.multi);
        sn_profile_finish(Ctx.profile,Ret == 0);
    }
    Vec_PtrFree(vPaths);
    return Ret;
}

static int Sn_CommandMapMem( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    return Sn_CommandMapTech( pAbc, 1, 0, 0, 0, 0, fVerbose );

usage:
    Abc_Print( -2, "usage: @map_mem [-vh]\n" );
    Abc_Print( -2, "\t         maps memories into AMD/Xilinx UltraScale+ primitives\n" );
    Abc_Print( -2, "\t-v      : print mapping statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandMapDsp( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    return Sn_CommandMapTech( pAbc, 0, 1, 0, 0, 0, fVerbose );

usage:
    Abc_Print( -2, "usage: @map_dsp [-vh]\n" );
    Abc_Print( -2, "\t         maps multipliers into AMD/Xilinx UltraScale+ DSP primitives\n" );
    Abc_Print( -2, "\t-v      : print mapping statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandMapAdd( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int c, MinWidth = 0, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "Wvh")) != EOF )
    {
        if ( c == 'W' )
        {
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-W\" should be followed by an integer.\n" );
                goto usage;
            }
            MinWidth = atoi(argv[globalUtilOptind]);
            globalUtilOptind++;
            if ( MinWidth < 1 )
                goto usage;
        }
        else if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    return Sn_CommandMapTech( pAbc, 0, 0, 1, 0, MinWidth, fVerbose );

usage:
    Abc_Print( -2, "usage: @map_add [-W num] [-vh]\n" );
    Abc_Print( -2, "\t         maps adders and subtractors into AMD/Xilinx UltraScale+ CARRY4 primitives\n" );
    Abc_Print( -2, "\t-W num  : the minimum adder width mapped into carry chains [default = 3]\n" );
    Abc_Print( -2, "\t-v      : print mapping statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Surveys sequential cells or maps native registers and latches.]

***********************************************************************/
static int Sn_CommandMapFf( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p, * pWork;
    sn_library_t * pLibrary;
    uint8_t * pTargets;
    sn_ff_map_stats_t Stats;
    sn_ff_map_profile_t Profile = {0};
    sn_profile_t Timer;
    abctime Begin, Selected, Copied, Mapped, Checked;
    int c, Success, fVerbose = 0, fInfo = 0;
    int fDiscardInit = 0, fExclusive = 0, fAsyncLoad = 0, fAllowInverted = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "dilmpvh")) != EOF )
        if ( c == 'i' ) fInfo ^= 1;
        else if ( c == 'v' ) fVerbose ^= 1;
        else if ( c == 'd' ) fDiscardInit ^= 1;
        else if ( c == 'm' ) fExclusive ^= 1;
        else if ( c == 'l' ) fAsyncLoad ^= 1;
        else if ( c == 'p' ) fAllowInverted ^= 1;
        else goto usage;
    if ( argc != globalUtilOptind || (fInfo && (fDiscardInit || fExclusive || fAsyncLoad || fAllowInverted || fVerbose)) )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) ) return 1;
    Profile.monitor = Sn_ProfileStart(&Timer,pAbc,"@map_ff",fVerbose);
    fVerbose = Profile.monitor != NULL;
    Begin = fVerbose ? Timer.start : 0;
    p = Sn_AbcGetMan(pAbc);
    pLibrary = p->pDesign->library;
    if ( !pLibrary || !p->TargetModels.size )
    {
        Abc_Print(-1, "Load the selected target models with @read_lib before @map_ff.\n");
        return 1;
    }
    pTargets = ABC_CALLOC(uint8_t, pLibrary->cell_count);
    if ( !pTargets ) return 1;
    for ( size_t Target = 0; Target < p->TargetModels.size; ++Target )
    {
        Sn_TargetIdentity_t Identity = sn_vec_at(Sn_TargetIdentity_t, &p->TargetModels, Target);
        int Found = 0;
        for ( uint32_t Model = 0; Model < pLibrary->model_count; ++Model )
            if ( pLibrary->models[Model]->source_size == Identity.Size &&
                 pLibrary->models[Model]->source_hash == Identity.Hash )
            {
                Found = 1;
                for ( uint32_t Cell = 0; Cell < pLibrary->cell_count; ++Cell )
                    pTargets[Cell] |= pLibrary->cells[Cell].model == pLibrary->models[Model];
            }
        if ( !Found )
        {
            Abc_Print(-1, "Selected target is absent from this design; attach it with @read_lib.\n");
            ABC_FREE(pTargets);
            return 1;
        }
    }
    if ( fInfo )
    {
        unsigned Eligible = 0;
        for ( uint32_t Cell = 0; Cell < pLibrary->cell_count; ++Cell )
        {
            sn_seq_info_t Info;
            if ( !pTargets[Cell] ) continue;
            if ( !sn_library_seq_info(pLibrary, Cell, &Info) )
            {
                sn_seq_info_destroy(&Info);
                ABC_FREE(pTargets);
                return 1;
            }
            if ( Info.state )
            {
                const sn_library_cell_t * pCell = &pLibrary->cells[Cell];
                const sn_lib_cell_t * pRecord = &pCell->model->cells[pCell->local_id];
                fprintf(pAbc->Out, "%s: %s, area %.9g, mapping %s\n", sn_lib_name(pCell->model, pRecord->name),
                        Info.latch ? "latch" : "FF", pRecord->area, Info.map_reason ? Info.map_reason : "eligible");
                Eligible += Info.map_reason == NULL;
            }
            sn_seq_info_destroy(&Info);
        }
        fprintf(pAbc->Out, "Sequential target survey: %u eligible cells; no design mutation.\n", Eligible);
        ABC_FREE(pTargets);
        return 0;
    }
    Selected = fVerbose ? Abc_ClockHr() : 0;
    pWork = Sn_ManDup(p);
    if ( !pWork ) { ABC_FREE(pTargets); return 1; }
    Profile.now = Sn_ProfileTimeNs;
    Copied = fVerbose ? Abc_ClockHr() : 0;
    Success = sn_design_map_ff_configured(pWork->pDesign, pWork->Top, pTargets, fDiscardInit != 0,
                                          fExclusive != 0, fAsyncLoad != 0, fAllowInverted != 0,
                                          &Stats, pAbc->Err, fVerbose ? &Profile : NULL);
    Mapped = fVerbose ? Abc_ClockHr() : 0;
    Success = Success && sn_design_check(pWork->pDesign, pAbc->Err, false);
    Checked = fVerbose ? Abc_ClockHr() : 0;
    ABC_FREE(pTargets);
    if ( !Success )
    {
        Sn_ManFree(pWork);
        return 1;
    }
    Sn_ManAdvanceRevision(pWork);
    Sn_AbcUpdateMan(pAbc, pWork);
    if ( fVerbose )
    {
        abctime End = Abc_ClockHr();
        abctime Other = Mapped - Copied - Profile.library - Profile.candidates - Profile.traversal -
                        Profile.construct - Profile.reconnect - Profile.compact - Profile.replace;
        fprintf( pAbc->Out, "%s@map_ff phases (s) targets=%.6f copy=%.6f library=%.6f candidates=%.6f "
                 "traversal=%.6f construct=%.6f reconnect=%.6f compact=%.6f replace=%.6f "
                 "other=%.6f check=%.6f install=%.6f total=%.6f\n",
                 sn_profile_prefix(Profile.monitor), (Selected-Begin)*1e-9, (Copied-Selected)*1e-9, Profile.library*1e-9, Profile.candidates*1e-9,
                 Profile.traversal*1e-9, Profile.construct*1e-9, Profile.reconnect*1e-9, Profile.compact*1e-9,
                 Profile.replace*1e-9, Other*1e-9, (Checked-Mapped)*1e-9, (End-Checked)*1e-9, (End-Begin)*1e-9 );
        if ( Stats.modules )
            fprintf( pAbc->Out, "%s@map_ff profile   slowest definition m%u took %.6f s including reconstruction.\n",
                     sn_profile_prefix(Profile.monitor), Profile.slowest_module, Profile.slowest*1e-9 );
        if ( Timer.compact )
            fprintf(pAbc->Out,"[snprofile] @map_ff modules=%zu registers=%zu bits=%zu latches=%zu "
                    "discarded_init_bits=%zu exclusive_bits=%zu async_load_bits=%zu\n",
                    Stats.modules,Stats.registers,Stats.bits,Stats.latches,Stats.discarded_init_bits,
                    Stats.exclusive_bits,Stats.async_load_bits);
    }
    Abc_Print(1, "Sequential cell mapping: %zu modules, %zu registers, %zu bits (%zu latch bits); "
                "%zu clock/gate pin inversions, %zu verified inactive async ties.\n",
                Stats.modules, Stats.registers, Stats.bits, Stats.latches, Stats.clock_inversions, Stats.inactive_ties);
    if ( Stats.discarded_init_bits )
        Abc_Print(1, "WARNING: discarded explicit initialization on %zu register bits in shared module definitions. "
                    "Physical evaluation only; this mapping is not equivalence-preserving.\n", Stats.discarded_init_bits);
    if ( Stats.exclusive_bits )
        Abc_Print(1, "WARNING: assumed mutually exclusive asynchronous set and reset on %zu register bits. "
                    "ABC did not verify this assumption.\n", Stats.exclusive_bits);
    if ( Stats.async_load_bits )
        Abc_Print(1, "WARNING: asynchronous load on %zu bits assumes stable data before and throughout reset. "
                    "The mapped outputs follow data changes during reset. ABC did not verify stability.\n",
                    Stats.async_load_bits);
    if ( Stats.inverted_state_bits )
        Abc_Print(1, "WARNING: inverted state polarity on %zu bit%s in shared module definitions. "
                    "Equivalence checking must account for sn_state_phase.\n",
                    Stats.inverted_state_bits, Stats.inverted_state_bits == 1 ? "" : "s");
    return 0;
usage:
    Abc_Print( -2, "usage: @map_ff [-dlmpv | -i] [-h]\n" );
    Abc_Print( -2, "\t        maps FFs and latches to library cells, preserving RTL state polarity by default\n" );
    Abc_Print( -2, "\t-d    : toggle discarding initialization for physical estimates only [default = no]\n" );
    Abc_Print( -2, "\t-l    : toggle assuming async load data is stable before and throughout reset [default = no]\n" );
    Abc_Print( -2, "\t-m    : toggle assuming mutually exclusive async set and reset [default = no]\n" );
    Abc_Print( -2, "\t-p    : toggle allowing inverted state for a missing clear or preset [default = no]\n" );
    Abc_Print( -2, "\t-v    : toggle reporting phase times and the slowest module [default = no]\n" );
    Abc_Print( -2, "\t-i    : survey sequential cells without mapping (use alone)\n" );
    Abc_Print( -2, "\t-h    : print the command usage\n" );
    return 1;
}

static int Sn_CommandMapDff( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    sn_dff_map_options_t Options = sn_dff_map_default_options();
    sn_dff_map_stats_t Stats;
    int c, fVerbose = 0;
    memset(&Stats, 0, sizeof(Stats));
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "cmlvh")) != EOF )
    {
        if ( c == 'c' )
            Options.fold_constants = !Options.fold_constants;
        else if ( c == 'm' )
            Options.merge_registers = !Options.merge_registers;
        else if ( c == 'l' )
            Options.merge_logic = !Options.merge_logic;
        else if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_ManDup( Sn_AbcGetMan(pAbc) );
    if ( p == NULL )
    {
        Abc_Print( -1, "Cannot duplicate the current SN design.\n" );
        return 1;
    }
    if ( !sn_design_check(p->pDesign, Abc_FrameReadErr(pAbc), false) )
    {
        Sn_ManFree( p );
        return 1;
    }
    p->Top = sn_design_opt_dff_hierarchy( p->pDesign, p->Top, &Options, &Stats );
    if ( !sn_design_check(p->pDesign, Abc_FrameReadErr(pAbc), false) )
    {
        Sn_ManFree( p );
        return 1;
    }
    Sn_ManAdvanceRevision( p );
    Sn_AbcUpdateMan( pAbc, p );
    if ( fVerbose )
        Abc_Print( 1, "Register optimization: modules changed = %zu  constant regs = %zu  merged regs = %zu  "
                   "shared objects = %zu  regs %zu (%zu bits) -> %zu (%zu bits).\n",
                   Stats.modules_changed, Stats.const_regs, Stats.merged_regs, Stats.merged_objects,
                   Stats.regs_before, Stats.reg_bits_before, Stats.regs_after, Stats.reg_bits_after );
    return 0;

usage:
    Abc_Print( -2, "usage: @map_dff [-cmlvh]\n" );
    Abc_Print( -2, "\t         optimizes registers before flip-flop technology mapping:\n" );
    Abc_Print( -2, "\t         folds provably constant registers, merges identical registers,\n" );
    Abc_Print( -2, "\t         shares identical logic, and sweeps unobservable cones\n" );
    Abc_Print( -2, "\t-c      : toggle folding constant registers [default = yes]\n" );
    Abc_Print( -2, "\t-m      : toggle merging identical registers [default = yes]\n" );
    Abc_Print( -2, "\t-l      : toggle sharing identical logic [default = yes]\n" );
    Abc_Print( -2, "\t-v      : print optimization statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandMapSrl( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    return Sn_CommandMapTech( pAbc, 0, 0, 0, 1, 0, fVerbose );

usage:
    Abc_Print( -2, "usage: @map_srl [-vh]\n" );
    Abc_Print( -2, "\t         extracts shift-register memories into behavioral SRL primitives\n" );
    Abc_Print( -2, "\t-v      : print mapping statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandOptMux( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p, * pCurrent;
    sn_share_options_t Options = sn_share_default_options();
    sn_share_stats_t Stats;
    int c, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "vh")) != EOF )
    {
        if ( c == 'v' )
            fVerbose ^= 1;
        else
            goto usage;
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    pCurrent = Sn_AbcGetMan( pAbc );
    if ( !sn_design_check(pCurrent->pDesign, Abc_FrameReadErr(pAbc), 0) )
    {
        Abc_Print( -1, "Cannot @opt_mux: the current SN design is inconsistent.\n" );
        return 1;
    }
    p = Sn_ManDup( pCurrent );
    if ( p == NULL )
    {
        Abc_Print( -1, "Cannot duplicate the current SN design.\n" );
        return 1;
    }
    Stats = sn_design_share( p->pDesign, Options );
    if ( !sn_design_check(p->pDesign, Abc_FrameReadErr(pAbc), 0) )
    {
        Abc_Print( -1, "Cannot @opt_mux: the transformed SN design is inconsistent.\n" );
        Sn_ManFree( p );
        return 1;
    }
    if ( Stats.modules == 0 )
    {
        Sn_ManFree( p );
        if ( fVerbose )
            Abc_Print( 1, "Optimized SN mux paths: no profitable rewrites.\n" );
        return 0;
    }
    Sn_ManAdvanceRevision( p );
    Sn_AbcUpdateMan( pAbc, p );
    if ( fVerbose )
        Abc_Print( 1, "Optimized SN mux paths: modules = %llu  registers = %llu  muxes = %llu  paths = %llu -> %llu.\n",
                   (unsigned long long)Stats.modules, (unsigned long long)Stats.registers,
                   (unsigned long long)Stats.muxes, (unsigned long long)Stats.paths_before,
                   (unsigned long long)Stats.paths_after );
    return 0;

usage:
    Abc_Print( -2, "usage: @opt_mux [-vh]\n" );
    Abc_Print( -2, "\t         shares repeated alternatives in register mux cones\n" );
    Abc_Print( -2, "\t-v      : print transformation statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static ABC_UINT64_T Sn_SignatureWord( ABC_UINT64_T Signature, ABC_UINT64_T Word )
{
    int i;
    for ( i = 0; i < 8; i++ )
    {
        Signature ^= (unsigned char)(Word >> (8 * i));
        Signature *= ABC_CONST(1099511628211);
    }
    return Signature;
}

static ABC_UINT64_T Sn_SignatureString( ABC_UINT64_T Signature, const char * pString )
{
    if ( pString == NULL )
        return Sn_SignatureWord( Signature, ~(ABC_UINT64_T)0 );
    while ( *pString )
    {
        Signature ^= (unsigned char)*pString++;
        Signature *= ABC_CONST(1099511628211);
    }
    return Sn_SignatureWord( Signature, 0 );
}

// Snapshot the library vocabulary, functions, pin order and ranking costs.
// Mio's root collector legitimately renumbers Cell during &nf, so Cell itself
// is not a generation marker. Reconstruction uses that same root collector.
static ABC_UINT64_T Sn_GenlibSignature( Mio_Library_t * pLibrary )
{
    ABC_UINT64_T Signature = ABC_CONST(0xcbf29ce484222325);
    Mio_Gate_t * pGate;
    if ( !pLibrary )
        return 0;
    Mio_LibraryForEachGate( pLibrary, pGate )
    {
        Mio_Pin_t * pPin;
        int Inputs = Mio_GateReadPinNum(pGate);
        uint64_t Truth[SN_MIO_TRUTH_MAX_WORDS];
        int HasTruth = sn_mio_copy_truth(pGate, Truth);
        union { double Real; ABC_UINT64_T Bits; } Area, Delay;
        Area.Real = Mio_GateReadArea(pGate);
        Delay.Real = Mio_GateReadDelayMax(pGate);
        Signature = Sn_SignatureWord( Signature, Area.Bits );
        Signature = Sn_SignatureWord( Signature, Delay.Bits );
        Signature = Sn_SignatureString( Signature, Mio_GateReadName(pGate) );
        Signature = Sn_SignatureString( Signature, Mio_GateReadOutName(pGate) );
        Signature = Sn_SignatureWord( Signature, Inputs );
        Mio_GateForEachPin( pGate, pPin )
            Signature = Sn_SignatureString( Signature, Mio_PinReadName(pPin) );
        Signature = Sn_SignatureWord(Signature, HasTruth);
        if ( HasTruth )
            for ( unsigned i = 0; i < (Inputs <= 6 ? 1u : 1u << (Inputs - 6)); ++i )
                Signature = Sn_SignatureWord( Signature, Truth[i] );
        else
            Signature = Sn_SignatureString(Signature, Mio_GateReadForm(pGate));
    }
    return Signature;
}

static ABC_UINT64_T Sn_BoundaryBitSignature( ABC_UINT64_T Signature,
                                             const sn_blast_boundary_bit_t * pBit )
{
    Signature = Sn_SignatureWord( Signature, (uint32_t)pBit->kind );
    Signature = Sn_SignatureWord( Signature, pBit->signal.occurrence );
    Signature = Sn_SignatureWord( Signature, pBit->signal.object );
    Signature = Sn_SignatureWord( Signature, pBit->signal.bit );
    Signature = Sn_SignatureWord( Signature, pBit->owner );
    return Sn_SignatureWord( Signature, pBit->port );
}

// This signature covers the selected module and every table that gives meaning to a boundary owner. Endpoint order,
// kind, hierarchical signal reference, owner, port, and bit are included explicitly to avoid hashing struct padding.
static ABC_UINT64_T Sn_BoundarySignature( const Sn_Man_t * p )
{
    ABC_UINT64_T Signature = ABC_CONST(0xcbf29ce484222325);
    size_t i;
    int Slot;
    Signature = Sn_SignatureWord( Signature, p->BlastModule );
    Signature = Sn_SignatureString( Signature, sn_name_get(&p->pDesign->names, p->BlastName) );
    Signature = Sn_SignatureWord( Signature, (uint32_t)p->BlastMode );
    Signature = Sn_SignatureWord( Signature, p->Boundary.register_bits );
    Signature = Sn_SignatureWord( Signature, p->Boundary.occurrences.size );
    for ( i = 0; i < p->Boundary.occurrences.size; i++ )
    {
        const sn_blast_occurrence_t * pEntry = &sn_vec_at(sn_blast_occurrence_t, &p->Boundary.occurrences, i);
        Signature = Sn_SignatureWord( Signature, pEntry->module );
        Signature = Sn_SignatureWord( Signature, pEntry->parent_occurrence );
        Signature = Sn_SignatureWord( Signature, pEntry->parent_inst );
    }
    Signature = Sn_SignatureWord( Signature, p->Boundary.primitives.size );
    for ( i = 0; i < p->Boundary.primitives.size; i++ )
    {
        const sn_blast_primitive_t * pEntry = &sn_vec_at(sn_blast_primitive_t, &p->Boundary.primitives, i);
        Signature = Sn_SignatureWord( Signature, pEntry->occurrence );
        Signature = Sn_SignatureWord( Signature, pEntry->inst );
        Signature = Sn_SignatureWord( Signature, pEntry->module );
        Signature = Sn_SignatureWord( Signature, pEntry->ci_begin );
        Signature = Sn_SignatureWord( Signature, pEntry->output_count );
        Signature = Sn_SignatureWord( Signature, pEntry->ci_count );
        Signature = Sn_SignatureWord( Signature, pEntry->co_begin );
        Signature = Sn_SignatureWord( Signature, pEntry->co_count );
    }
    Signature = Sn_SignatureWord( Signature, p->Boundary.registers.size );
    for ( i = 0; i < p->Boundary.registers.size; i++ )
    {
        const sn_blast_register_t * pEntry = &sn_vec_at(sn_blast_register_t, &p->Boundary.registers, i);
        Signature = Sn_SignatureWord( Signature, pEntry->occurrence );
        Signature = Sn_SignatureWord( Signature, pEntry->reg_out );
        Signature = Sn_SignatureWord( Signature, pEntry->ci_begin );
        Signature = Sn_SignatureWord( Signature, pEntry->co_begin );
        Signature = Sn_SignatureWord( Signature, pEntry->width );
        for ( Slot = 0; Slot < SN_REG_FANIN_COUNT; Slot++ )
            Signature = Sn_SignatureWord( Signature, pEntry->control_co_begin[Slot] );
    }
    Signature = Sn_SignatureWord( Signature, p->Boundary.loops.size );
    for ( i = 0; i < p->Boundary.loops.size; i++ )
    {
        const sn_blast_loop_t * pEntry = &sn_vec_at(sn_blast_loop_t, &p->Boundary.loops, i);
        Signature = Sn_SignatureWord( Signature, pEntry->occurrence );
        Signature = Sn_SignatureWord( Signature, pEntry->loop_out );
        Signature = Sn_SignatureWord( Signature, pEntry->co_begin );
        Signature = Sn_SignatureWord( Signature, pEntry->width );
    }
    Signature = Sn_SignatureWord( Signature, p->Boundary.cis.size );
    for ( i = 0; i < p->Boundary.cis.size; i++ )
        Signature = Sn_BoundaryBitSignature(
            Signature, &sn_vec_at(sn_blast_boundary_bit_t, &p->Boundary.cis, i) );
    Signature = Sn_SignatureWord( Signature, p->Boundary.cos.size );
    for ( i = 0; i < p->Boundary.cos.size; i++ )
        Signature = Sn_BoundaryBitSignature(
            Signature, &sn_vec_at(sn_blast_boundary_bit_t, &p->Boundary.cos, i) );
    return Signature;
}

// Boundary names contain the retained signal name, bit index, and a unique interface index. ABC's normal GIA
// synthesis commands preserve these names. Hashing their ordered vectors detects interface permutations and also
// rejects a command that discarded the identity needed to prove that the boundary order is unchanged.
static ABC_UINT64_T Sn_GiaInterfaceSignature( Gia_Man_t * pGia )
{
    ABC_UINT64_T Signature = ABC_CONST(0xcbf29ce484222325);
    char * pName;
    int i;
    Signature = Sn_SignatureWord( Signature, Gia_ManCiNum(pGia) );
    Signature = Sn_SignatureWord( Signature, Gia_ManCoNum(pGia) );
    Signature = Sn_SignatureWord( Signature, pGia->vNamesIn ? (ABC_UINT64_T)Vec_PtrSize(pGia->vNamesIn) : ~(ABC_UINT64_T)0 );
    if ( pGia->vNamesIn )
        Vec_PtrForEachEntry( char *, pGia->vNamesIn, pName, i )
            Signature = Sn_SignatureString( Signature, pName );
    Signature = Sn_SignatureWord( Signature, pGia->vNamesOut ? (ABC_UINT64_T)Vec_PtrSize(pGia->vNamesOut) : ~(ABC_UINT64_T)0 );
    if ( pGia->vNamesOut )
        Vec_PtrForEachEntry( char *, pGia->vNamesOut, pName, i )
            Signature = Sn_SignatureString( Signature, pName );
    return Signature;
}

static ABC_UINT64_T Sn_NtkInterfaceSignature( Abc_Ntk_t * pNtk )
{
    ABC_UINT64_T Signature = ABC_CONST(0xcbf29ce484222325);
    Abc_Obj_t * pObj;
    int i;
    Signature = Sn_SignatureWord(Signature, Abc_NtkCiNum(pNtk));
    Signature = Sn_SignatureWord(Signature, Abc_NtkCoNum(pNtk));
    Signature = Sn_SignatureWord(Signature, Abc_NtkCiNum(pNtk));
    Abc_NtkForEachCi(pNtk, pObj, i)
        Signature = Sn_SignatureString(Signature, Abc_ObjName(pObj));
    Signature = Sn_SignatureWord(Signature, Abc_NtkCoNum(pNtk));
    Abc_NtkForEachCo(pNtk, pObj, i)
        Signature = Sn_SignatureString(Signature, Abc_ObjName(pObj));
    return Signature;
}

// ABC copies pSpec through &put and the main-space mappers. It is provenance
// for this generated network, not a file to read. The token distinguishes a
// stale network even when a later extraction has exactly the same port names.
static void Sn_StampExtraction( Sn_Man_t * p, Gia_Man_t * pGia )
{
    static ABC_UINT64_T NextToken = 0;
    char Token[80];
    p->BlastToken = ++NextToken;
    snprintf(Token, sizeof(Token), "sn-extraction-%llu", (unsigned long long)p->BlastToken);
    ABC_FREE(pGia->pSpec);
    pGia->pSpec = Abc_UtilStrsav(Token);
}

// Canonical boundary names (see sn_blast_boundary_bit_name). Duplicate names receive a "#<n>" suffix so that every
// CI/CO name is unique; the counts of non-canonical and suffixed names are returned for reporting.
static void Sn_CommandGiaSetNames( Gia_Man_t * pGia, const Sn_Man_t * p, int fOmitLoops,
                                   int * pNonCanonical, int * pDuplicates )
{
    Sn_GiaSetNames(pGia, p->pDesign, p->BlastModule, &p->Boundary, fOmitLoops, pNonCanonical, pDuplicates);
}

static int Sn_CommandClockBlast( Abc_Frame_t * pAbc, Sn_Man_t * p, sn_module_id_t Top,
                                 int fTransition, int fZero, int fMacros, int fNamedStates,
                                 int fStateActions, int ResetMode, int fVerbose, const char * pConstraints )
{
    const sn_module_t * pTop = sn_design_get_module_const(p->pDesign, Top);
    sn_clock_options_t Options;
    Vec_Int_t * pValues = Vec_IntAlloc(100);
    Gia_Man_t * pResult;
    const char * pReason;
    char * pText = pConstraints ? Abc_UtilStrsav((char *)pConstraints) : NULL, * pEntry = pText;
    memset(&Options, 0, sizeof(Options));
    for ( size_t i = 0; i < pTop->type_objects[SN_PI].size; ++i )
    {
        sn_obj_id_t Obj = sn_vec_at(sn_obj_id_t, &pTop->type_objects[SN_PI], i);
        for ( uint32_t b = 0; b < sn_obj_width(pTop, Obj); ++b ) Vec_IntPush(pValues, -1);
    }
    while ( pEntry )
    {
        char * pNext = strchr(pEntry, ','), * pEqual;
        int Bit = 0, Found = 0;
        if ( pNext ) *pNext++ = 0;
        pEqual = strrchr(pEntry, '=');
        if ( !pEqual || (strcmp(pEqual + 1, "0") && strcmp(pEqual + 1, "1")) )
            goto bad_constraint;
        *pEqual++ = 0;
        for ( size_t i = 0; i < pTop->type_objects[SN_PI].size; ++i )
        {
            sn_obj_id_t Obj = sn_vec_at(sn_obj_id_t, &pTop->type_objects[SN_PI], i);
            if ( sn_obj_width(pTop, Obj) == 1 && sn_obj_name_id(pTop, Obj) != SN_INVALID_ID &&
                 !strcmp(sn_obj_name(pTop, Obj), pEntry) )
            {
                if ( Vec_IntEntry(pValues, Bit) >= 0 ) goto bad_constraint;
                Vec_IntWriteEntry(pValues, Bit, *pEqual - '0');
                Found = 1;
            }
            Bit += sn_obj_width(pTop, Obj);
        }
        if ( !Found ) goto bad_constraint;
        pEntry = pNext;
    }
    Options.transition = fTransition;
    Options.assume_zero = fZero;
    Options.allow_macros = fMacros;
    Options.named_states = fNamedStates || fStateActions;
    Options.state_actions = fStateActions;
    Options.reset_mode = (unsigned)ResetMode;
    Options.verbose = fVerbose;
    Options.pi_values = Vec_IntArray(pValues);
    Options.pi_count = Vec_IntSize(pValues);
    pResult = sn_design_clock_abstract(p->pDesign, Top, Options, pAbc->Out, &pReason);
    ABC_FREE(pText);
    Vec_IntFree(pValues);
    if ( !pResult ) return 1;
    pResult->pName = Abc_UtilStrsav((char *)sn_name_get(&p->pDesign->names, pTop->name));
    Abc_FrameUpdateGia(pAbc, pResult);
    p->fBlasted = 0; // analysis is never a combinational reinsertion boundary
    p->fLastBlast = 0;
    p->pLastAnalysis = ResetMode == 1 ? "reset-action signature" : ResetMode == 2 ? "reset-asserted signature" :
        fStateActions ? "state-action signature" : "clock abstraction";
    return 0;
bad_constraint:
    Abc_Print(-1, "Invalid -R constraint: use distinct scalar top inputs, name=0,name=1; vector ports and bit selections are not supported.\n");
    ABC_FREE(pText);
    Vec_IntFree(pValues);
    return 1;
}

void Sn_ForgetGiaDescriptor( Abc_Frame_t * pAbc )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc);
    if (p) Vec_IntFreeP(&p->vCecDescriptor);
}

const Vec_Int_t * Sn_CurrentGiaDescriptor( Abc_Frame_t * pAbc, Gia_Man_t * pGia )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc);
    if ( !p || !pGia || pGia != Abc_FrameReadGia(pAbc) || !p->vCecDescriptor ||
         Gia_ManCiNum(pGia) != p->CecCiCount || Gia_ManCoNum(pGia) != p->CecCoCount ||
         Gia_ManRegNum(pGia) != p->CecRegCount )
        return NULL;
    return p->vCecDescriptor;
}

static int Sn_CommandBlastCuts( Abc_Frame_t * pAbc, const char * pTopName, const Sn_GiaOptions_t * pOptions )
{
    Vec_Int_t * vDescriptor = Vec_IntAlloc(16);
    Gia_Man_t * pGia = NULL;
    Sn_Man_t * p;
    sn_module_id_t Top;
    int Status = 1;
    if (!Sn_CommandCheckDesign(pAbc)) goto done;
    p = Sn_AbcGetMan(pAbc);
    Top = pTopName ? sn_design_find_module(p->pDesign, pTopName) : p->Top;
    if (Top == SN_INVALID_ID) { Abc_Print(-1, "Unknown SN top module.\n"); goto done; }
    pGia = Sn_DesignExtractGia(p->pDesign, Top, pOptions, vDescriptor, Abc_FrameReadErr(pAbc));
    if (!pGia) goto done;
    Abc_FrameUpdateGia(pAbc, pGia);
    p->vCecDescriptor = vDescriptor;
    vDescriptor = NULL;
    p->CecCiCount = Gia_ManCiNum(pGia);
    p->CecCoCount = Gia_ManCoNum(pGia);
    p->CecRegCount = Gia_ManRegNum(pGia);
    p->fBlasted = 0; // Verification cuts do not support reinsertion.
    p->fLastBlast = 0;
    p->pLastAnalysis = "positional verification extraction";
    Status = 0;
done:
    Vec_IntFreeP(&vDescriptor);
    return Status;
}

/**Function*************************************************************

  Synopsis    [Extracts an AIG using ordinary or context-aware bit-blasting.]

***********************************************************************/
static int Sn_CommandBlast( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    int fContext = !strcmp(argv[0], "@blast2");
    sn_blast2_stats_t Report;
    Sn_Man_t * p;
    Gia_Man_t * pGia;
    Sn_GiaResult_t Result;
    Sn_GiaProfile_t Profile;
    sn_profile_t Timer, * monitor;
    const char * profileName;
    sn_blast_boundary_t Boundary;
    abctime clkNames;
    sn_blast_options_t Options = sn_blast_default_options();
    sn_blast_hier_stats_t Stats;
    Sn_GiaOptions_t Cuts;
    int fVerification = 0;
    memset(&Stats, 0, sizeof(Stats));
    memset(&Cuts, 0, sizeof(Cuts));
    Cuts.Blast = sn_blast_default_options();
    Cuts.vModules = Vec_PtrAlloc(4);
    Cuts.vInstances = Vec_PtrAlloc(4);
    char * pModuleName = NULL, * pConstraints = NULL;
    sn_module_id_t BlastModule;
    int c, fVerbose = 0, nNonCanonical = 0, nDuplicates = 0, fAbstract = 0, fStateActions = 0, fZero = 0, fMacros = 0, fNamedStates = 0, fOrdinaryOptions = 0;
    int ResetMode = 0, fReuse = 0;
    // Header-level blast diagnostics go to stderr. Finish buffered @ps output
    // before any such diagnostic so redirected logs do not interleave mid-line.
    fflush( pAbc->Out );
    if ( pAbc->Out != stdout )
        fflush( stdout );
    Options.mode = SN_BLAST_SEQ;
    Extra_UtilGetoptReset();
    // Keep -V and -N as aliases for scripts written before -e and -i.
    while ( (c = Extra_UtilGetopt(argc, argv, fContext ? "Mctpfsvh" : "MABIREVNaeiqzuctdbrpfngsvh")) != EOF )
    {
        if ( strchr("cdbrpfn", c) ) fOrdinaryOptions = 1;
        switch ( c )
        {
        case 's':
            if ( fContext ) Options.field_rom = !Options.field_rom;
            else Options.structural_reuse = !Options.structural_reuse;
            break;
        case 'e': case 'V': fVerification = 1; break;
        case 'A':
        case 'B':
        case 'I':
            if (globalUtilOptind >= argc) goto usage;
            fVerification = 1;
            if (c == 'B') Vec_PtrPush(Cuts.vModules, argv[globalUtilOptind]);
            else if (c == 'I') Vec_PtrPush(Cuts.vInstances, argv[globalUtilOptind]);
            else if (!strcmp(argv[globalUtilOptind], "mem")) Cuts.fMemory = 1;
            else if (!strcmp(argv[globalUtilOptind], "mul")) Cuts.fMultiply = 1;
            else goto usage;
            ++globalUtilOptind;
            break;
        case 'a': fAbstract = 1; break;
        case 'q': fStateActions = 1; break;
        case 'E':
            if ( globalUtilOptind >= argc || ResetMode ) goto usage;
            if ( !strcmp(argv[globalUtilOptind], "reset") ) ResetMode = 1;
            else if ( !strcmp(argv[globalUtilOptind], "asserted") ) ResetMode = 2;
            else goto usage;
            ++globalUtilOptind;
            break;
        case 'z': fZero = 1; break;
        case 'u': fMacros = 1; break;
        case 'i': case 'N': fNamedStates = 1; break;
        case 'R':
            if ( globalUtilOptind >= argc || pConstraints ) goto usage;
            pConstraints = argv[globalUtilOptind++];
            break;
        case 'M':
            if ( fContext && pModuleName )
                goto usage;
            if ( globalUtilOptind >= argc || (fContext && argv[globalUtilOptind][0] == '-') )
            {
                Abc_Print( -1, "Command line switch \"-M\" should be followed by a module name.\n" );
                goto usage;
            }
            pModuleName = argv[globalUtilOptind++];
            break;
        case 'c':
            if ( fContext && Options.mode == SN_BLAST_TRANSITION )
                goto usage;
            Options.mode = SN_BLAST_COMB;
            break;
        case 't':
            if ( fContext && Options.mode == SN_BLAST_COMB )
                goto usage;
            Options.mode = SN_BLAST_TRANSITION;
            break;
        case 'b':
            Options.mul_mode = Options.mul_mode == SN_BLAST_MUL_BOOTH ? SN_BLAST_MUL_BAUGH_WOOLEY :
                                                                       SN_BLAST_MUL_BOOTH;
            break;
        case 'd':
            Options.delay_comparators ^= 1;
            break;
        case 'r':
            Options.ripple_adders ^= 1;
            break;
        case 'p':
            Options.abstract_memory_primitives = false;
            Options.abstract_multipliers = false;
            Options.abstract_carries = false;
            break;
        case 'f':
            Options.opaque_sequential_gates = true;
            Options.opaque_multistate_gates = true;
            break;
        case 'n':
            Options.simple_aig = !Options.simple_aig;
            break;
        case 'g':
            fReuse ^= 1;
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if (Options.structural_reuse && !fReuse) goto usage;
    if (fReuse && (fVerification || fAbstract || fStateActions || Options.simple_aig))
    {
        Abc_Print( -1, "@blast -g cannot be combined with %s.\n", Options.simple_aig ? "-n" :
                   fAbstract ? "-a" : fStateActions ? "-q" : "verification extraction (-e, -A, -B or -I)" );
        goto usage;
    }
    if (fVerification)
    {
        if (fOrdinaryOptions || fAbstract || fStateActions || ResetMode || fZero || fMacros || fNamedStates ||
            pConstraints || Options.mode != SN_BLAST_SEQ) goto usage;
        int Status = Sn_CommandBlastCuts(pAbc, pModuleName, &Cuts);
        Vec_PtrFree(Cuts.vModules);
        Vec_PtrFree(Cuts.vInstances);
        return Status;
    }
    Vec_PtrFreeP(&Cuts.vModules);
    Vec_PtrFreeP(&Cuts.vInstances);
    if ( ((fAbstract || fStateActions) && fOrdinaryOptions) || (fAbstract && fStateActions) ||
         (fStateActions && (fZero || Options.mode == SN_BLAST_TRANSITION)) ||
         (ResetMode && (!fStateActions || fMacros || (ResetMode == 1 && pConstraints) ||
                       (ResetMode == 2 && !pConstraints))) ||
         (!(fAbstract || fStateActions) && (fZero || fMacros || fNamedStates || pConstraints)) )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    BlastModule = pModuleName ? sn_design_find_module( p->pDesign, pModuleName ) : p->Top;
    if ( BlastModule == SN_INVALID_ID )
    {
        Abc_Print( -1, "Cannot find module \"%s\" in the current SN design.\n", pModuleName );
        return 1;
    }
    if ( sn_module_is_blackbox(sn_design_get_module_const(p->pDesign, BlastModule)) )
    {
        Abc_Print( -1, "Cannot %s: selected module \"%s\" is an opaque black box; "
                       "blast its enclosing design to expose the black-box boundary.\n",
                   argv[0], sn_name_get(&p->pDesign->names,
                               sn_design_get_module_const(p->pDesign, BlastModule)->name) );
        return 1;
    }
    if ( fAbstract || fStateActions )
        return Sn_CommandClockBlast(pAbc, p, BlastModule, fStateActions || Options.mode == SN_BLAST_TRANSITION,
                                   fZero, fMacros, fNamedStates, fStateActions, ResetMode, fVerbose, pConstraints);
    sn_blast_boundary_init(&Boundary);
    monitor = Sn_ProfileStart(&Timer,pAbc,fContext ? "@blast2" : "@blast",fVerbose);
    fVerbose = monitor != NULL;
    profileName = monitor && monitor->compact ? (fContext ? "[snprofile] @blast2" : "[snprofile] @blast") : argv[0];
    if ( monitor )
    {
        Sn_GiaProfileStart( &Options, &Profile );
        Profile.monitor = monitor;
    }
    pGia = fContext ? Sn_DesignToGia2(p->pDesign, BlastModule, &Options, &Boundary, &Result, &Report)
                    : fReuse ? Sn_DesignToGiaCached(p->pDesign, BlastModule, &Options, &Boundary, &Result)
                    : Sn_DesignToGia(p->pDesign, BlastModule, &Options, &Boundary, &Result);
    if ( fVerbose ) Sn_GiaProfileStop( &Options );
    if ( pGia == NULL )
    {
        sn_blast_boundary_destroy(&Boundary);
        return 1;
    }
    sn_blast_boundary_destroy(&p->Boundary);
    p->Boundary = Boundary;
    Stats = Result.Stats;
    Gia_ManStopP(&pAbc->pGiaMiniAig);
    Vec_IntFreeP(&pAbc->vCopyMiniAig);
    Abc_FrameUpdateGia(pAbc, pGia);
    p->BlastModule = BlastModule;
    p->BlastName = sn_design_get_module_const( p->pDesign, BlastModule )->name;
    p->fBlasted = 1;
    p->BlastMode = Options.mode;
    p->fLastBlast = 1;
    p->pLastAnalysis = NULL;
    p->LastBlastModule = p->BlastModule;
    p->LastBlastName = p->BlastName;
    p->LastBlastRevision = p->Revision;
    p->BlastBoundarySignature = Sn_BoundarySignature( p );
    clkNames = Abc_Clock();
    Sn_CommandGiaSetNames( Abc_FrameReadGia(pAbc), p, 0, &nNonCanonical, &nDuplicates );
    p->BlastInterfaceSignature = Sn_GiaInterfaceSignature( Abc_FrameReadGia(pAbc) );
    p->BlastGenlibSignature = Sn_GenlibSignature( (Mio_Library_t *)Abc_FrameReadLibGen() );
    Sn_StampExtraction(p, Abc_FrameReadGia(pAbc));
    clkNames = Abc_Clock() - clkNames;
    if ( fVerbose )
    {
        Abc_Print( 1, "Blasted SN design: PI bits = %llu  PO bits = %llu  flop bits = %llu  "
                       "memories = %llu  multipliers = %llu.\n",
                   (unsigned long long)Stats.primary_input_bits, (unsigned long long)Stats.primary_output_bits,
                   (unsigned long long)Stats.flop_bits, (unsigned long long)Stats.memory_count,
                   (unsigned long long)Stats.multiplier_count );
        if ( fContext )
            Abc_Print( 1, "@blast2: %llu operators, %llu trials, %llu alternatives selected. GIA levels %d -> %d.\n",
                       (unsigned long long)Report.operators, (unsigned long long)Report.trials,
                       (unsigned long long)Report.changes, Report.reference_depth, Report.final_depth );
        Abc_Print( 1, "%s phases: %s = %.3f s (%llu ANDs)  %s = %.3f s (%d ANDs)  names = %.3f s.\n",
                   profileName, Options.simple_aig ? "MiniAIG" : "GIA build",
                   (double)Result.BlastTime / CLOCKS_PER_SEC, (unsigned long long)Result.MiniAnds,
                   Options.simple_aig ? "GIA import" : "cleanup",
                   (double)Result.ImportTime / CLOCKS_PER_SEC, Gia_ManAndNum(Abc_FrameReadGia(pAbc)),
                   (double)clkNames / CLOCKS_PER_SEC );
        if ( fContext )
            fprintf( pAbc->Out, "%s reference = %.6f s (included in build, excluded from selection profile).\n",
                     profileName, Report.reference_ns * 1e-9 );
        else if ( !Options.simple_aig )
            fprintf( pAbc->Out, "%s hash   %llu lookups, %llu hits, %llu new ANDs.\n",
                     profileName, (unsigned long long)(Profile.HashHits + Profile.HashMisses),
                     (unsigned long long)Profile.HashHits, (unsigned long long)Profile.HashMisses );
        if ( fReuse )
            fprintf( pAbc->Out, "%s cache  %u reachable definitions, %u cached GIAs, %llu instances, "
                     "%llu replays, %llu identical bindings, %u constant-specialized GIAs. Operator profile covers the final GIA only.\n",
                     profileName, Result.Definitions, Result.Templates, (unsigned long long)Result.Instances,
                     (unsigned long long)Result.Replays, (unsigned long long)Result.Matches, Result.Specializations );
        Sn_BlastPrintProfile( pAbc->Out, profileName, &Profile );
        if ( nNonCanonical || nDuplicates )
            Abc_Print( 1, "%s names: %d boundary bit(s) have non-canonical names and %d received a #n suffix; "
                          "name-based matching of these bits across @put is unreliable.\n",
                       argv[0], nNonCanonical, nDuplicates );
    }
    return 0;

usage:
    Vec_PtrFreeP(&Cuts.vModules);
    Vec_PtrFreeP(&Cuts.vInstances);
    if ( fContext )
    {
        Abc_Print( -2, "usage: @blast2 [-M <str>] [-c | -t] [-pfsvh]\n" );
        Abc_Print( -2, "\t           selects AIG structures per operator using arrival times and slack\n" );
        Abc_Print( -2, "\t-M <str> : select the module for extraction and @put [default = top]\n" );
        Abc_Print( -2, "\t-c       : use a combinational boundary [default = sequential]\n" );
        Abc_Print( -2, "\t-t       : derive the sampled transition relation with free state inputs\n" );
        Abc_Print( -2, "\t-p       : expand recognized primitive instances\n" );
        Abc_Print( -2, "\t-f       : cut Liberty FFs, multi-state cells, state tables and cells missing output functions\n" );
        Abc_Print( -2, "\t-s       : toggle GF(256) trials for 8x8 ROMs (may increase depth) [default = no]\n" );
        Abc_Print( -2, "\t-v       : report trials, depth, operator ANDs and runtime [default = no]\n" );
        Abc_Print( -2, "\t-h       : print the command usage\n" );
        return 1;
    }
    Abc_Print( -2, "usage: @blast [-M module] [-ctdbrpfngsaeqiuzvh] [-R pin=0,pin=1] [-E reset|asserted]\n" );
    Abc_Print( -2, "\t         derives a flat AIG directly from the hierarchical SN design\n" );
    Abc_Print( -2, "       ordinary extraction: @blast [-M module] [-ctdbrpfv] [-n | -g [-s]]\n" );
    Abc_Print( -2, "       positional CEC: @blast [-M module] [-e] [-B module]... [-I top/path]... [-A mem|mul]...\n" );
    Abc_Print( -2, "\t-e      : verification extraction, retaining raw state polarity; implied by -A/-B/-I\n" );
    Abc_Print( -2, "       @blast -a [-M module] [-t | -z] [-uiv] [-R pin=0,pin=1]\n" );
    Abc_Print( -2, "       @blast -q [-M module] [-uv] [-R pin=0,pin=1]\n" );
    Abc_Print( -2, "       @blast -q -E reset | @blast -q -E asserted -R reset_n=0\n" );
    Abc_Print( -2, "\t-q      : named state-action/trigger proof signature, including plain latches;\n" );
    Abc_Print( -2, "\t          combinational only, not a time-step model; never eligible for @put\n" );
    Abc_Print( -2, "\t-E mode : complementary reset-action or asserted-reset proof view (with -q)\n" );
    Abc_Print( -2, "\t          one shared primary reset; asserted requires its single active -R constraint\n" );
    Abc_Print( -2, "\t-i      : pair states by instance/register identity (with -a)\n" );
    Abc_Print( -2, "\t-u      : allow named opaque macro cuts (with -a or -q); model is explicitly conditional\n" );
    Abc_Print( -2, "\t-a      : checked closed single-clock analysis; refuses unsupported cuts/domains\n" );
    Abc_Print( -2, "\t-z      : explicitly assume zero for unspecified state (analysis only, with -a)\n" );
    Abc_Print( -2, "\t-R list : constrain scalar inputs constantly; async controls inactive unless -E asserted\n" );
    Abc_Print( -2, "\t          vector ports and bit selections are not supported\n" );
    Abc_Print( -2, "\t          unlike &sec -R, these constraints are permanent, not a startup reset\n" );
    Abc_Print( -2, "\t-M name : select the module replaced by a later @put [default = current top]\n" );
    Abc_Print( -2, "\t-c      : use combinational AIG mode\n" );
    Abc_Print( -2, "\t-t      : ordinary mode: sampled transition relation; with -a: checked free-state relation\n" );
    Abc_Print( -2, "\t-b      : toggle arrival-driven Booth multiplier blasting [default = Baugh-Wooley]\n" );
    Abc_Print( -2, "\t-d      : toggle delay-oriented comparator blasting [default = enabled]\n" );
    Abc_Print( -2, "\t-r      : toggle ripple-carry adders [default = Brent-Kung; profile-driven for multipliers]\n" );
    Abc_Print( -2, "\t-p      : expand mapped memory, DSP, and carry primitives for verification\n" );
    Abc_Print( -2, "\t-f      : cut Liberty FFs, multi-state cells, state tables and cells missing output functions\n" );
    Abc_Print( -2, "\t-n      : toggle building an AIG without structural hashing or constant propagation [default = no]\n" );
    Abc_Print( -2, "\t-s      : with -g, toggle reuse across structurally identical leaf definitions [default = no]\n" );
    Abc_Print( -2, "\t-g      : toggle bottom-up GIA reuse for repeated module definitions [default = no]\n" );
    Abc_Print( -2, "\t-v      : print operator ANDs and runtime in ordinary mode, per-bit identity/phase in analysis modes\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

typedef struct Sn_MioBindings_t_
{
    sn_mio_binding_t * pEntries;
    unsigned Count;
} Sn_MioBindings_t;

static void Sn_MioBindingsFree( Sn_MioBindings_t * p )
{
    if ( !p )
        return;
    for ( unsigned i = 0; i < p->Count; ++i )
        sn_mio_binding_destroy( &p->pEntries[i] );
    ABC_FREE( p->pEntries );
    ABC_FREE( p );
}

static Sn_MioBindings_t * Sn_MioBindingsStart( sn_library_t * pLibrary, Mio_Library_t * pMio, int fNewLibrary )
{
    Sn_MioBindings_t * p = ABC_CALLOC( Sn_MioBindings_t, 1 );
    Mio_Gate_t * pGate;
    int Index = 0;
    if ( !p || !pMio || !sn_library_compile(pLibrary) )
    {
        ABC_FREE( p );
        return NULL;
    }
    p->Count = (unsigned)Mio_LibraryReadGateNum(pMio);
    p->pEntries = ABC_CALLOC( sn_mio_binding_t, p->Count );
    if ( !p->pEntries )
    {
        ABC_FREE( p );
        return NULL;
    }
    // Validate initial cell IDs at import. Mapping renumbers roots and assigns
    // -1 to the remaining gates. Save bindings in library traversal order for
    // sn_ntk_gates_init(), which indexes them by gate pointer before mapping.
    Mio_LibraryForEachGate( pMio, pGate )
    {
        int Id = fNewLibrary ? Mio_GateReadCell(pGate) : Index++;
        if ( Id < 0 || (unsigned)Id >= p->Count || p->pEntries[Id].kind != SN_MIO_UNBOUND ||
             !sn_mio_bind_gate(pLibrary, pGate, &p->pEntries[Id]) )
        {
            Abc_Print( -1, "Cannot bind cell %s: %s.\n", Mio_GateReadName(pGate),
                       Id >= 0 && (unsigned)Id < p->Count && p->pEntries[Id].reason ?
                       p->pEntries[Id].reason : "invalid or duplicate Mio cell ID" );
            Sn_MioBindingsFree( p );
            return NULL;
        }
    }
    return p;
}

/**Function*************************************************************

  Synopsis    [Finds an existing SN model by the identity of its Liberty text.]

  Description [Slots hold stable model IDs across bundle growth. The SCL
  reader still processes the verified original timing source.]

***********************************************************************/
static size_t Sn_LibModelSlot( const sn_library_t * pBundle, const uint32_t * pIndex, size_t nBins,
                              uint64_t Size, uint64_t Hash )
{
    size_t Slot = (size_t)Hash & (nBins - 1);
    while ( pIndex[Slot] != SN_LIB_NONE )
    {
        const sn_lib_t * pModel = pBundle->models[pIndex[Slot]];
        if ( pModel->source_hash == Hash && pModel->source_size == Size )
            break;
        Slot = (Slot + 1) & (nBins - 1);
    }
    return Slot;
}

// Snapshots contain only the selected targets, in command order. SN supplies
// every cell (including opaque and sequential ones), SCL supplies normalized
// timing for the mapping vocabulary. Check the entire stream before unpacking
// the internal SCL representation. The checksum detects accidental corruption.
#define SN_TARGET_MAGIC "SNTARGET"
#define SN_TARGET_VERSION 1

typedef struct Sn_TargetReader_t_
{
    sn_binary_reader_t Reader;
    uint64_t Hash, Signature;
} Sn_TargetReader_t;

/**Function*************************************************************

  Synopsis    [Rejects mixed snapshot lists and opens a standalone snapshot.]

***********************************************************************/
static int Sn_TargetOpen( Sn_TargetReader_t * p, char ** pFiles, int * pnFiles, int * pfMulti, int * pfMixed )
{
    char Magic[8];
    uint32_t Version, Count, Flags, Endian = 0;
    FILE * in = NULL;
    // Inspect the input paths before the header replaces the path count
    // with the embedded model count. No Liberty parsing is needed on misuse.
    for ( int i = 0; i < *pnFiles; ++i )
    {
        in = fopen(pFiles[i], "rb");
        if ( !in ) continue;
        if ( fread(Magic, 1, 8, in) == 8 && !memcmp(Magic, SN_TARGET_MAGIC, 8) )
        {
            if ( *pnFiles == 1 ) break;
            fclose(in);
            Abc_Print(-1, "@read_lib: snapshot %s must be used alone.\n", pFiles[i]);
            return -1;
        }
        fclose(in);
        in = NULL;
    }
    if ( !in ) return 0;
    p->Reader = sn_binary_reader_start(in);
    Version = sn_binary_read_u32(&p->Reader);
    sn_binary_read_bytes(&p->Reader, &Endian, 4);
    Count = sn_binary_read_u32(&p->Reader);
    Flags = sn_binary_read_u32(&p->Reader);
    p->Signature = sn_binary_read_u64(&p->Reader);
    if ( !p->Reader.valid || Version != SN_TARGET_VERSION || Endian != 1 ||
         !Count || Count > INT_MAX || Count > p->Reader.remaining / 32 || Flags > 3 ) return -1;
    if ( *pfMulti && !(Flags & 1) )
    {
        Abc_Print(-1, "@read_lib: -m requires a snapshot built with -m.\n");
        return -1;
    }
    *pnFiles = (int)Count;
    *pfMulti = Flags & 1;
    *pfMixed = Flags >> 1;
    p->Hash = Sn_SignatureWord(Sn_SignatureWord(p->Signature, Count), Flags);
    return 1;
}

/**Function*************************************************************

  Synopsis    [Decodes one size-delimited functional SN model.]

***********************************************************************/
static sn_lib_t * Sn_TargetReadModel( Sn_TargetReader_t * p, const char * pName )
{
    size_t Size = sn_binary_read_size(&p->Reader);
    sn_lib_t * pModel = NULL;
    uint8_t * pBytes;
    if ( !p->Reader.valid || !Size || Size > p->Reader.remaining ) return NULL;
    pBytes = ABC_ALLOC(uint8_t, Size);
    if ( pBytes && sn_binary_read_bytes(&p->Reader, pBytes, Size) )
    {
        p->Hash = Sn_SignatureWord(p->Hash, sn_liberty_hash_bytes(pBytes, Size));
        pModel = sn_lib_decode_binary(pBytes, Size, pName);
    }
    ABC_FREE(pBytes);
    return pModel;
}

/**Function*************************************************************

  Synopsis    [Checks the final timing section, format and file trailer.]

***********************************************************************/
static Vec_Str_t * Sn_TargetReadScl( Sn_TargetReader_t * p )
{
    size_t Size = sn_binary_read_size(&p->Reader);
    Vec_Str_t * v;
    uint64_t Hash;
    if ( !p->Reader.valid || Size < 16 || Size > INT_MAX || Size + 8 != p->Reader.remaining ) return NULL;
    v = Vec_StrAlloc((int)Size);
    v->nSize = (int)Size;
    if ( sn_binary_read_bytes(&p->Reader, Vec_StrArray(v), Size) )
    {
        Hash = Sn_SignatureWord(p->Hash, sn_liberty_hash_bytes(Vec_StrArray(v), Size));
        if ( sn_binary_read_u64(&p->Reader) == Hash && p->Reader.valid &&
             (unsigned char)Vec_StrEntry(v, 0) == ABC_SCL_CUR_VERSION ) return v;
    }
    Vec_StrFree(v);
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Saves an ordered mapping target without enclosing design data.]

***********************************************************************/
static int Sn_TargetWrite( Sn_Man_t * p, FILE * out )
{
    const sn_library_t * pLib = p->pDesign->library;
    sn_lib_binary_options_t Options = {true};
    sn_binary_writer_t Writer = sn_binary_writer_start(out);
    uint32_t Endian = 1, Count = (uint32_t)p->TargetModels.size;
    uint64_t Hash = Sn_SignatureWord(Sn_SignatureWord(p->TargetGenlibSignature, Count), p->TargetFlags);
    Vec_Str_t * v = p->vTargetScl;
    size_t nBins = 16;
    uint32_t * pIndex;
    // The SCL codec stores floats in native byte order.
    sn_binary_write_bytes(&Writer, SN_TARGET_MAGIC, 8);
    sn_binary_write_u32(&Writer, SN_TARGET_VERSION);
    sn_binary_write_bytes(&Writer, &Endian, 4);
    sn_binary_write_u32(&Writer, Count);
    sn_binary_write_u32(&Writer, p->TargetFlags);
    sn_binary_write_u64(&Writer, p->TargetGenlibSignature);
    while ( nBins / 2 < pLib->model_count ) nBins *= 2;
    pIndex = ABC_ALLOC(uint32_t, nBins);
    if ( !pIndex ) return 0;
    memset(pIndex, 0xff, nBins * sizeof(*pIndex));
    for ( uint32_t i = 0; i < pLib->model_count; ++i )
    {
        const sn_lib_t * m = pLib->models[i];
        pIndex[Sn_LibModelSlot(pLib, pIndex, nBins, m->source_size, m->source_hash)] = i;
    }
    for ( uint32_t i = 0; Writer.valid && i < Count; ++i )
    {
        Sn_TargetIdentity_t Id = sn_vec_at(Sn_TargetIdentity_t, &p->TargetModels, i);
        uint32_t k = pIndex[Sn_LibModelSlot(pLib, pIndex, nBins, Id.Size, Id.Hash)];
        uint8_t * pBytes = NULL;
        size_t Size = 0;
        if ( k == SN_LIB_NONE || !sn_lib_encode_binary(pLib->models[k], &Options, &pBytes, &Size) )
        {
            Writer.valid = false;
            break;
        }
        sn_binary_write_u64(&Writer, Size);
        sn_binary_write_bytes(&Writer, pBytes, Size);
        Hash = Sn_SignatureWord(Hash, sn_liberty_hash_bytes(pBytes, Size));
        ABC_FREE(pBytes);
    }
    ABC_FREE(pIndex);
    sn_binary_write_u64(&Writer, Vec_StrSize(v));
    sn_binary_write_bytes(&Writer, Vec_StrArray(v), Vec_StrSize(v));
    sn_binary_write_u64(&Writer, Sn_SignatureWord(Hash, sn_liberty_hash_bytes(Vec_StrArray(v), Vec_StrSize(v))));
    return Writer.valid;
}

/**Function*************************************************************

  Synopsis    [Writes the last successful @read_lib mapping target.]

***********************************************************************/
static int Sn_CommandWriteLib( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p = Sn_AbcGetMan(pAbc);
    FILE * out;
    int ok;
    if ( argc != 2 || argv[1][0] == '-' )
    {
        Abc_Print(-2, "usage: @write_lib [-h] <file>\n");
        Abc_Print(-2, "\twrites a self-contained binary target for mapping and @cec\n");
        Abc_Print(-2, "\t-h     : print the command usage\n");
        Abc_Print(-2, "\tfile   : new binary target file for @read_lib\n");
        return 1;
    }
    if ( !p || !p->vTargetScl || !p->pDesign->library || !p->TargetModels.size ||
         p->TargetGenlibSignature != Sn_GenlibSignature((Mio_Library_t *)Abc_FrameReadLibGen()) )
    {
        Abc_Print(-1, "@write_lib: load a mapping target with @read_lib first.\n");
        return 1;
    }
    out = fopen(argv[1], "wbx");
    if ( !out )
    {
        Abc_Print(-1, "@write_lib: cannot create %s (use a new file).\n", argv[1]);
        return 1;
    }
    ok = Sn_TargetWrite(p, out);
    if ( fclose(out) || !ok )
    {
        remove(argv[1]);
        Abc_Print(-1, "@write_lib: failed to save all selected models and timing.\n");
        return 1;
    }
    Abc_Print(1, "Wrote %zu target models and SCL timing to %s.\n", p->TargetModels.size, argv[1]);
    return 0;
}

/**Function*************************************************************

  Synopsis    [Prepares, validates and installs a mapping target atomically.]

***********************************************************************/
static int Sn_ReadLibPaths( Abc_Frame_t * pAbc, int nFiles, char ** pFiles, int fMulti, sn_profile_t * monitor )
{
    extern Vec_Str_t * Abc_SclProduceGenlibStrSimple( SC_Lib * p );
    Sn_Man_t * p;
    sn_lib_t * pModel = NULL;
    sn_library_t * pBundle = NULL, * pAddition = NULL;
    SC_LibMerge Merge = {NULL, 0, 0};
    Sn_TargetReader_t Target;
    Vec_Str_t * vScl = NULL;
    int fSnapshot = 0, fUndoCompile = 0;
    SC_Lib * pScl = NULL;
    Mio_Library_t * pMio = NULL;
    Amap_Lib_t * pAmap = NULL;
    Sn_MioBindings_t * pBindings = NULL;
    uint32_t * pTargets = NULL, * pIndex = NULL;
    size_t nBins = 16;
    uint8_t * pEligible = NULL;
    char ** pTextPaths = NULL;
    SC_DontUse DontUse = {0, NULL};
    int fMixedCorner = 0;
    const sn_lib_t * pFirstTarget = NULL;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan(pAbc);
    if ( !p->pDesign->library )
        for ( size_t i = 0; i < p->pDesign->modules.size; ++i )
            if ( sn_design_get_module_const(p->pDesign, i)->type_objects[SN_GATE].size )
            {
                Abc_Print( -1, "Cannot @read_lib: regenerate legacy Mio-ID SN gates from their source.\n" );
                return 1;
            }
    if ( Abc_FrameReadNtk(pAbc) && Abc_NtkHasMapping(Abc_FrameReadNtk(pAbc)) )
    {
        Abc_Print( -1, "Cannot @read_lib: clear the mapped main network before replacing its library.\n" );
        return 1;
    }
    memset(&Target, 0, sizeof(Target));
    fSnapshot = Sn_TargetOpen(&Target, pFiles, &nFiles, &fMulti, &fMixedCorner);
    if ( fSnapshot < 0 ) goto failed;
    // Delay any private copy until we know whether new models are needed.
    if ( p->pDesign->library )
        pBundle = sn_library_retain(p->pDesign->library);
    while ( nBins / 2 < (size_t)nFiles + (pBundle ? pBundle->model_count : 0) )
    {
        if ( nBins > SIZE_MAX / sizeof(uint32_t) / 2 ) goto failed;
        nBins *= 2;
    }
    pIndex = ABC_ALLOC(uint32_t, nBins);
    pTargets = ABC_ALLOC(uint32_t, nFiles);
    pTextPaths = ABC_CALLOC(char *, nFiles);
    if ( !pIndex || !pTargets || !pTextPaths ) goto failed;
    memset(pIndex, 0xff, nBins * sizeof(*pIndex));
    for ( uint32_t i = 0; pBundle && i < pBundle->model_count; ++i )
    {
        const sn_lib_t * pKnown = pBundle->models[i];
        pIndex[Sn_LibModelSlot(pBundle, pIndex, nBins, pKnown->source_size, pKnown->source_hash)] = i;
    }
    for ( int Arg = 0; Arg < nFiles; ++Arg )
    {
        size_t Slot;
        sn_profile_progress(monitor,"load","files",Arg,nFiles);
        sn_profile_phase(monitor,"parse");
        const char * pFile = pFiles[fSnapshot ? 0 : Arg];
        int Binary = !fSnapshot && sn_lib_is_binary_file(pFile);
        if ( fSnapshot )
        {
            pModel = Sn_TargetReadModel(&Target, pFile);
            if ( !sn_lib_ok(pModel) ) goto failed;
            Slot = Sn_LibModelSlot(pBundle, pIndex, nBins, pModel->source_size, pModel->source_hash);
        }
        else if ( Binary )
        {
            pModel = sn_lib_load_binary(pFile);
            if ( !sn_lib_ok(pModel) )
            {
                Abc_Print(-1, "@read_lib: cannot load %s.\n", pFile);
                goto failed;
            }
            Slot = Sn_LibModelSlot(pBundle, pIndex, nBins, pModel->source_size, pModel->source_hash);
        }
        else
        {
            size_t Size;
            const char * pError;
            char * pText = sn_liberty_read_text(pFile, &Size, &pError);
            if ( !pText )
            {
                Abc_Print(-1, "@read_lib: cannot load %s.\n", pFile);
                goto failed;
            }
            uint64_t Hash = sn_liberty_hash_bytes(pText, Size);
            Slot = Sn_LibModelSlot(pBundle, pIndex, nBins, Size, Hash);
            if ( pIndex[Slot] != SN_LIB_NONE )
                free(pText);
            else
            {
                pModel = sn_lib_from_liberty(sn_liberty_parse_buffer(pFile, pText, Size, Hash));
                if ( !sn_lib_ok(pModel) )
                {
                    Abc_Print(-1, "@read_lib: cannot load %s.\n", pFile);
                    goto failed;
                }
            }
        }
        uint32_t Reuse = pIndex[Slot];
        // Binary SN models contain functions, not an ABC SCL representation.
        // Reuse the recorded source only after checking its entire byte identity;
        // a same-named corner or a changed file is never a timing substitute.
        const char * pTextPath = (Binary || fSnapshot) ? pModel->path : pFile;
        uint64_t TextSize = 0, TextHash = 0;
        if ( Binary && (!pTextPath || !sn_lib_source_identity(pTextPath, &TextSize, &TextHash) ||
                        TextSize != pModel->source_size || TextHash != pModel->source_hash) )
        {
            Abc_Print(-1, "Binary target %s needs its byte-identical Liberty source (%s); "
                          "recorded size/hash did not match an available file.\n",
                      pFile, pTextPath ? pTextPath : "no recorded path");
            goto failed;
        }
        pTextPaths[Arg] = sn_lib_copy_string(pTextPath ? pTextPath : pFile);
        if ( !pTextPaths[Arg] ) goto failed;
        sn_profile_phase(monitor,"bundle");
        if ( Binary && !(monitor && monitor->compact) )
            Abc_Print(1, "Binary target %s: verified source size/hash for SCL timing reuse from %s.\n",
                      pFile, pTextPath);
        if ( Reuse != SN_LIB_NONE )
        {
            sn_lib_destroy(pModel);
            pModel = NULL;
        }
        else
        {
            if ( pBundle && pBundle == p->pDesign->library )
            {
                sn_library_release(pBundle);
                pBundle = sn_library_clone_models(p->pDesign->library);
                if ( !pBundle ) goto failed;
            }
            Reuse = pBundle ? pBundle->model_count : 0;
            pAddition = sn_library_create(pModel);
            pModel = NULL; // create consumes the model on success or failure
            if ( !pAddition )
            {
                Abc_Print(-1, "@read_lib: cannot create an SN library from %s.\n", pFile);
                goto failed;
            }
            if ( !pBundle ) pBundle = pAddition;
            else if ( !sn_library_append(pBundle, pAddition) )
            {
                Abc_Print(-1, "@read_lib: cannot append %s to the library bundle (duplicate cell names across libraries?).\n", pFile);
                goto failed;
            }
            pAddition = NULL;
            pIndex[Slot] = Reuse;
        }
        pTargets[Arg] = Reuse;
    }
    sn_profile_progress(monitor,"load","files",nFiles,nFiles);
    sn_profile_phase(monitor,"compile");
    // Prepare all three ABC representations before changing any global handle.
    // This is the preparation part of Abc_SclInstallGenlib, split from its
    // non-transactional global installation so a failure cannot corrupt SN.
    if ( pBundle && pBundle == p->pDesign->library && !pBundle->compiled )
    {
        // With only this design and our temporary reference, compile the
        // existing models in place. A later failure drops just this cache.
        if ( pBundle->references == 2 )
            fUndoCompile = 1;
        else
        {
            sn_library_release(pBundle);
            pBundle = sn_library_clone_models(p->pDesign->library);
        }
    }
    if ( !sn_library_compile(pBundle) )
    {
        Abc_Print(-1, "@read_lib: SN library function compilation failed.\n");
        goto failed;
    }
    sn_profile_phase(monitor,"filter");
    // Keep unsupported cells in SN for preservation, but do not let the SCL
    // converter offer them as targets which the checked binder cannot consume.
    DontUse.dont_use_list = ABC_ALLOC(char *, pBundle->cell_count);
    if ( !DontUse.dont_use_list ) goto failed;
    for ( uint32_t Cell = 0; Cell < pBundle->cell_count; ++Cell )
        if ( pBundle->cells[Cell].output_count > 2 || pBundle->cells[Cell].input_count > 16 )
        {
            DontUse.dont_use_list[DontUse.size++] = (char *)sn_library_cell_name(pBundle, Cell);
            if ( !(monitor && monitor->compact) ) Abc_Print(1, "Excluded mapping target %s (%u inputs, %u outputs): checked binding supports at most 16 inputs and 2 outputs.\n",
                      sn_library_cell_name(pBundle, Cell), pBundle->cells[Cell].input_count, pBundle->cells[Cell].output_count);
        }
    if ( fSnapshot )
    {
        sn_profile_phase(monitor,"scl");
        vScl = Sn_TargetReadScl(&Target);
        if ( !vScl || !(pScl = Abc_SclReadFromStr(vScl)) ) goto failed;
        pScl->pFileName = Abc_UtilStrsav(pFiles[0]);
        goto prepare;
    }
    // Cell IDs concatenate models in order. Test each cell at most once,
    // and mark a model consumed the first time it appears in the target list.
    pEligible = ABC_CALLOC(uint8_t, pBundle->model_count);
    if ( !pEligible ) goto failed;
    for ( uint32_t i = 0, First = 0; i < pBundle->model_count; ++i )
    {
        const sn_lib_t * pTarget = pBundle->models[i];
        for ( uint32_t k = 0; k < pTarget->cells_count; ++k )
        {
            uint32_t Cell = First + k;
            if ( sn_expr_check(&pBundle->functions[Cell]) && !sn_expr_check(&pBundle->transitions[Cell]) &&
                 !pTarget->cells[k].dont_use && pBundle->cells[Cell].input_count <= 16 &&
                 pBundle->cells[Cell].output_count <= (fMulti ? 2u : 1u) )
            {
                pEligible[i] = 1;
                break;
            }
        }
        First += pTarget->cells_count;
    }
    for ( int Arg = 0; Arg < nFiles; ++Arg )
    {
        sn_profile_progress(monitor,"scl","files",Arg,nFiles);
        sn_profile_phase(monitor,"filter");
        uint32_t ModelId = pTargets[Arg];
        const sn_lib_t * pTarget = pBundle->models[ModelId];
        int Eligible = pEligible[ModelId];
        if ( Eligible == 2 ) continue;
        pEligible[ModelId] = 2;
        if ( !Eligible )
        {
            if ( !(monitor && monitor->compact) ) Abc_Print(1, "Target %s contributes interfaces only (no eligible combinational cells).\n", pFiles[Arg]);
            continue;
        }
        if ( pFirstTarget &&
             ((isfinite(pFirstTarget->nom_temperature) && isfinite(pTarget->nom_temperature) &&
               pFirstTarget->nom_temperature != pTarget->nom_temperature) ||
              (isfinite(pFirstTarget->nom_process) && isfinite(pTarget->nom_process) &&
               pFirstTarget->nom_process != pTarget->nom_process)) )
        {
            fMixedCorner = 1;
            Abc_Print(0, "Nominal corners differ: %s (temperature=%g, process=%g) and %s (temperature=%g, process=%g).\n",
                      pFirstTarget->path, pFirstTarget->nom_temperature, pFirstTarget->nom_process,
                      pTarget->path, pTarget->nom_temperature, pTarget->nom_process);
        }
        if ( !pFirstTarget ) pFirstTarget = pTarget;
        // SCL normalizes supported time/load units to ps/ff. Reject unknown
        // explicit declarations instead of allowing its fallback defaults.
        const char * pTimeUnit = sn_lib_name(pTarget, pTarget->time_unit);
        const char * pCapUnit = sn_lib_name(pTarget, pTarget->capacitive_load_unit_name);
        if ( (pTarget->time_unit != SN_LIB_NONE && strcmp(pTimeUnit, "1ns") && strcmp(pTimeUnit, "100ps") &&
              strcmp(pTimeUnit, "10ps") && strcmp(pTimeUnit, "1ps")) ||
             (pTarget->capacitive_load_unit_name != SN_LIB_NONE &&
              ((strcmp(pCapUnit, "pf") && strcmp(pCapUnit, "ff")) ||
               !isfinite(pTarget->capacitive_load_unit) || pTarget->capacitive_load_unit <= 0)) )
        {
            Abc_Print(-1, "Unsupported explicit Liberty time/load units in %s.\n", pFiles[Arg]);
            goto failed;
        }
        sn_profile_phase(monitor,"scl");
        SC_Lib * pNext = Abc_SclReadLiberty(pTextPaths[Arg], 0, 0, DontUse, !fMulti);
        if ( !pNext )
        {
            Abc_Print(-1, "@read_lib: SCL reader failed on %s.\n", pFiles[Arg]);
            goto failed;
        }
        if ( !pScl ) pScl = pNext;
        else
        {
            int fCollected;
            if ( pScl->unit_time != pNext->unit_time || pScl->unit_cap_fst != pNext->unit_cap_fst ||
                 pScl->unit_cap_snd != pNext->unit_cap_snd )
            {
                Abc_Print(-1, "Target library units differ; explicit normalization is required.\n");
                Abc_SclLibFree(pNext);
                goto failed;
            }
            if ( pScl->nom_voltage != pNext->nom_voltage )
            {
                fMixedCorner = 1;
                Abc_Print(0, "Nominal voltages differ: %s (%g V) and %s (%g V).\n",
                          pFirstTarget->path, pScl->nom_voltage, pTarget->path, pNext->nom_voltage);
            }
            sn_profile_phase(monitor,"merge");
            fCollected = Abc_SclMergeCollect(pScl, pNext, &Merge);
            Abc_SclLibFree(pNext);
            if ( !fCollected )
            {
                Abc_Print(-1, "@read_lib: cannot merge %s into the target library.\n", pFiles[Arg]);
                goto failed;
            }
        }
    }
    if ( Merge.vCells )
    {
        SC_Lib * pMerged;
        sn_profile_phase(monitor,"merge");
        pMerged = Abc_SclMergeFinish(pScl, &Merge);
        if ( !pMerged )
        {
            Abc_Print(-1, "@read_lib: cannot merge target libraries.\n");
            goto failed;
        }
        Abc_SclLibFree(pScl);
        pScl = pMerged;
    }
    sn_profile_progress(monitor,"scl","files",nFiles,nFiles);
prepare:
    sn_profile_phase(monitor,"genlib");
    if ( !pScl || Abc_SclLibClassNum(pScl) < 3 )
    {
        Abc_Print(-1, "@read_lib: the target library has too few cell classes (%d).\n", pScl ? Abc_SclLibClassNum(pScl) : 0);
        goto failed;
    }
    // The stock genlib text adapter uses 200-byte formatting buffers. Refuse
    // unrepresentable targets before entering it (including Release builds).
    {
        SC_Cell * pCell;
        SC_Pin * pPin;
        int i, k;
        SC_LibForEachCell(pScl, pCell, i)
        {
            if ( strlen(pCell->pName) >= 200 || !isfinite(pCell->area) ||
                 pCell->area < 0 || pCell->area > 1e100 )
                goto failed;
            SC_CellForEachPinIn(pCell, pPin, k)
                if ( strlen(pPin->pName) >= 200 )
                    goto failed;
        }
    }
    {
        Vec_Str_t * pText = Abc_SclProduceGenlibStrSimple(pScl);
        Vec_Str_t * pText2 = Vec_StrDup(pText);
        sn_profile_phase(monitor,"mio");
        pMio = Mio_LibraryRead(pFiles[0], Vec_StrArray(pText), NULL, 0, 0);
        sn_profile_phase(monitor,"amap");
        pAmap = Amap_LibReadAndPrepare(pFiles[0], Vec_StrArray(pText2), 0, 0);
        Vec_StrFree(pText);
        Vec_StrFree(pText2);
    }
    sn_profile_phase(monitor,"binding");
    if ( !pMio || !pAmap || !(pBindings = Sn_MioBindingsStart(pBundle, pMio, 1)) )
    {
        Abc_Print(-1, "@read_lib: genlib/binding preparation failed (mio=%d amap=%d).\n", pMio != NULL, pAmap != NULL);
        goto failed;
    }
    Sn_MioBindingsFree(pBindings);
    pBindings = NULL;
    if ( fSnapshot && Sn_GenlibSignature(pMio) != Target.Signature )
    {
        Abc_Print(-1, "@read_lib: incompatible target mapping signature.\n");
        goto failed;
    }
    if ( !vScl )
    {
        sn_profile_phase(monitor,"snapshot");
        vScl = Abc_SclWriteToStr(pScl);
    }
    sn_profile_phase(monitor,"install");
    if ( Abc_FrameReadLibSuper() )
        Map_SuperLibFree((Map_SuperLib_t *)Abc_FrameReadLibSuper());
    Abc_FrameSetLibSuper(NULL);
    Mio_LibraryDelete((Mio_Library_t *)Abc_FrameReadLibGen());
    Amap_LibFree((Amap_Lib_t *)Abc_FrameReadLibGen2());
    Abc_FrameSetLibGen(pMio);
    Abc_FrameSetLibGen2(pAmap);
    if ( pAbc->pLibScl )
        Abc_SclLibFree((SC_Lib *)pAbc->pLibScl);
    pAbc->pLibScl = fMixedCorner ? NULL : pScl;
    if ( fMixedCorner )
    {
        Abc_SclLibFree(pScl);
        Abc_Print(0, "Mixed nominal corners: functional/area mapping only; SCL timing and sizing disabled.\n");
    }
    sn_library_release(p->pDesign->library);
    p->pDesign->library = pBundle;
    for ( sn_module_id_t Module = 0; Module < p->pDesign->modules.size; ++Module )
        if ( p->pDesign->placement )
            p->pDesign->placement_hooks->touch(p->pDesign->placement, Module);
    sn_vec_resize(Sn_TargetIdentity_t, &p->TargetModels, nFiles);
    for ( int Arg = 0; Arg < nFiles; ++Arg )
    {
        const sn_lib_t * pTarget = pBundle->models[pTargets[Arg]];
        Sn_TargetIdentity_t * pIdentity = &sn_vec_at(Sn_TargetIdentity_t, &p->TargetModels, Arg);
        pIdentity->Size = pTarget->source_size;
        pIdentity->Hash = pTarget->source_hash;
    }
    // Installing a target library leaves the imported logic unchanged.
    if ( p->Revision == p->CecReadRevision ) ++p->CecReadRevision;
    Sn_ManAdvanceRevision(p);
    p->TargetGenlibSignature = Sn_GenlibSignature(pMio);
    Vec_StrFreeP(&p->vTargetScl);
    p->vTargetScl = vScl;
    p->TargetFlags = fMulti | (fMixedCorner << 1);
    if ( Target.Reader.in ) fclose(Target.Reader.in);
    ABC_FREE(DontUse.dont_use_list);
    ABC_FREE(pTargets);
    ABC_FREE(pIndex);
    ABC_FREE(pEligible);
    for ( int i = 0; i < nFiles; ++i ) ABC_FREE(pTextPaths[i]);
    ABC_FREE(pTextPaths);
    if ( monitor )
        fprintf(monitor->out,"%s@read_lib profile files=%d cells=%u excluded=%d outputs=%d\n",
            sn_profile_prefix(monitor),nFiles,pBundle->cell_count,DontUse.size,Mio_LibraryReadGateNum(pMio));
    Abc_Print( 1, "Bound SN library: %u cells; target uses %d genlib outputs (%s).\n",
               pBundle->cell_count, Mio_LibraryReadGateNum(pMio), fMulti ? "twins enabled" : "single-output" );
    return 0;
failed:
    if ( Target.Reader.in )
    {
        fclose(Target.Reader.in);
        Abc_Print(-1, "@read_lib: invalid or incompatible binary target %s.\n", pFiles[0]);
    }
    Vec_StrFreeP(&vScl);
    Vec_StrFreeP(&Merge.vCells);
    ABC_FREE(DontUse.dont_use_list);
    ABC_FREE(pTargets);
    ABC_FREE(pIndex);
    ABC_FREE(pEligible);
    if ( pTextPaths )
        for ( int i = 0; i < nFiles; ++i ) ABC_FREE(pTextPaths[i]);
    ABC_FREE(pTextPaths);
    Sn_MioBindingsFree(pBindings);
    sn_lib_destroy(pModel);
    sn_library_release(pAddition);
    if ( fUndoCompile ) sn_library_clear_compilation(pBundle);
    sn_library_release(pBundle);
    if ( pScl ) Abc_SclLibFree(pScl);
    if ( pMio ) Mio_LibraryDelete(pMio);
    if ( pAmap ) Amap_LibFree(pAmap);
    Abc_Print( -1, "Cannot @read_lib: library preparation or checked binding failed; existing state is unchanged.\n" );
    return 1;
}

// Each list entry is a complete path. Keep spaces inside the path and reject
// unreadable lists before preparing any of the target libraries.
int Sn_ReadLibList( Vec_Ptr_t * vPaths, const char * pName )
{
    FILE * pFile = fopen(pName, "r");
    Vec_Str_t * vLine;
    int c, fOk;
    if ( !pFile )
    {
        Abc_Print(-1, "@read_lib: cannot open library list %s.\n", pName);
        return 0;
    }
    vLine = Vec_StrAlloc(256);
    do
    {
        char * pBeg, * pEnd;
        Vec_StrClear(vLine);
        while ( (c = fgetc(pFile)) != EOF && c != '\n' && c != 0 )
            Vec_StrPush(vLine, (char)c);
        Vec_StrPush(vLine, 0);
        pBeg = Vec_StrArray(vLine);
        pEnd = pBeg + Vec_StrSize(vLine) - 1;
        while ( pBeg < pEnd && isspace((unsigned char)*pBeg) ) ++pBeg;
        while ( pEnd > pBeg && isspace((unsigned char)pEnd[-1]) ) --pEnd;
        *pEnd = 0;
        if ( *pBeg && *pBeg != '#' )
            Vec_PtrPush(vPaths, Abc_UtilStrsav(pBeg));
    }
    while ( c == '\n' );
    fOk = c == EOF && !ferror(pFile);
    if ( fclose(pFile) || !fOk )
    {
        Abc_Print(-1, "@read_lib: cannot read library list %s.\n", pName);
        fOk = 0;
    }
    Vec_StrFree(vLine);
    return fOk;
}

static int Sn_CommandReadLib( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Vec_Ptr_t * vPaths = Vec_PtrAlloc(8);
    int c, fMulti = 0, fVerbose = 0, Status = 1;
    sn_profile_t Timer, * monitor;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "mvf:h")) != EOF )
    {
        if ( c == 'm' ) fMulti ^= 1;
        else if ( c == 'v' ) fVerbose ^= 1;
        else if ( c == 'f' )
        {
            if ( !Sn_ReadLibList(vPaths, globalUtilOptarg) )
                goto done;
        }
        else goto usage;
    }
    for ( int i = globalUtilOptind; i < argc; ++i )
        Vec_PtrPush(vPaths, Abc_UtilStrsav(argv[i]));
    if ( !Vec_PtrSize(vPaths) )
        goto usage;
    monitor = Sn_ProfileStart(&Timer,pAbc,"@read_lib",fVerbose);
    Status = Sn_ReadLibPaths(pAbc, Vec_PtrSize(vPaths), (char **)Vec_PtrArray(vPaths), fMulti, monitor);
    sn_profile_finish(monitor,Status == 0);
    goto done;
usage:
    Abc_Print( -2, "usage: @read_lib [-mv] [-f list.txt] [file.lib | file.lib.gz | file.snlib ...]\n" );
    Abc_Print( -2, "       @read_lib [-v] <snapshot>\n" );
    Abc_Print( -2, "\tloads and checks a single-output mapping target, retaining parser-order SN cell IDs\n" );
    Abc_Print( -2, "\t-f adds paths relative to the working directory, one per line (# for comments)\n" );
    Abc_Print( -2, "\t-m enables two-output mapping cells with checked physical pin correspondence\n" );
    Abc_Print( -2, "\t-v prints load, compilation, conversion, binding and installation times\n" );
    Abc_Print( -2, "\tpass a snapshot from @write_lib alone to restore the mapping target and its -m setting\n" );
    Abc_Print( -2, "\tkeep the original Liberty sources for tools that require the full timing model\n" );
    Abc_Print( -2, "\tstandalone .snlib models still require the original Liberty text for timing\n" );
done:
    Vec_PtrFreeFree(vPaths);
    return Status;
}

extern Abc_Ntk_t * Abc_NtkFromCellMappedGiaShared( Gia_Man_t * pGia );
extern Abc_Ntk_t * Abc_NtkFromCellMappedGiaPartition( Gia_Man_t * pGia );

// The progress stream and the mapper of @map_cell; mapper 1 is nf.
typedef struct Sn_MapCellContext_t_
{
    FILE * pProgress;
    int    fProfile;
    int    Mapper;
    uint64_t nGiaAnds;
    abctime Import, Map, Network;
} Sn_MapCellContext_t;

static Abc_Ntk_t * Sn_MapCellPartition( void * pContext, sn_module_id_t Module, const char * pName, Mini_Aig_t * pMini )
{
    extern void Nf_ManSetDefaultPars( Jf_Par_t * );
    extern Gia_Man_t * Nf_ManPerformMapping( Gia_Man_t *, Jf_Par_t * );
    Sn_MapCellContext_t * pCtx = (Sn_MapCellContext_t *)pContext;
    abctime Begin = pCtx->fProfile ? Abc_ClockHr() : 0, StartMap = 0, StopMap = 0;
    Gia_Man_t * pGia = Gia_ManFromMiniAig(pMini, NULL, 0), * pMapped;
    Abc_Ntk_t * pNtk = NULL;
    Jf_Par_t Pars;
    char Name[64];
    FILE * pProgress = pCtx->pProgress;
    abctime Started = Abc_Clock();
    if ( pCtx->fProfile )
    {
        pCtx->Import += Abc_ClockHr() - Begin;
        if ( pGia ) pCtx->nGiaAnds += Gia_ManAndNum(pGia);
    }
    if ( pProgress )
    {
        fprintf(pProgress, "@map_cell module %u %s: %d ANDs, %d inputs, %d outputs\n",
                Module, pName, Mini_AigAndNum(pMini), Mini_AigPiNum(pMini), Mini_AigPoNum(pMini));
        fflush(pProgress);
    }
    if ( !pGia ) return NULL;
    pGia->vNamesIn = Vec_PtrAlloc(Gia_ManCiNum(pGia));
    pGia->vNamesOut = Vec_PtrAlloc(Gia_ManCoNum(pGia));
    for ( int i = 0; i < Gia_ManCiNum(pGia); ++i )
    {
        sn_map_cell_port_name(Name, sizeof(Name), false, i);
        Vec_PtrPush(pGia->vNamesIn, Abc_UtilStrsav(Name));
    }
    for ( int i = 0; i < Gia_ManCoNum(pGia); ++i )
    {
        sn_map_cell_port_name(Name, sizeof(Name), true, i);
        Vec_PtrPush(pGia->vNamesOut, Abc_UtilStrsav(Name));
    }
    if ( pCtx->fProfile ) StartMap = Abc_ClockHr();
    if ( pCtx->Mapper == 2 )
    {
        // The defaults of &nf2.
        Nf2_ManSetDefaultPars(&Pars);
        pMapped = Nf2_ManPerformMapping(pGia, &Pars);
    }
    else if ( pCtx->Mapper == 3 )
    {
        // The defaults of &nf3: synthesis choices and one cell recovery round.
        Nf3_ManSetDefaultPars(&Pars);
        pMapped = Nf3_ManPerformMapping(pGia, &Pars, 1, 1);
    }
    else if ( pCtx->Mapper == 4 )
    {
        // The defaults of &nf4: two cell recovery rounds and arithmetic matching.
        Nf3_ManSetDefaultPars(&Pars);
        Pars.nCutNum = 48;
        Pars.nRounds = 3;
        Pars.nRoundsEla = 2;
        pMapped = Nf4_ManPerformMapping(pGia, &Pars, 2, 1);
    }
    else
    {
        Nf_ManSetDefaultPars(&Pars);
        pMapped = Nf_ManPerformMapping(pGia, &Pars);
    }
    if ( pCtx->fProfile ) StopMap = Abc_ClockHr();
    if ( pMapped && Gia_ManHasCellMapping(pMapped) )
    {
        // Verify the mapper's correspondence before discarding the names.
        // The private adapter creates PIs and POs in exactly this order.
        int Valid = pMapped->vNamesIn && pMapped->vNamesOut &&
            Vec_PtrSize(pMapped->vNamesIn) == Gia_ManCiNum(pMapped) &&
            Vec_PtrSize(pMapped->vNamesOut) == Gia_ManCoNum(pMapped);
        for ( int i = 0; Valid && i < Gia_ManCiNum(pMapped); ++i )
        {
            const char * pPort = (const char *)Vec_PtrEntry(pMapped->vNamesIn, i);
            sn_map_cell_port_name(Name, sizeof(Name), false, i);
            Valid = pPort && !strcmp(pPort, Name);
        }
        for ( int i = 0; Valid && i < Gia_ManCoNum(pMapped); ++i )
        {
            const char * pPort = (const char *)Vec_PtrEntry(pMapped->vNamesOut, i);
            sn_map_cell_port_name(Name, sizeof(Name), true, i);
            Valid = pPort && !strcmp(pPort, Name);
        }
        if ( Valid ) pNtk = Abc_NtkFromCellMappedGiaPartition(pMapped);
    }
    if ( pMapped && pMapped != pGia ) Gia_ManStop(pMapped);
    Gia_ManStop(pGia);
    if ( pCtx->fProfile )
    {
        pCtx->Map += StopMap - StartMap;
        pCtx->Network += Abc_ClockHr() - StopMap;
    }
    if ( pProgress )
    {
        fprintf(pProgress, "@map_cell module %u mapper %s in %.2f s\n", Module, pNtk ? "finished" : "failed",
                (double)(Abc_Clock() - Started) / CLOCKS_PER_SEC);
        fflush(pProgress);
    }
    return pNtk;
}

static int Sn_CommandMapCell( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p, * pWork;
    Sn_MioBindings_t * pBindings;
    sn_map_cell_stats_t Stats;
    Sn_MapCellContext_t Context = {0};
    sn_map_cell_profile_t Profile;
    sn_profile_t Timer, * monitor;
    const char * prefix;
    const char * pReason = NULL;
    int c, fVerbose = 0, fConstants = 0, fReuse = 0, fOpaque = 0, Mapper = 1, fOk;
    abctime Started, Begin, Binding, Bound, Prepared, Checked;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "Ncfrvh")) != EOF )
        if (c == 'v') fVerbose ^= 1;
        else if ( c == 'c' ) fConstants ^= 1;
        else if ( c == 'f' ) fOpaque ^= 1;
        else if ( c == 'r' ) fReuse ^= 1;
        else if ( c == 'N' )
        {
            const char * pArg = globalUtilOptind < argc ? argv[globalUtilOptind++] : "";
            if ( pArg[0] < '1' || pArg[0] > '4' || pArg[1] ) goto usage;
            Mapper = pArg[0] - '0';
        }
        else goto usage;
    if ( argc != globalUtilOptind ) goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) ) return 1;
    monitor = Sn_ProfileStart(&Timer,pAbc,"@map_cell",fVerbose);
    prefix = sn_profile_prefix(monitor);
    fVerbose = monitor != NULL;
    Begin = fVerbose ? Timer.start : 0;
    p = Sn_AbcGetMan(pAbc);
    if ( !p->pDesign->library || !p->TargetModels.size || !p->TargetGenlibSignature ||
         p->TargetGenlibSignature != Sn_GenlibSignature((Mio_Library_t *)Abc_FrameReadLibGen()) )
    {
        Abc_Print(-1, "@map_cell requires a checked @read_lib mapping target.\n");
        return 1;
    }
    Binding = fVerbose ? Abc_ClockHr() : 0;
    pBindings = Sn_MioBindingsStart(p->pDesign->library, (Mio_Library_t *)Abc_FrameReadLibGen(), 0);
    if ( !pBindings ) return 1;
    Bound = fVerbose ? Abc_ClockHr() : 0;
    pWork = Sn_ManDup(p);
    if ( !pWork ) { Sn_MioBindingsFree(pBindings); return 1; }
    Context.pProgress = monitor && !monitor->compact ? pAbc->Out : NULL;
    Context.fProfile = fVerbose;
    Context.Mapper = Mapper;
    Started = Abc_Clock();
    Prepared = fVerbose ? Abc_ClockHr() : 0;
    fOk = sn_design_map_cell_hierarchy_bound(pWork->pDesign, pWork->Top, (Mio_Library_t *)Abc_FrameReadLibGen(),
            Sn_MapCellPartition, &Context, &Stats, &pReason, fVerbose ? &Profile : NULL, fConstants, fReuse, Context.pProgress,
            pBindings->pEntries, monitor, true, fOpaque);
    Sn_MioBindingsFree(pBindings);
    Checked = fVerbose ? Abc_ClockHr() : 0;
    if ( !fOk || !sn_design_check(pWork->pDesign, pAbc->Err, false) )
    {
        Abc_Print(-1, "@map_cell refused in module %u: %s; SN and ABC workspaces are unchanged.\n",
                  Stats.failed_module, pReason ? pReason : "invalid reconstruction");
        Sn_ManFree(pWork);
        return 1;
    }
    Sn_ManAdvanceRevision(pWork);
    Sn_AbcUpdateMan(pAbc, pWork);
    if ( fVerbose )
    {
        abctime End = Abc_ClockHr();
        abctime Other = Checked - Prepared - Profile.blast - Profile.fold - Profile.rebuild
                        - Context.Import - Context.Map - Context.Network;
        fprintf( pAbc->Out, "%s@map_cell phases (s) setup=%.6f blast=%.6f fold=%.6f import=%.6f mapper=%.6f "
                 "network=%.6f rebuild=%.6f other=%.6f install=%.6f total=%.6f\n", prefix,
                 (Prepared-Begin)*1e-9, Profile.blast*1e-9, Profile.fold*1e-9, Context.Import*1e-9,
                 Context.Map*1e-9, Context.Network*1e-9, Profile.rebuild*1e-9, Other*1e-9,
                 (End-Checked)*1e-9, (End-Begin)*1e-9 );
        fprintf( pAbc->Out, "%s@map_cell profile   binding=%.6f s copy=%.6f s in setup.\n", prefix,
                 (Bound-Binding)*1e-9, (Prepared-Bound)*1e-9 );
        fprintf( pAbc->Out, "%s@map_cell profile   gate_index=%.6f s in other, construct=%.6f s replace=%.6f s in rebuild.\n", prefix,
                 Profile.index*1e-9, Profile.construct*1e-9, Profile.replace*1e-9 );
        if ( fConstants || fReuse )
            fprintf( pAbc->Out, "%s@map_cell profile   time within other (s): port_constants=%.6f structural_classes=%.6f\n", prefix,
                     Profile.constants*1e-9, Profile.classes*1e-9 );
        fprintf( pAbc->Out, "%s@map_cell profile   %llu cleaned GIA ANDs over %u mapped definitions.\n", prefix,
                 (unsigned long long)(Context.nGiaAnds + Stats.reused_ands), Stats.mapped_modules );
        if ( Stats.mapped_modules )
            fprintf( pAbc->Out, "%s@map_cell profile   slowest definition m%u took %.6f s including reconstruction.\n", prefix,
                     Profile.slowest_module, Profile.slowest*1e-9 );
    }
    if ( fConstants )
        Abc_Print(1, "%s@map_cell profile   hierarchy constants: %llu input bits, %llu output bits.\n", prefix,
                  (unsigned long long)Stats.constant_inputs, (unsigned long long)Stats.constant_outputs);
    if ( fReuse )
        Abc_Print(1, "%s@map_cell profile   %u mapper calls, %u reused definitions (%llu cleaned ANDs).\n", prefix,
                  Stats.mapped_modules - Stats.reused_modules, Stats.reused_modules,
                  (unsigned long long)Stats.reused_ands);
    if ( monitor && fReuse )
        fprintf(pAbc->Out,"%s@map_cell profile   skipped AIG constructions: classify=%u map=%u\n",
                prefix, Stats.reused_structures, Stats.cached_partitions);
    if ( monitor && monitor->compact )
        fprintf(pAbc->Out,"[snprofile] @map_cell definitions=%u primitives=%u empty=%u input_ANDs=%llu "
                "mapping_ANDs=%llu cells=%llu loop_bits=%llu\n",Stats.mapped_modules,Stats.primitive_modules,
                Stats.empty_modules,(unsigned long long)Stats.input_ands,(unsigned long long)Stats.mapping_ands,
                (unsigned long long)Stats.output_cells,(unsigned long long)Stats.constant_loop_bits);
    Abc_Print(1, "Cell hierarchy: %u mapped definitions, %u primitives, %u empty; %llu input ANDs, "
                "%llu cell owners. Time = %.2f s. Mapping ANDs = %llu; constant loop bits = %llu.\n", Stats.mapped_modules, Stats.primitive_modules,
                Stats.empty_modules, (unsigned long long)Stats.input_ands,
                (unsigned long long)Stats.output_cells, (double)(Abc_Clock() - Started) / CLOCKS_PER_SEC,
                (unsigned long long)Stats.mapping_ands, (unsigned long long)Stats.constant_loop_bits);
    return 0;
usage:
    Abc_Print(-2, "usage: @map_cell [-N <num>] [-cfrvh]\n"
                 "  Maps each reachable module definition with nf, preserving hierarchy and state/macro cuts.\n"
                 "  Proves wiring-constant loop inputs before mapping; retains all boundary slots.\n"
                 "  Serial in-process mapping; requires @read_lib; leaves ABC workspaces unchanged.\n"
                 "  -N <num> maps with &nf2, &nf3 or &nf4 and its default settings for <num> = 2, 3 or 4 [default = 1, nf].\n"
                 "  -c propagates proved constants across hierarchy ports [default = no].\n"
                 "  -f keeps multi-state cells as opaque partition boundaries [default = no].\n"
                 "  -r reuses identical SN partitions before blasting and identical AIGs before mapping [default = no].\n"
                 "  -v prints per-definition progress, phase times and cleaned GIA ANDs.\n"
                 "     set snprofile for phase totals and periodic progress without named definitions.\n");
    return 1;
}

static uint32_t Sn_GateIdResolver( void * pContext, const char * pGateName )
{
    Mio_Library_t * pLibrary = (Mio_Library_t *)pContext;
    Mio_Gate_t * pGate = Mio_LibraryReadGateByName( pLibrary, (char *)pGateName, NULL );
    int GateId;
    if ( pGate == NULL )
        return SN_INVALID_ID;
    GateId = Mio_GateReadCell( pGate );
    return GateId >= 0 ? (uint32_t)GateId : SN_INVALID_ID;
}

static int Sn_BoundaryHasGenericMemories( const sn_blast_boundary_t * pBoundary )
{
    size_t i;
    for ( i = 0; i < pBoundary->cis.size; i++ )
    {
        sn_blast_boundary_kind_t Kind = sn_vec_at(sn_blast_boundary_bit_t, &pBoundary->cis, i).kind;
        if ( Kind == SN_BLAST_BOUNDARY_MEMORY_OUTPUT )
            return 1;
    }
    for ( i = 0; i < pBoundary->cos.size; i++ )
    {
        sn_blast_boundary_kind_t Kind = sn_vec_at(sn_blast_boundary_bit_t, &pBoundary->cos, i).kind;
        if ( Kind == SN_BLAST_BOUNDARY_MEMORY_INPUT )
            return 1;
    }
    return 0;
}

static int Sn_CommandPut( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    extern Abc_Ntk_t * Abc_NtkFromCellMappedGia( Gia_Man_t * pGia, int fUseBuffs );
    extern Vec_Int_t * Abc_NtkWriteMiniMapping( Abc_Ntk_t * pNtk );
    Sn_Man_t * p;
    Gia_Man_t * pGia;
    sn_module_id_t Top;
    const char * pPutStatus, * pKind;
    sn_profile_t Timer, * monitor;
    int c, fVerbose = 0, fNtk = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "nvh")) != EOF )
    {
        switch ( c )
        {
        case 'n':
            fNtk ^= 1;
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    pGia = Abc_FrameReadGia( pAbc );
    monitor = Sn_ProfileStart(&Timer,pAbc,"@put",fVerbose);
    pPutStatus = fNtk ? Sn_ManPutNtkStatus(p, Abc_FrameReadNtk(pAbc)) : Sn_ManPutStatus(p, pGia);
    if ( strcmp(pPutStatus, "compatible") != 0 )
    {
        Abc_Print( -1, "Cannot @put: %s.\n", pPutStatus );
        goto failed;
    }

    // Unlike copy-on-write mapping commands, @put replaces a module in place.
    if ( p->fCecSave && !p->pCecSpec && p->Revision == p->CecReadRevision )
    {
        p->pCecSpec = sn_design_dup(p->pDesign);
        if ( !p->pCecSpec ) { Abc_Print(-1, "Cannot preserve original SN design.\n"); goto failed; }
        p->CecTop = p->Top;
    }
    if ( fNtk )
    {
        pKind = "main";
        sn_profile_phase(monitor,"copy");
        sn_design_t * pWork = sn_design_dup(p->pDesign);
        const char * pReason = NULL;
        char Name[64];
        unsigned Suffix;
        if ( !pWork )
        {
            Abc_Print(-1, "Cannot @put -n: design copy failed.\n");
            goto failed;
        }
        Suffix = (unsigned)pWork->modules.size;
        do { snprintf(Name, sizeof(Name), "sn_network_mapped_%u", Suffix++); }
        while ( sn_design_find_module(pWork, Name) != SN_INVALID_ID );
        sn_profile_phase(monitor,"validate");
        Top = sn_design_add_mapped_network_impl(pWork, p->BlastModule, Abc_FrameReadNtk(pAbc),
            (Mio_Library_t *)Abc_FrameReadLibGen(), &p->Boundary, Name, false, &pReason, monitor);
        sn_profile_phase(monitor,"check");
        if ( Top == SN_INVALID_ID || !sn_design_check(pWork, pAbc->Err, false) )
        {
            Abc_Print(-1, "Cannot @put -n: %s.\n", pReason ? pReason : "reconstructed design is invalid");
            sn_design_destroy(pWork);
            goto failed;
        }
        sn_profile_phase(monitor,"install");
        sn_design_destroy(p->pDesign);
        p->pDesign = pWork;
        if ( fVerbose )
            Abc_Print(1, "Inserted mapped main network: physical cells = %u.\n",
                (unsigned)sn_design_get_module(pWork, Top)->type_objects[SN_GATE].size);
    }
    else if ( Gia_ManHasCellMapping(pGia) )
    {
        Mio_Library_t * pLibrary = (Mio_Library_t *)Abc_FrameReadLibGen();
        Abc_Ntk_t * pNtk;
        Vec_Int_t * vMapping = NULL;
        if ( pLibrary == NULL )
        {
            Abc_Print( -1, "The cell-mapped GIA has no current genlib library.\n" );
            goto failed;
        }
        pKind = "cells";
        sn_profile_phase(monitor,"network");
        pNtk = p->pDesign->library ? Abc_NtkFromCellMappedGiaShared(pGia) : Abc_NtkFromCellMappedGia(pGia, 0);
        if ( !pNtk )
            goto failed;
        if ( p->pDesign->library )
        {
            sn_profile_phase(monitor,"copy");
            sn_design_t * pWork = sn_design_dup(p->pDesign);
            char TemporaryName[64];
            uint32_t Suffix;
            if ( !pWork )
            {
                Abc_Print(-1, "Cannot @put: design copy failed.\n");
                Abc_NtkDelete(pNtk);
                goto failed;
            }
            Suffix = (uint32_t)pWork->modules.size;
            do { snprintf(TemporaryName, sizeof(TemporaryName), "sn_gate_mapped_%u", Suffix++); }
            while ( sn_design_find_module(pWork, TemporaryName) != SN_INVALID_ID );
            const char * pReason = NULL;
            sn_profile_phase(monitor,"validate");
            Top = sn_design_add_mapped_network_impl(pWork, p->BlastModule, pNtk, pLibrary,
                &p->Boundary, TemporaryName, true, &pReason, monitor);
            sn_profile_phase(monitor,"check");
            if ( Top == SN_INVALID_ID )
                Abc_Print(-1, "Cannot reconstruct mapped cells: %s.\n", pReason);
            if ( Top == SN_INVALID_ID || !sn_design_check(pWork, pAbc->Err, false) )
            {
                sn_design_destroy(pWork);
                Top = SN_INVALID_ID;
            }
            else
            {
                sn_profile_phase(monitor,"install");
                sn_design_destroy(p->pDesign);
                p->pDesign = pWork;
            }
        }
        else
        {
            vMapping = Abc_NtkWriteMiniMapping(pNtk);
            if ( !vMapping )
            {
                Abc_NtkDelete(pNtk);
                goto failed;
            }
            sn_profile_phase(monitor,"resolve");
            Top = sn_design_add_gate_module_impl( p->pDesign, p->BlastModule, Vec_IntArray(vMapping),
                                             (size_t)Vec_IntSize(vMapping), &p->Boundary, Sn_GateIdResolver,
                                             pLibrary, "__sn_gate_mapped", NULL, NULL, false, monitor );
        }
        if ( Top == SN_INVALID_ID )
        {
            Abc_Print( -1, "Cannot @put: the current genlib does not contain every gate used by the mapped GIA.\n" );
            if ( vMapping ) Vec_IntFree( vMapping );
            Abc_NtkDelete( pNtk );
            goto failed;
        }
        sn_profile_phase(monitor,"cleanup");
        if ( fVerbose )
            Abc_Print( 1, "Inserted cell-mapped logic: gates = %u.\n",
                (unsigned)sn_design_get_module(p->pDesign, Top)->type_objects[SN_GATE].size );
        if ( vMapping ) Vec_IntFree( vMapping );
        Abc_NtkDelete( pNtk );
    }
    else if ( Gia_ManHasMapping(pGia) )
    {
        pKind = "lut";
        sn_profile_phase(monitor,"network");
        Mini_Lut_t * pLut = (Mini_Lut_t *)Abc_FrameGiaOutputMiniLut( pAbc );
        sn_lut_stats_t Stats;
        if ( pLut == NULL )
        {
            Abc_Print( -1, "Cannot extract the mapped MiniLUT network.\n" );
            goto failed;
        }
        Stats = sn_lut_analyze( pLut, &p->Boundary );
        sn_profile_phase(monitor,"construct");
        Top = sn_design_add_lut_module( p->pDesign, p->BlastModule, pLut, &p->Boundary, "__sn_lut_mapped" );
        Mini_LutStop( pLut );
        if ( fVerbose )
            Abc_Print( 1, "Inserted LUT-mapped logic: LUTs = %u  LUT size = %u  levels = %u.\n",
                       Stats.lut_count, Stats.lut_size, Stats.lut_levels );
    }
    else
    {
        pKind = "aig";
        sn_profile_phase(monitor,"network");
        Mini_Aig_t * pAig = (Mini_Aig_t *)Abc_FrameGiaOutputMiniAig( pAbc );
        assert( pAig != NULL );
        sn_profile_phase(monitor,"construct");
        Top = sn_design_add_aig_module( p->pDesign, p->BlastModule, pAig, &p->Boundary, "__sn_aig_inserted" );
        if ( fVerbose )
            Abc_Print( 1, "Inserted unmapped logic: ANDs = %d.\n", Mini_AigAndNum(pAig) );
        Mini_AigStop( pAig );
    }
    sn_profile_phase(monitor,"install");
    if ( monitor )
        fprintf(monitor->out,"%s@put profile kind=%s inputs=%zu outputs=%zu gates=%zu\n",
                sn_profile_prefix(monitor),pKind,p->Boundary.cis.size,p->Boundary.cos.size,
                sn_design_get_module(p->pDesign,Top)->type_objects[SN_GATE].size);
    Sn_ManReplaceBlastedModule( p, Top );
    Sn_ManAdvanceRevision( p );
    assert( sn_design_is_topo(p->pDesign) );
    sn_profile_finish(monitor,true);
    return 0;
failed:
    sn_profile_finish(monitor,false);
    return 1;

usage:
    Abc_Print( -2, "usage: @put [-nvh]\n" );
    Abc_Print( -2, "\t         inserts the current &-space GIA into the SN design after @blast\n" );
    Abc_Print( -2, "\t-v      : print reconstruction statistics and phase times\n" );
    Abc_Print( -2, "\t          set snprofile for compact SN phase and progress records\n" );
    Abc_Print( -2, "\t-n      : select the checked mapped main network instead of the &-space GIA\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static char * Sn_SourceCommand( const char * pFileName )
{
    Vec_Str_t * vCommand;
    FILE * pFile = fopen( pFileName, "r" );
    if ( pFile == NULL )
        return NULL;
    if ( fclose(pFile) != 0 )
        return NULL;
    vCommand = Vec_StrAlloc( (int)strlen(pFileName) + 16 );
    Vec_StrPrintStr( vCommand, "source -s " );
    Vec_StrPrintStr( vCommand, pFileName );
    Vec_StrPush( vCommand, '\0' );
    return Vec_StrReleaseArray( vCommand );
}

typedef struct Sn_MapLutContext_t_
{
    Abc_Frame_t * pAbc;
    const char *  pScript;
    const char *  pExecutable;
    const char *  pExtractPrefix;
    unsigned      nProcesses;
    int           fVerbose;
} Sn_MapLutContext_t;

static int Sn_MapLutExtractName( char * pFileName, size_t nFileName, const char * pPrefix,
                                 unsigned Module, const char * pName, const char * pSuffix )
{
    size_t Pos, NameLength, SuffixLength;
    int Written = snprintf( pFileName, nFileName, "%s_%04u_", pPrefix, Module );
    if ( Written < 0 || (size_t)Written >= nFileName )
        return 0;
    Pos = (size_t)Written;
    NameLength = strlen( pName );
    SuffixLength = strlen( pSuffix );
    if ( NameLength > nFileName - Pos - 1 || SuffixLength > nFileName - Pos - NameLength - 1 )
        return 0;
    while ( *pName )
    {
        unsigned char Char = (unsigned char)*pName++;
        pFileName[Pos++] = (char)(isalnum(Char) || Char == '_' || Char == '-' ? Char : '_');
    }
    memcpy( pFileName + Pos, pSuffix, SuffixLength + 1 );
    return 1;
}

static int Sn_MapLutRunProcess( const char * pExecutable, const char * pCommand )
{
#if defined(__wasm)
    (void)pExecutable;
    (void)pCommand;
    return -1;
#elif defined(_MSC_VER) || defined(__MINGW32__)
    const char * pArgs[] = {pExecutable, "-q", pCommand, NULL};
    return (int)_spawnv( _P_WAIT, pExecutable, pArgs );
#else
    pid_t Child = fork();
    int Status;
    if ( Child < 0 )
        return -1;
    if ( Child == 0 )
    {
        int Null = open( "/dev/null", O_WRONLY );
        if ( Null >= 0 )
        {
            dup2( Null, STDOUT_FILENO );
            dup2( Null, STDERR_FILENO );
            close( Null );
        }
        execl( pExecutable, pExecutable, "-q", pCommand, (char *)NULL );
        _exit( 127 );
    }
    if ( waitpid(Child, &Status, 0) != Child )
        return -1;
    return WIFEXITED(Status) ? WEXITSTATUS(Status) : -1;
#endif
}

// ABC-specific callback for the reusable snMapLut.h harness. The harness owns the input MiniAIG and returned MiniLUT.
static Mini_Lut_t * Sn_MapLutPartitionInt( void * pArg, sn_module_id_t Module, const char * pName,
                                           Mini_Aig_t * pAig, const sn_blast_boundary_t * pBoundary )
{
    Sn_MapLutContext_t * p = (Sn_MapLutContext_t *)pArg;
    Gia_Man_t * pGia;
    Mini_Lut_t * pLut;
    sn_lut_stats_t Stats;
    abctime clk = Abc_Clock();
    int nInputs = Mini_AigPiNum( pAig );
    int nOutputs = Mini_AigPoNum( pAig );
    int nAnds = Mini_AigAndNum( pAig );
    if ( p->pExtractPrefix )
    {
        char AigFile[1024], InfoFile[1024];
        FILE * pFile;
        if ( !Sn_MapLutExtractName(AigFile, sizeof(AigFile), p->pExtractPrefix, Module, pName, ".aig") ||
             !Sn_MapLutExtractName(InfoFile, sizeof(InfoFile), p->pExtractPrefix, Module, pName, ".txt") )
        {
            Abc_Print( -1, "Cannot extract module \"%s\": the -E output name is too long.\n", pName );
            return NULL;
        }
        pFile = fopen( AigFile, "wb" );
        if ( pFile == NULL )
            return NULL;
        fclose( pFile );
        Mini_AigerWrite( AigFile, pAig, 0 );
        pFile = fopen( InfoFile, "w" );
        if ( pFile == NULL )
            return NULL;
        fprintf( pFile, "module_id\t%u\nmodule_name\t%s\ninputs\t%d\noutputs\t%d\nands\t%d\n",
                 Module, pName, nInputs, nOutputs, nAnds );
        fprintf( pFile, "boundary_inputs\t%zu\nboundary_outputs\t%zu\n",
                 pBoundary->cis.size, pBoundary->cos.size );
        fclose( pFile );
        if ( p->fVerbose )
            Abc_Print( 1, "@map_lut: extracted %-24s %7d ANDs  %d inputs  %d outputs  time = %.2f s.\n",
                       pName, nAnds, nInputs, nOutputs, (double)(Abc_Clock() - clk) / CLOCKS_PER_SEC );
        return Mini_LutStart( 2 );
    }
    if ( p->nProcesses > 1 )
    {
        char Prefix[512], Command[4096];
        char * pAigFile = NULL, * pLutFile = NULL;
        int AigFd = -1, LutFd = -1;
        if ( !Sn_TempPrefix(Prefix, sizeof(Prefix), "sn_map_lut_") ||
             (AigFd = tmpFile(Prefix, ".aig", &pAigFile)) < 0 ||
             (LutFd = tmpFile(Prefix, ".lut", &pLutFile)) < 0 )
        {
#if defined(_MSC_VER) || defined(__MINGW32__)
            if ( AigFd >= 0 )
                _close( AigFd );
#else
            if ( AigFd >= 0 )
                close( AigFd );
#endif
            if ( pAigFile )
            {
                remove( pAigFile );
                ABC_FREE( pAigFile );
            }
            return NULL;
        }
#if defined(_MSC_VER) || defined(__MINGW32__)
        _close( AigFd );
        _close( LutFd );
#else
        close( AigFd );
        close( LutFd );
#endif
        Mini_AigerWrite( pAigFile, pAig, 0 );
        if ( snprintf(Command, sizeof(Command), "&read \"%s\"; %s; &write -l \"%s\"", pAigFile, p->pScript,
                      pLutFile) >=
             (int)sizeof(Command) || Sn_MapLutRunProcess(p->pExecutable, Command) != 0 )
        {
            remove( pAigFile );
            remove( pLutFile );
            ABC_FREE( pAigFile );
            ABC_FREE( pLutFile );
            return NULL;
        }
        pLut = sn_lut_load( pLutFile );
        remove( pAigFile );
        remove( pLutFile );
        ABC_FREE( pAigFile );
        ABC_FREE( pLutFile );
        if ( pLut == NULL || !sn_lut_interface_matches(pLut, pBoundary) )
        {
            if ( pLut )
                Mini_LutStop( pLut );
            return NULL;
        }
        Stats = sn_lut_analyze( pLut, pBoundary );
        if ( p->fVerbose )
            Abc_Print( 1, "@map_lut: %-24s %7d ANDs -> %7u LUTs  level = %u  time = %.2f s.\n",
                       pName, nAnds, Stats.lut_count, Stats.lut_levels,
                       (double)(Abc_Clock() - clk) / CLOCKS_PER_SEC );
        return pLut;
    }
    Abc_FrameGiaInputMiniAig( p->pAbc, pAig );
    if ( Cmd_CommandExecute(p->pAbc, p->pScript) )
    {
        Abc_Print( -1, "ABC script failed while mapping module \"%s\".\n", pName );
        return NULL;
    }
    pGia = Abc_FrameReadGia( p->pAbc );
    if ( pGia == NULL || Gia_ManCiNum(pGia) != nInputs || Gia_ManCoNum(pGia) != nOutputs )
    {
        Abc_Print( -1, "ABC script changed the interface of module \"%s\" (%d/%d inputs, %d/%d outputs).\n",
                   pName, pGia ? Gia_ManCiNum(pGia) : -1, nInputs, pGia ? Gia_ManCoNum(pGia) : -1, nOutputs );
        return NULL;
    }
    if ( !Gia_ManHasMapping(pGia) )
    {
        Abc_Print( -1, "ABC script did not leave a LUT-mapped GIA while mapping module \"%s\".\n", pName );
        return NULL;
    }
    pLut = (Mini_Lut_t *)Abc_FrameGiaOutputMiniLut( p->pAbc );
    if ( pLut == NULL )
    {
        Abc_Print( -1, "Cannot extract the LUT-mapped network for module \"%s\".\n", pName );
        return NULL;
    }
    Stats = sn_lut_analyze( pLut, pBoundary );
    if ( p->fVerbose )
        Abc_Print( 1, "@map_lut: %-24s %7d ANDs -> %7u LUTs  level = %u  time = %.2f s.\n",
                   pName, nAnds, Stats.lut_count, Stats.lut_levels, (double)(Abc_Clock() - clk) / CLOCKS_PER_SEC );
    return pLut;
}

static Mini_Lut_t * Sn_MapLutPartition( void * pArg, sn_module_id_t Module, const char * pName,
                                        Mini_Aig_t * pAig, const sn_blast_boundary_t * pBoundary )
{
    Sn_MapLutContext_t * p = (Sn_MapLutContext_t *)pArg;
    Abc_Frame_t * pPrevious = Abc_FrameEnter( p->pAbc );
    Mini_Lut_t * pLut = Sn_MapLutPartitionInt( pArg, Module, pName, pAig, pBoundary );
    Abc_FrameLeave( pPrevious );
    return pLut;
}

// Like Yosys's ABC integration, @map_lut uses natural module boundaries rather than graph partitioning. Each reachable
// non-primitive module is combinationally extracted, processed independently by the requested ABC script, and inserted
// back at the same module ID. The command works on a duplicate and commits it only after every partition succeeds.
static int Sn_CommandMapLut( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    static const char * pDefaultScript = "&resyn3; &if -m -K 6";
    Sn_Man_t * p, * pWork;
    const char * pScriptArg = NULL;
    const char * pScriptFile = NULL;
    const char * pModuleName = NULL;
    const char * pExtractPrefix = NULL;
    char * pFileScript = NULL;
    const char * pScript;
    char Executable[1024];
    sn_module_id_t Root;
    sn_map_lut_stats_t Stats;
    Sn_MapLutContext_t Context;
    abctime clk;
    int c, fVerbose = 0, nProcesses = 1;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "MSFPEvh")) != EOF )
    {
        switch ( c )
        {
        case 'M':
            if ( globalUtilOptind >= argc )
                goto usage;
            pModuleName = argv[globalUtilOptind++];
            break;
        case 'S':
            if ( globalUtilOptind >= argc )
                goto usage;
            pScriptArg = argv[globalUtilOptind++];
            break;
        case 'F':
            if ( globalUtilOptind >= argc )
                goto usage;
            pScriptFile = argv[globalUtilOptind++];
            break;
        case 'P':
            if ( globalUtilOptind >= argc )
                goto usage;
            nProcesses = atoi( argv[globalUtilOptind++] );
            if ( nProcesses < 1 || nProcesses > 100 )
                goto usage;
            break;
        case 'E':
            if ( globalUtilOptind >= argc )
                goto usage;
            pExtractPrefix = argv[globalUtilOptind++];
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind || (pScriptArg && pScriptFile) ||
         (pExtractPrefix && (pScriptArg || pScriptFile || nProcesses != 1)) )
        goto usage;
    if ( nProcesses > 1 && !sn_pth_parallel_available() )
    {
        Abc_Print( -1, "Cannot use @map_lut -P %d: parallel SN mapping is unavailable in this build; use -P 1.\n",
                   nProcesses );
        return 1;
    }
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    Root = pModuleName ? sn_design_find_module( p->pDesign, pModuleName ) : p->Top;
    if ( Root == SN_INVALID_ID )
    {
        Abc_Print( -1, "Cannot find module \"%s\" in the current SN design.\n", pModuleName );
        return 1;
    }
    if ( Sn_CommandRejectLatches(p->pDesign, Root, "@map_lut") )
        return 1;
    if ( pScriptFile )
    {
        pFileScript = Sn_SourceCommand( pScriptFile );
        if ( pFileScript == NULL )
        {
            Abc_Print( -1, "Cannot read ABC script file \"%s\".\n", pScriptFile );
            return 1;
        }
    }
    pScript = pScriptArg ? pScriptArg : pFileScript ? pFileScript : pDefaultScript;
    pWork = Sn_ManDup( p );
    if ( pWork == NULL )
    {
        Abc_Print( -1, "Cannot duplicate the current SN design.\n" );
        ABC_FREE( pFileScript );
        return 1;
    }
    Context.pAbc = pAbc;
    Context.pScript = pScript;
    Context.pExecutable = NULL;
    Context.pExtractPrefix = pExtractPrefix;
    Context.nProcesses = (unsigned)nProcesses;
    Context.fVerbose = fVerbose;
    if ( nProcesses > 1 )
    {
        if ( !Sn_MapLutExecutable(Executable, sizeof(Executable)) )
        {
            Abc_Print( -1, "Cannot determine the current ABC executable path.\n" );
            ABC_FREE( pFileScript );
            Sn_ManFree( pWork );
            return 1;
        }
        Context.pExecutable = Executable;
    }
    clk = Abc_Clock();
    if ( !sn_design_map_lut_hierarchy(pWork->pDesign, Root, Sn_MapLutPartition, &Context,
                                       (unsigned)nProcesses, pExtractPrefix != NULL, &Stats) )
    {
        if ( Stats.failed_module != SN_INVALID_ID )
        {
            const sn_module_t * pFailed = sn_design_get_module_const( pWork->pDesign, Stats.failed_module );
            Abc_Print( -1, "LUT mapping failed for module \"%s\".\n",
                       sn_name_get(&pWork->pDesign->names, pFailed->name) );
        }
        ABC_FREE( pFileScript );
        Sn_ManFree( pWork );
        return 1;
    }
    ABC_FREE( pFileScript );
    if ( pExtractPrefix )
    {
        Sn_ManFree( pWork );
        Abc_Print( 1, "Extracted %u module partitions (%llu input ANDs); skipped %u trivial, %u primitive, and %u "
                       "generic-memory modules.  Time = %.2f s.\n", Stats.mapped_modules,
                   (unsigned long long)Stats.input_ands, Stats.trivial_modules, Stats.primitive_modules,
                   Stats.generic_memory_modules, (double)(Abc_Clock() - clk) / CLOCKS_PER_SEC );
        return 0;
    }
    Sn_ManAdvanceRevision( pWork );
    Sn_AbcUpdateMan( pAbc, pWork );
    Abc_Print( 1, "Mapped %u module partitions into %llu LUTs; skipped %u trivial, %u primitive, and %u generic-memory "
                   "modules.  "
                   "Time = %.2f s.\n", Stats.mapped_modules, (unsigned long long)Stats.output_luts,
               Stats.trivial_modules, Stats.primitive_modules, Stats.generic_memory_modules,
               (double)(Abc_Clock() - clk) / CLOCKS_PER_SEC );
    return 0;

usage:
    Abc_Print( -2, "usage: @map_lut [-M module] [-S \"commands\" | -F script] [-P num] [-E prefix] [-vh]\n" );
    Abc_Print( -2, "\t         maps each natural hierarchy partition independently and preserves the hierarchy\n" );
    Abc_Print( -2, "\t-M name : map modules reachable from this root [default = current top]\n" );
    Abc_Print( -2, "\t-S cmds : ABC commands applied to each partition [default = &resyn3; &if -m -K 6]\n" );
    Abc_Print( -2, "\t-F file : read the per-partition ABC commands from a file\n" );
    Abc_Print( -2, "\t-P num  : use num processes; P>1 requires pthreads and a non-Windows build [default = 1]\n" );
    Abc_Print( -2, "\t          P=1 leaves the last processed partition in &-space\n" );
    Abc_Print( -2, "\t-E pref : extract partition AIGs as pref_<id>_<module>.aig and stop before synthesis\n" );
    Abc_Print( -2, "\t-v      : print per-module mapping statistics\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Adapts the existing FILE-based Verilog writer to zlib.]

  Description [The stdio buffer batches small writes. The caller closes
               the gzip stream after checking the final stdio flush.]

***********************************************************************/
#if defined(__linux__) && defined(_GNU_SOURCE) && !defined(__ANDROID__)
static ssize_t Sn_GzipWrite( void * pStream, const char * pData, size_t nBytes )
{
    return gzfwrite( pData, 1, nBytes, (gzFile)pStream ) == nBytes ? (ssize_t)nBytes : 0;
}
static FILE * Sn_GzipFile( gzFile pStream )
{
    cookie_io_functions_t Io = { NULL, Sn_GzipWrite, NULL, NULL };
    return fopencookie( pStream, "w", Io );
}
#elif defined(__APPLE__) && defined(_DARWIN_C_SOURCE)
static int Sn_GzipWrite( void * pStream, const char * pData, int nBytes )
{
    return gzwrite( (gzFile)pStream, pData, (unsigned)nBytes ) == nBytes ? nBytes : -1;
}
static FILE * Sn_GzipFile( gzFile pStream )
{
    return funopen( pStream, NULL, Sn_GzipWrite, NULL, NULL );
}
#else
// Standard C has no callback-backed FILE. Spool only on these platforms.
#define SN_GZIP_SPOOL
static FILE * Sn_GzipFile( gzFile pStream )
{
    (void)pStream;
    return tmpfile();
}
#endif

static int Sn_CommandWrite( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    char * pFileName;
    FILE * pFile;
    gzFile pGzip = NULL;
    int c, Status = 0, fNames = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "nh")) != EOF )
        if ( c == 'n' )
            fNames ^= 1;
        else
            goto usage;
    if ( argc - globalUtilOptind != 1 )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    pFileName = argv[globalUtilOptind];
    if ( Sn_FileHasSuffix(pFileName, ".sn") )
    {
        if ( fNames )
            goto usage;
        pFile = fopen( pFileName, "wb" );
        if ( pFile == NULL )
        {
            Abc_Print( -1, "Cannot open output file \"%s\".\n", pFileName );
            return 1;
        }
        Status = sn_design_write_binary( pFile, p->pDesign ) ? 0 : 1;
    }
    else if ( Sn_IsHdlFile(pFileName) )
    {
        if ( !sn_verilog_check_library_names(p->pDesign, p->Top, Abc_FrameReadErr(pAbc)) )
            return 1;
        if ( Sn_FileHasSuffix(pFileName, ".gz") )
        {
            pGzip = gzopen( pFileName, "wb" );
            pFile = pGzip ? Sn_GzipFile( pGzip ) : NULL;
        }
        else
            pFile = fopen( pFileName, "w" );
        if ( pFile == NULL )
        {
            if ( pGzip )
            {
                gzclose_w( pGzip );
                remove( pFileName );
            }
            Abc_Print( -1, "Cannot open output file \"%s\".\n", pFileName );
            return 1;
        }
        sn_design_write_module_verilog_with_deps_named(
            pFile, p->pDesign, p->Top, sn_name_get(&p->pDesign->names, p->Name), fNames != 0 );
        Status = ferror( pFile ) != 0;
    }
    else
    {
        Abc_Print( -1, "Output file \"%s\" should have extension .sn, .v, .sv, .v.gz, or .sv.gz.\n", pFileName );
        return 1;
    }
#ifdef SN_GZIP_SPOOL
    if ( pGzip && !Status )
    {
        char Buffer[65536];
        size_t nBytes;
        Status = fseek( pFile, 0, SEEK_SET ) != 0;
        while ( !Status && (nBytes = fread(Buffer, 1, sizeof(Buffer), pFile)) != 0 )
            Status = gzfwrite( Buffer, 1, nBytes, pGzip ) != nBytes;
        Status |= ferror( pFile ) != 0;
    }
#endif
    if ( fclose(pFile) != 0 )
        Status = 1;
    if ( pGzip && gzclose_w(pGzip) != Z_OK )
        Status = 1;
    if ( Status )
    {
        remove( pFileName );
        Abc_Print( -1, "Cannot finish writing output file \"%s\".\n", pFileName );
        return 1;
    }
    return 0;

usage:
    Abc_Print( -2, "usage: @write [-nh] <file.sn|file.v|file.sv|file.v.gz|file.sv.gz>\n" );
    Abc_Print( -2, "\t         writes the current SN design according to the file extension\n" );
    Abc_Print( -2, "\t-n      : preserve unique signal and instance names in Verilog; escape or safely rename collisions\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static int Sn_CommandPs( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    const sn_module_t * pReport;
    sn_design_mem_usage_t Mem;
    char * pModuleName = NULL;
    sn_module_id_t Report;
    size_t nObjects = 0;
    size_t i;
    int c, fDistrib = 0, fVerbose = 0, fArea = 0, fMem, fLut, fGate;
    int compact = Sn_CompactProfile(pAbc);
    char UsedMemory[32], AllocatedMemory[32];
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "Madvh")) != EOF )
    {
        switch ( c )
        {
        case 'M':
            if ( globalUtilOptind >= argc )
            {
                Abc_Print( -1, "Command line switch \"-M\" should be followed by a module name.\n" );
                goto usage;
            }
            pModuleName = argv[globalUtilOptind++];
            break;
        case 'd':
            fDistrib ^= 1;
            break;
        case 'a':
            fArea ^= 1;
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        case 'h':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    Report = pModuleName ? sn_design_find_module( p->pDesign, pModuleName ) : p->Top;
    if ( Report == SN_INVALID_ID )
    {
        Abc_Print( -1, "Cannot find module \"%s\" in the current SN design.\n", pModuleName );
        return 1;
    }
    pReport = sn_design_get_module_const( p->pDesign, Report );
    for ( i = 0; i < p->pDesign->modules.size; i++ )
        nObjects += sn_design_get_module_const( p->pDesign, (sn_module_id_t)i )->obj_types.size;
    sn_design_get_mem_usage( p->pDesign, &Mem );
    fMem = Sn_DesignHasType( p->pDesign, SN_MEM_OUT );
    fLut = Sn_DesignHasType( p->pDesign, SN_LUT );
    fGate = Sn_DesignHasType( p->pDesign, SN_GATE );
    Sn_FormatMemory( Mem.total.used_bytes, UsedMemory, sizeof(UsedMemory) );
    Sn_FormatMemory( Mem.total.allocated_bytes, AllocatedMemory, sizeof(AllocatedMemory) );
    if ( compact )
        fprintf(pAbc->Out,"[snprofile] @ps definitions=%zu objects=%zu used_bytes=%llu allocated_bytes=%llu\n",
                p->pDesign->modules.size,nObjects,(unsigned long long)Mem.total.used_bytes,
                (unsigned long long)Mem.total.allocated_bytes);
    else
        fprintf( pAbc->Out, "SN design: top = %s  modules = %zu  objects = %zu  memory = %s/%s "
                        "(used/allocated)\n",
             sn_name_get(&p->pDesign->names, pReport->name), p->pDesign->modules.size, nObjects,
             UsedMemory, AllocatedMemory );
    if ( p->pDesign->library )
    {
        sn_library_t * pLibrary = p->pDesign->library;
        fprintf( pAbc->Out, "Library: %u files, %u cells, %llu parser warnings; shared parsed library and expression storage excluded from SN memory totals.\n",
                 pLibrary->model_count, pLibrary->cell_count, (unsigned long long)sn_library_warning_count(pLibrary) );
        if ( pLibrary->compiled )
            fprintf( pAbc->Out, "Library compilation: %u cells unsupported for blasting.\n", pLibrary->unsupported_count );
    }
    if ( !compact )
    {
        if ( pModuleName )
            Sn_ModulePrintStats( pAbc->Out, pReport, fMem, fLut, fGate );
        else
        {
            fprintf( pAbc->Out, "Modules:\n" );
            for ( i = 0; i < p->pDesign->modules.size; i++ )
                Sn_ModulePrintStats( pAbc->Out, sn_design_get_module_const(p->pDesign, (sn_module_id_t)i),
                                     fMem, fLut, fGate );
        }
    }
    if ( fVerbose && !compact )
    {
        fprintf( pAbc->Out, "Hierarchy:\n" );
        sn_design_print_hierarchy( pAbc->Out, p->pDesign, Report );
    }
    if ( fDistrib )
    {
        if ( !compact ) Sn_DesignPrintBlackboxes( pAbc->Out, p->pDesign, Report );
        Sn_DesignPrintDistrib( pAbc->Out, p->pDesign, Report );
    }
    if ( fArea && !Sn_DesignPrintCellArea(pAbc->Out, p->pDesign, Report, compact) )
        return 1;
    return 0;

usage:
    Abc_Print( -2, "usage: @ps [-M module] [-advh]\n" );
    Abc_Print( -2, "\t         prints statistics for the current SN design\n" );
    Abc_Print( -2, "\t-M name : select one module and its hierarchy [default = print all module definitions]\n" );
    Abc_Print( -2, "\t-d      : print object-type and width distribution for the elaborated hierarchy\n" );
    Abc_Print( -2, "\t-a      : print physical cell counts, histogram and Liberty area (no SCL required)\n" );
    Abc_Print( -2, "\t-v      : print the hierarchy rooted at the selected module\n" );
    Abc_Print( -2, "\t          set snprofile omits named listings and cell histograms\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

static const char * Sn_BlastModeName( int Mode )
{
    if ( Mode == SN_BLAST_COMB )
        return "combinational";
    if ( Mode == SN_BLAST_TRANSITION )
        return "transition";
    return "sequential";
}

static int Sn_ManHasUserHierarchy( const Sn_Man_t * p )
{
    const sn_module_t * pTop = sn_design_get_module_const( p->pDesign, p->Top );
    size_t i;
    for ( i = 0; i < pTop->type_objects[SN_INST].size; i++ )
    {
        sn_obj_id_t Inst = sn_vec_at( sn_obj_id_t, &pTop->type_objects[SN_INST], i );
        const sn_module_t * pChild = sn_design_get_module_const( p->pDesign, sn_inst_module_id(pTop, Inst) );
        if ( !sn_module_is_technology_primitive(pChild) )
            return 1;
    }
    return 0;
}

static const char * Sn_ManBoundaryStatus( const Sn_Man_t * p )
{
    const sn_module_t * pModule;
    if ( !p->fLastBlast )
        return "unavailable (run @blast -c)";
    if ( p->LastBlastRevision != p->Revision )
        return "incompatible (SN revision changed)";
    if ( p->BlastMode != SN_BLAST_COMB )
        return "unsupported (last extraction was not combinational)";
    if ( !p->fBlasted )
        return "incompatible (saved boundary is unavailable)";
    for ( size_t i = 0; i < p->Boundary.cis.size; i++ )
        if ( sn_vec_at(sn_blast_boundary_bit_t, &p->Boundary.cis, i).kind == SN_BLAST_BOUNDARY_GATE_STATE )
            return "unsupported (sampled Liberty FF reconstruction)";
    if ( p->BlastModule != p->LastBlastModule || p->BlastName != p->LastBlastName ||
         p->BlastModule >= p->pDesign->modules.size )
        return "incompatible (extracted module identity changed)";
    pModule = sn_design_get_module_const( p->pDesign, p->BlastModule );
    if ( pModule->name != p->BlastName )
        return "incompatible (extracted module name changed)";
    if ( Sn_BoundarySignature(p) != p->BlastBoundarySignature )
        return "incompatible (saved boundary changed)";
    if ( Sn_BoundaryHasGenericMemories(&p->Boundary) )
        return "unsupported (generic memory boundary)";
    return "compatible";
}

static const char * Sn_ManPutStatus( const Sn_Man_t * p, Gia_Man_t * pGia )
{
    const char * pStatus = Sn_ManBoundaryStatus(p);
    if ( strcmp(pStatus, "compatible") )
        return pStatus;
    if ( pGia == NULL )
        return "incompatible (&-space GIA is unavailable)";
    if ( Gia_ManRegNum(pGia) != 0 )
        return "incompatible (GIA contains registers)";
    if ( (size_t)Gia_ManCiNum(pGia) != p->Boundary.cis.size ||
         (size_t)Gia_ManCoNum(pGia) != p->Boundary.cos.size )
        return "incompatible (GIA interface changed)";
    if ( Sn_GiaInterfaceSignature(pGia) != p->BlastInterfaceSignature )
        return "incompatible (GIA interface reordered or renamed)";
    if ( p->pDesign->library && Gia_ManHasCellMapping(pGia) &&
         (!p->BlastGenlibSignature || p->BlastGenlibSignature !=
            Sn_GenlibSignature((Mio_Library_t *)Abc_FrameReadLibGen())) )
        return "incompatible (mapping library changed; load @read_lib before @blast and remap)";
    return "compatible";
}

static const char * Sn_ManPutNtkStatus( const Sn_Man_t * p, Abc_Ntk_t * pNtk )
{
    const char * pStatus = Sn_ManBoundaryStatus(p);
    char Token[80];
    if ( strcmp(pStatus, "compatible") )
        return pStatus;
    if ( !pNtk )
        return "incompatible (main network is unavailable; use &put then map/amap/emap -m)";
    if ( Abc_NtkLatchNum(pNtk) || Abc_NtkBoxNum(pNtk) )
        return "incompatible (main network contains state or boxes)";
    if ( !Abc_NtkIsLogic(pNtk) || !Abc_NtkHasMapping(pNtk) || !p->pDesign->library )
        return "unsupported (main-space insertion requires library-backed cell mapping)";
    snprintf(Token, sizeof(Token), "sn-extraction-%llu", (unsigned long long)p->BlastToken);
    if ( !p->BlastToken || !pNtk->pSpec || strcmp(Token, pNtk->pSpec) )
        return "incompatible (main network is not from the current extraction)";
    if ( (size_t)Abc_NtkCiNum(pNtk) != p->Boundary.cis.size ||
         (size_t)Abc_NtkCoNum(pNtk) != p->Boundary.cos.size ||
         Sn_NtkInterfaceSignature(pNtk) != p->BlastInterfaceSignature )
        return "incompatible (main network interface changed, reordered or renamed)";
    if ( pNtk->pManFunc != Abc_FrameReadLibGen() || !p->BlastGenlibSignature ||
         p->BlastGenlibSignature != Sn_GenlibSignature((Mio_Library_t *)Abc_FrameReadLibGen()) )
        return "incompatible (main network mapping library changed)";
    return "compatible";
}

static int Sn_CommandStitch( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    Gia_Man_t * pGia, * pResult;
    const char * pReason;
    int CycleCi, NonCanonical, Duplicates;
    (void)argv;
    if ( argc != 1 )
    {
        Abc_Print( -2, "usage: @stitch\njoins LOOP wires in the current @blast -c -f proof AIG; "
                      "refuses observable cycles; state/macro cuts remain. Run @blast again before @put.\n" );
        return 1;
    }
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan(pAbc);
    pGia = Abc_FrameReadGia(pAbc);
    pReason = Sn_ManPutStatus(p, pGia);
    if ( strcmp(pReason, "compatible") )
    {
        Abc_Print( -1, "Cannot @stitch: %s.\n", pReason );
        return 1;
    }
    pResult = sn_gia_stitch_loops(pGia, &p->Boundary, &pReason, &CycleCi);
    if ( !pResult )
    {
        Abc_Print( -1, "Cannot @stitch: %s.\n", pReason );
        if ( CycleCi >= 0 && pGia->vNamesIn )
            Abc_Print( -1, "Cycle includes LOOP boundary %s.\n", (char *)Vec_PtrEntry(pGia->vNamesIn, CycleCi) );
        return 1;
    }
    // Recompute canonical names without the deleted endpoints: otherwise a
    // removed LOOP can leave a spurious '#2' suffix on a surviving PO.
    Sn_CommandGiaSetNames(pResult, p, 1, &NonCanonical, &Duplicates);
    Abc_Print( 1, "Joined %d LOOP bits: proof boundary %d CIs / %d COs; "
                  "state and opaque cuts remain independent.\n",
               Gia_ManCiNum(pGia) - Gia_ManCiNum(pResult), Gia_ManCiNum(pResult), Gia_ManCoNum(pResult) );
    Abc_FrameUpdateGia(pAbc, pResult);
    p->fBlasted = 0; // The proof interface deliberately cannot be reinserted.
    p->fLastBlast = 0;
    p->pLastAnalysis = "LOOP-stitched proof relation";
    return 0;
}

static int Sn_CommandStatus( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Sn_Man_t * p;
    Gia_Man_t * pGia;
    const char * pTopName;
    int c;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "h")) != EOF )
        goto usage;
    if ( argc != globalUtilOptind )
        goto usage;
    if ( !Sn_CommandCheckDesign(pAbc) )
        return 1;
    p = Sn_AbcGetMan( pAbc );
    pGia = Abc_FrameReadGia( pAbc );
    pTopName = sn_name_get( &p->pDesign->names, sn_design_get_module_const(p->pDesign, p->Top)->name );
    fprintf( pAbc->Out, "SN design       : %s\n", sn_name_get(&p->pDesign->names, p->Name) );
    fprintf( pAbc->Out, "SN revision     : %llu\n", p->Revision );
    fprintf( pAbc->Out, "Top module      : %s\n", pTopName );
    fprintf( pAbc->Out, "Technology      : %s\n", p->Technology == SN_COMMAND_TECH_XILINX_ULTRASCALE ?
             "xilinx-ultrascale+" : "generic" );
    fprintf( pAbc->Out, "Hierarchy       : %s\n", Sn_ManHasUserHierarchy(p) ? "hierarchical" : "flat" );
    if ( p->pDesign->library )
        fprintf( pAbc->Out, "Liberty warnings: %llu\n",
                 (unsigned long long)sn_library_warning_count(p->pDesign->library) );
    if ( p->fLastBlast )
    {
        fprintf( pAbc->Out, "Last extraction : %s, module %s, revision %llu\n",
                 Sn_BlastModeName(p->BlastMode), sn_name_get(&p->pDesign->names, p->LastBlastName),
                 p->LastBlastRevision );
        fprintf( pAbc->Out, "Boundary hash   : 0x%016llx\n",
                 (unsigned long long)p->BlastBoundarySignature );
    }
    else if ( p->pLastAnalysis )
        fprintf( pAbc->Out, "Last extraction : %s (analysis only; no reinsertion boundary)\n", p->pLastAnalysis );
    else
        fprintf( pAbc->Out, "Last extraction : none\n" );
    if ( pGia )
        fprintf( pAbc->Out, "&-space GIA     : %d inputs, %d outputs, %d flops, %d ANDs\n",
                 Gia_ManPiNum(pGia), Gia_ManPoNum(pGia), Gia_ManRegNum(pGia), Gia_ManAndNum(pGia) );
    else
        fprintf( pAbc->Out, "&-space GIA     : none\n" );
    fprintf( pAbc->Out, "@put status     : %s\n", Sn_ManPutStatus(p, pGia) );
    fprintf( pAbc->Out, "@put -n status  : %s\n", Sn_ManPutNtkStatus(p, Abc_FrameReadNtk(pAbc)) );
    return 0;

usage:
    Abc_Print( -2, "usage: @status [-h]\n" );
    Abc_Print( -2, "\t         prints SN, saved @blast boundary, and current &-space GIA state\n" );
    Abc_Print( -2, "\t-h      : print the command usage\n" );
    return 1;
}

ABC_NAMESPACE_IMPL_END
