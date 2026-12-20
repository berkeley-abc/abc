/**CFile****************************************************************

  FileName    [emap.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Multi-output gate mapper.]

  Synopsis    [ABC command entry points.]

***********************************************************************/

#include "emap.h"

#include "base/abc/abc.h"
#include "base/cmd/cmd.h"
#include "misc/extra/extra.h"
#include <errno.h>
#include <float.h>
#include <stdlib.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Starts the package.]

***********************************************************************/
void Emap_Init( Abc_Frame_t * pAbc )
{
    Cmd_CommandAdd( pAbc, "SC mapping", "emap", Emap_Command, 1 );
}

/**Function*************************************************************

  Synopsis    [Stops the package.]

***********************************************************************/
void Emap_End( Abc_Frame_t * pAbc )
{
    (void)pAbc;
}

/**Function*************************************************************

  Synopsis    [Counts physical two-output gates represented as twin gates.]

***********************************************************************/
static int Emap_CommandCountMogPairs( Mio_Library_t * pLib )
{
    Mio_Gate_t * pGate;
    int nTwinOutputs = 0;
    if ( pLib == NULL )
        return 0;
    Mio_LibraryForEachGate( pLib, pGate )
        nTwinOutputs += (Mio_GateReadTwin(pGate) != NULL);
    return nTwinOutputs / 2;
}

/**Function*************************************************************

  Synopsis    [Sets the default mapping parameters.]

***********************************************************************/
static void Emap_CommandSetDefaultPars( Emap_Par_t * pPars )
{
    memset( pPars, 0, sizeof(Emap_Par_t) );
    pPars->nCutNum     = 16;
    pPars->nFlowRounds = 2;
    pPars->nAreaRounds = 4;
    pPars->fUseMogs    = 1;
    pPars->fNldm       = 1;
    pPars->nPropBudget = 2000;
}

/**Function*************************************************************

  Synopsis    [Maps a combinational AIG into single- and two-output cells.]

***********************************************************************/
int Emap_Command( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Abc_Ntk_t * pNtk = Abc_FrameReadNtk(pAbc);
    Mio_Library_t * pLib = (Mio_Library_t *)Abc_FrameReadLibGen();
    Abc_Ntk_t * pNtkRes;
    Emap_Par_t Pars, * pPars = &Pars;
    FILE * pErr = Abc_FrameReadErr( pAbc );
    int c;

    Emap_CommandSetDefaultPars( pPars );
    Extra_UtilGetoptReset();
    while ( ( c = Extra_UtilGetopt( argc, argv, "CFADBamNovh?" ) ) != EOF )
    {
        switch ( c )
        {
        case 'C':
        case 'F':
        case 'A':
        case 'B':
        {
            int Min = c == 'C', Max = c == 'C' ? EMAP_MAX_CUTS : c == 'B' ? INT_MAX : EMAP_MAX_ROUNDS;
            const char * pArg = globalUtilOptind < argc ? argv[globalUtilOptind++] : "";
            char * pEnd;
            long Value;
            errno = 0;
            Value = strtol( pArg, &pEnd, 10 );
            if ( pEnd == pArg || *pEnd || errno == ERANGE || Value < Min || Value > Max )
            {
                fprintf( pErr, "Switch \"-%c\" requires an integer in [%d, %d].\n", c, Min, Max );
                goto usage;
            }
            if ( c == 'C' )      pPars->nCutNum     = (int)Value;
            else if ( c == 'F' ) pPars->nFlowRounds = (int)Value;
            else if ( c == 'A' ) pPars->nAreaRounds = (int)Value;
            else                 pPars->nPropBudget = (int)Value;
            break;
        }
        case 'D':
        {
            const char * pArg = globalUtilOptind < argc ? argv[globalUtilOptind++] : "";
            char * pEnd;
            double Delay;
            errno = 0;
            Delay = strtod( pArg, &pEnd );
            if ( pEnd == pArg || *pEnd || errno == ERANGE ||
                 !(Delay >= 0 && Delay <= FLT_MAX) || (Delay > 0 && (float)Delay == 0) )
            {
                fprintf( pErr, "Switch \"-D\" requires a finite nonnegative delay.\n" );
                goto usage;
            }
            pPars->DelayTarget = (float)Delay;
            break;
        }
        case 'a':
            pPars->fAreaMode ^= 1;
            break;
        case 'm':
            pPars->fUseMogs ^= 1;
            break;
        case 'N':
            pPars->fNldm ^= 1;
            break;
        case 'o':
            pPars->fLegacy ^= 1;
            break;
        case 'v':
            pPars->fVerbose ^= 1;
            break;
        case 'h':
        case '?':
        default:
            goto usage;
        }
    }
    if ( argc != globalUtilOptind )
        goto usage;

    if ( pNtk == NULL )
    {
        fprintf( pErr, "There is no current network.\n" );
        return 1;
    }
    if ( pLib == NULL )
    {
        fprintf( pErr, "There is no current GENLIB library. Use read_genlib/read_lib first.\n" );
        return 1;
    }
    if ( !Abc_NtkIsStrash(pNtk) )
    {
        fprintf( pErr, "The current network is not an AIG. Run strash first.\n" );
        return 1;
    }
    if ( Abc_NtkBoxNum(pNtk) > 0 )
    {
        fprintf( pErr, "The current network has latches or boxes; emap maps combinational AIGs only.\n" );
        return 1;
    }

    if ( pPars->fVerbose )
    {
        FILE * pOut = Abc_FrameReadOut( pAbc );
        int nMogPairs = pPars->fUseMogs ? Emap_CommandCountMogPairs( pLib ) : 0;
        fprintf( pOut, "ABC-native emap setup: PI = %d  PO = %d  AND = %d\n",
            Abc_NtkPiNum(pNtk), Abc_NtkPoNum(pNtk), Abc_NtkNodeNum(pNtk) );
        fprintf( pOut, "GENLIB \"%s\": gates = %d  MOG pairs = %d  MOG use = %s  mode = %s%s\n",
            Mio_LibraryReadName(pLib), Mio_LibraryReadGateNum(pLib), nMogPairs, pPars->fUseMogs ? "yes" : "no",
            pPars->fAreaMode ? "area" : "delay", pPars->fLegacy ? "  (original implementation)" : "" );
    }

    if ( pPars->fLegacy )
        pNtkRes = Emap_ManMapAigStructural( pNtk, pLib, pPars->fUseMogs, pPars->fAreaMode, pPars->fVerbose );
    else
        pNtkRes = Emap_ManMapNew( pNtk, pLib, pPars );
    if ( pNtkRes == NULL )
    {
        fprintf( pErr, "Mapping with emap has failed.\n" );
        return 1;
    }

    Abc_FrameReplaceCurrentNetwork( pAbc, pNtkRes );
    return 0;

usage:
    Emap_CommandSetDefaultPars( pPars );
    fprintf( pErr, "usage: emap [-CFAB <num>] [-D <num>] [-amNovh?]\n" );
    fprintf( pErr, "\t           maps a combinational AIG using the current GENLIB or Liberty library\n" );
    fprintf( pErr, "\t-C <num> : maximum priority cuts per node [default = %d]\n", pPars->nCutNum );
    fprintf( pErr, "\t-F <num> : area-flow rounds per stage [default = %d]\n", pPars->nFlowRounds );
    fprintf( pErr, "\t-A <num> : exact-area rounds per stage [default = %d]\n", pPars->nAreaRounds );
    fprintf( pErr, "\t           NLDM delay mode may run up to three times these round counts\n" );
    fprintf( pErr, "\t-B <num> : timing updates per AIG node per round (0 = unlimited) [default = %d]\n", pPars->nPropBudget );
    fprintf( pErr, "\t-D <num> : common delay target (0 = automatic) [default = %.2f]\n", pPars->DelayTarget );
    fprintf( pErr, "\t           uses ps with NLDM, GENLIB delay units otherwise; no wire load\n" );
    fprintf( pErr, "\t           BLIF port timing is preserved but not used during mapping\n" );
    fprintf( pErr, "\t-a       : toggle area mode without delay constraints [default = %s]\n", pPars->fAreaMode ? "yes" : "no" );
    fprintf( pErr, "\t-m       : toggle use of two-output cells [default = %s]\n", pPars->fUseMogs ? "yes" : "no" );
    fprintf( pErr, "\t-N       : toggle NLDM timing when Liberty tables are available [default = %s]\n", pPars->fNldm ? "yes" : "no" );
    fprintf( pErr, "\t-o       : toggle original mapper (ignores -CFABDN) [default = %s]\n", pPars->fLegacy ? "yes" : "no" );
    fprintf( pErr, "\t-v       : toggle verbose output [default = %s]\n", pPars->fVerbose ? "yes" : "no" );
    fprintf( pErr, "\t-h, -?   : print the command summary\n\n" );
    fprintf( pErr, "\tExample: read_lib cells.lib; read design.aig; emap -D 500; topo; stime\n\n" );
    fprintf( pErr, "\tThe new ABC mapper was developed by Tharaka Sampath of Tampere University, Finland.\n\n" );
    fprintf( pErr, "\tThe mapper is inspired by \"emap\" in Mockturtle developed by Alessandro Tempia Calvino\n" );
    fprintf( pErr, "\tavailable at https://mockturtle.readthedocs.io/en/latest/algorithms/mapper.html\n" );
    fprintf( pErr, "\tand described in A. T. Calvino and G. De Micheli, \"Technology mapping using multi-output\n" );
    fprintf( pErr, "\tlibrary cells\", Proc. ICCAD\'23, https://aletempiac.github.io/publication/2023_006\n" );
    return 1;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
