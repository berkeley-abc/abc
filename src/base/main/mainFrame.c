/**CFile****************************************************************

  FileName    [mainFrame.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [The main package.]

  Synopsis    [The global framework resides in this file.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: mainFrame.c,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include "base/abc/abc.h"
#include "mainInt.h"
#include "bool/dec/dec.h"
#include "map/if/if.h"
#include "aig/aig/aig.h"
#include "opt/dar/dar.h"
#include "aig/miniaig/ndr.h"
#include "misc/util/abc_io.h"
#include <errno.h>

#ifdef ABC_USE_CUDD
#include "bdd/extrab/extraBdd.h"
#endif

ABC_NAMESPACE_IMPL_START


////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

static ABC_THREAD_LOCAL Abc_Frame_t * s_GlobalFrame = NULL;

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [APIs to access parameters in the flobal frame.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Vec_Ptr_t * Abc_FrameReadStore()                             { return s_GlobalFrame->vStore;       } 
int         Abc_FrameReadStoreSize()                         { return Vec_PtrSize(s_GlobalFrame->vStore); }
void *      Abc_FrameReadLibLut()                            { return s_GlobalFrame->pLibLut[0];   } 
void *      Abc_FrameReadLibLutI( int i )                    { return s_GlobalFrame->pLibLut[i];   } 
void *      Abc_FrameReadLibCell()                           { return s_GlobalFrame->pLibCell;   } 
void *      Abc_FrameReadLibBox()                            { return s_GlobalFrame->pLibBox;      } 
void *      Abc_FrameReadLibGen()                            { return s_GlobalFrame->pLibGen;      } 
void *      Abc_FrameReadLibGen2()                           { return s_GlobalFrame->pLibGen2;     } 
void *      Abc_FrameReadLibSuper()                          { return s_GlobalFrame->pLibSuper;    } 
void *      Abc_FrameReadLibScl()                            { return s_GlobalFrame->pLibScl;      } 
#ifdef ABC_USE_CUDD
void *      Abc_FrameReadManDd()                             { if ( s_GlobalFrame->dd == NULL )      s_GlobalFrame->dd = Cudd_Init( 0, 0, CUDD_UNIQUE_SLOTS, CUDD_CACHE_SLOTS, 0 );  return s_GlobalFrame->dd;      } 
#endif
void *      Abc_FrameReadManDec()                            { if ( s_GlobalFrame->pManDec == NULL ) s_GlobalFrame->pManDec = Dec_ManStart();                                        return s_GlobalFrame->pManDec; } 
void *      Abc_FrameReadManDsd()                            { return s_GlobalFrame->pManDsd;      } 
void *      Abc_FrameReadManDsd2()                           { return s_GlobalFrame->pManDsd2;     }
void *      Abc_FrameReadManDar()
{
    if ( !s_GlobalFrame->pManDar && s_GlobalFrame->fSolverChild )
        s_GlobalFrame->pManDar = Dar_LibRead();
    return s_GlobalFrame->pManDar;
}
void *      Abc_FrameReadManCnf()                            { return s_GlobalFrame->pManCnf;      }
void *      Abc_FrameReadManAigR()                           { return s_GlobalFrame->pManAigR;     }
void *      Abc_FrameReadManNpn()                            { return s_GlobalFrame->pManNpn;      }
void *      Abc_FrameReadManSdm()                            { return s_GlobalFrame->pManSdm;      }
void *      Abc_FrameReadManLms()                            { return s_GlobalFrame->pManLms;      }
void *      Abc_FrameReadManBest()                           { return s_GlobalFrame->pManBest;     }
char *      Abc_FrameReadFlag( char * pFlag )                { return Cmd_FlagReadByName( s_GlobalFrame, pFlag );   }
Vec_Ptr_t * Abc_FrameReadSignalNames()                       { return s_GlobalFrame->vSignalNames; }
char *      Abc_FrameReadSpecName()                          { return s_GlobalFrame->pSpecName;    }

int         Abc_FrameReadBmcFrames( Abc_Frame_t * p )        { return p->nFrames;      }
int         Abc_FrameReadProbStatus( Abc_Frame_t * p )       { return p->Status;       }
void *      Abc_FrameReadCex( Abc_Frame_t * p )              { return p->pCex;         }
Vec_Ptr_t * Abc_FrameReadCexVec( Abc_Frame_t * p )           { return p->vCexVec;      }
Vec_Int_t * Abc_FrameReadStatusVec( Abc_Frame_t * p )        { return p->vStatuses;    }
Vec_Ptr_t * Abc_FrameReadPoEquivs( Abc_Frame_t * p )         { return p->vPoEquivs;    }
Vec_Int_t * Abc_FrameReadPoStatuses( Abc_Frame_t * p )       { return p->vStatuses;    }
Vec_Int_t * Abc_FrameReadObjIds( Abc_Frame_t * p )           { return p->vAbcObjIds;   }
Abc_Nam_t * Abc_FrameReadJsonStrs( Abc_Frame_t * p )         { return p->pJsonStrs;    }
Vec_Wec_t * Abc_FrameReadJsonObjs( Abc_Frame_t * p )         { return p->vJsonObjs;    }
       
int         Abc_FrameReadCexPiNum( Abc_Frame_t * p )         { return p->pCex->nPis;   }
int         Abc_FrameReadCexRegNum( Abc_Frame_t * p )        { return p->pCex->nRegs;  }
int         Abc_FrameReadCexPo( Abc_Frame_t * p )            { return p->pCex->iPo;    }
int         Abc_FrameReadCexFrame( Abc_Frame_t * p )         { return p->pCex->iFrame; }

void        Abc_FrameInputNdr( Abc_Frame_t * pAbc, void * pData ) { Ndr_Delete(pAbc->pNdr); pAbc->pNdr = pData;                        }
void *      Abc_FrameOutputNdr( Abc_Frame_t * pAbc )         { void * pData = pAbc->pNdr; pAbc->pNdr = NULL; return pData;             }
int *       Abc_FrameOutputNdrArray( Abc_Frame_t * pAbc )    { int * pArray = pAbc->pNdrArray; pAbc->pNdrArray = NULL; return pArray;  }

void        Abc_FrameSetLibLut( void * pLib )                { s_GlobalFrame->pLibLut[0]= pLib;    } 
void        Abc_FrameSetLibLutI( void * pLib, int i )        { s_GlobalFrame->pLibLut[i]= pLib;    } 
void        Abc_FrameSetLibCell( void * pLib )               { s_GlobalFrame->pLibCell  = pLib;    } 
void        Abc_FrameSetLibBox( void * pLib )                { s_GlobalFrame->pLibBox   = pLib;    } 
void        Abc_FrameSetLibGen( void * pLib )                { s_GlobalFrame->pLibGen   = pLib;    } 
void        Abc_FrameSetLibGen2( void * pLib )               { s_GlobalFrame->pLibGen2  = pLib;    } 
void        Abc_FrameSetLibSuper( void * pLib )              { s_GlobalFrame->pLibSuper = pLib;    } 
void        Abc_FrameSetFlag( char * pFlag, char * pValue )  { Cmd_FlagUpdateValue( s_GlobalFrame, pFlag, pValue );               } 
void        Abc_FrameSetCex( Abc_Cex_t * pCex )              { ABC_FREE( s_GlobalFrame->pCex ); s_GlobalFrame->pCex = pCex;       }
void        Abc_FrameSetNFrames( int nFrames )               { ABC_FREE( s_GlobalFrame->pCex ); s_GlobalFrame->nFrames = nFrames; }
void        Abc_FrameSetStatus( int Status )                 { ABC_FREE( s_GlobalFrame->pCex ); s_GlobalFrame->Status = Status;   }
void        Abc_FrameSetManDsd( void * pMan )                { if (s_GlobalFrame->pManDsd  && s_GlobalFrame->pManDsd  != pMan) If_DsdManFree((If_DsdMan_t *)s_GlobalFrame->pManDsd,  0); s_GlobalFrame->pManDsd = pMan;  }
void        Abc_FrameSetManDsd2( void * pMan )               { if (s_GlobalFrame->pManDsd2 && s_GlobalFrame->pManDsd2 != pMan) If_DsdManFree((If_DsdMan_t *)s_GlobalFrame->pManDsd2, 0); s_GlobalFrame->pManDsd2 = pMan; }
void        Abc_FrameSetManDar( void * pMan )                { s_GlobalFrame->pManDar = pMan; }
void        Abc_FrameSetManCnf( void * pMan )                { s_GlobalFrame->pManCnf = pMan; }
void        Abc_FrameSetManAigR( void * pMan )               { s_GlobalFrame->pManAigR = pMan; }
void        Abc_FrameSetManNpn( void * pMan )                { s_GlobalFrame->pManNpn = pMan; }
void        Abc_FrameSetManSdm( void * pMan )                { s_GlobalFrame->pManSdm = pMan; }
void        Abc_FrameSetManLms( void * pMan )                { s_GlobalFrame->pManLms = pMan; }
void        Abc_FrameSetManBest( void * pMan )               { s_GlobalFrame->pManBest = pMan; }
void        Abc_FrameSetInv( Vec_Int_t * vInv )              { Vec_IntFreeP(&s_GlobalFrame->pAbcWlcInv); s_GlobalFrame->pAbcWlcInv = vInv; }
void        Abc_FrameSetJsonStrs( Abc_Nam_t * pStrs )        { Abc_NamDeref( s_GlobalFrame->pJsonStrs ); s_GlobalFrame->pJsonStrs = pStrs; }
void        Abc_FrameSetJsonObjs( Vec_Wec_t * vObjs )        { Vec_WecFreeP(&s_GlobalFrame->vJsonObjs ); s_GlobalFrame->vJsonObjs = vObjs; }
void        Abc_FrameSetSignalNames( Vec_Ptr_t * vNames )    { if ( s_GlobalFrame->vSignalNames ) Vec_PtrFreeFree( s_GlobalFrame->vSignalNames ); s_GlobalFrame->vSignalNames = vNames; }
void        Abc_FrameSetSpecName( char * pFileName )         { ABC_FREE( s_GlobalFrame->pSpecName ); s_GlobalFrame->pSpecName = pFileName; }

int         Abc_FrameIsBatchMode()                           { return s_GlobalFrame ? s_GlobalFrame->fBatchMode : 0;              } 
void        Abc_FrameSetBatchMode( int Mode )                { if ( s_GlobalFrame ) s_GlobalFrame->fBatchMode = Mode;             } 

int         Abc_FrameIsBridgeMode()                          { return s_GlobalFrame ? s_GlobalFrame->fBridgeMode : 0;             } 
void        Abc_FrameSetBridgeMode()
{
    if ( s_GlobalFrame && s_GlobalFrame->pLog )
        fprintf( s_GlobalFrame->Err, "Cannot enable bridge mode for a captured frame.\n" );
    else if ( s_GlobalFrame )
        s_GlobalFrame->fBridgeMode = 1;
}

char *      Abc_FrameReadDrivingCell()                       { return s_GlobalFrame->pDrivingCell;    }              
float       Abc_FrameReadMaxLoad()                           { return s_GlobalFrame->MaxLoad;         }      
void        Abc_FrameSetDrivingCell( char * pName )          { ABC_FREE(s_GlobalFrame->pDrivingCell); s_GlobalFrame->pDrivingCell   = pName; }      
void        Abc_FrameSetMaxLoad( float Load )                { s_GlobalFrame->MaxLoad = Load;         }      

int *       Abc_FrameReadArrayMapping( Abc_Frame_t * pAbc )  { return pAbc->pArray;                                            }
void        Abc_FrameSetArrayMapping( int * p )              { ABC_FREE( s_GlobalFrame->pArray ); s_GlobalFrame->pArray = p;   }      

int *       Abc_FrameReadBoxes( Abc_Frame_t * pAbc )         { return pAbc->pBoxes;                                            }
void        Abc_FrameSetBoxes( int * p )                     { ABC_FREE( s_GlobalFrame->pBoxes ); s_GlobalFrame->pBoxes = p;   }      

/**Function*************************************************************

  Synopsis    [Returns 1 if the flag is enabled without value or with value 1.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_FrameIsFlagEnabled( char * pFlag )
{
    char * pValue;
    // if flag is not defined, it is not enabled
    pValue = Abc_FrameReadFlag( pFlag );
    if ( pValue == NULL )
        return 0;
    // if flag is defined but value is not empty (no parameter) or "1", it is not enabled
    if ( strcmp(pValue, "") && strcmp(pValue, "1") )
        return 0;
    return 1;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Frame_t * Abc_FrameAllocate()
{
    Abc_Frame_t * p;
    extern void define_cube_size( int n );
    extern void set_espresso_flags();
    // allocate and clean
    p = ABC_CALLOC( Abc_Frame_t, 1 );
    // get version
    p->sVersion = Abc_UtilsGetVersion( p );
    // set streams
    p->Err = stderr;
    p->Out = stdout;
    p->Hst = NULL;
    p->Status     = -1;
    p->nFrames    = -1;
    // set the starting step
    p->nSteps     =  1;
    p->fBatchMode =  0;
    // networks to be used by choice
    p->vStore = Vec_PtrAlloc( 16 );
    p->vAbcObjIds = Vec_IntAlloc( 0 );
    // initialize decomposition manager
//    define_cube_size(20);
//    set_espresso_flags();
    // initialize the trace manager
//    Abc_HManStart();
    p->vPlugInComBinPairs = Vec_PtrAlloc( 100 );
    return p;
}


/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameDeallocate( Abc_Frame_t * p )
{
    extern void undefine_cube_size();
//    extern void Ivy_TruthManStop();
//    Abc_HManStop();
//    undefine_cube_size();
//    Ivy_TruthManStop();
    if ( p->vAbcObjIds)  Vec_IntFree( p->vAbcObjIds );
    if ( p->vCexVec   )  Vec_PtrFreeFree( p->vCexVec );
    if ( p->vPoEquivs )  Vec_VecFree( (Vec_Vec_t *)p->vPoEquivs );
    if ( p->vStatuses )  Vec_IntFree( p->vStatuses );
    if ( p->pManDec   )  Dec_ManStop( (Dec_Man_t *)p->pManDec );
#ifdef ABC_USE_CUDD
    if ( p->dd        )  Extra_StopManager( p->dd );
#endif
    if ( p->vStore    )  Vec_PtrFree( p->vStore );
    if ( p->pSave1    )  Aig_ManStop( (Aig_Man_t *)p->pSave1 );
    if ( p->pSave2    )  Aig_ManStop( (Aig_Man_t *)p->pSave2 );
    if ( p->pSave3    )  Aig_ManStop( (Aig_Man_t *)p->pSave3 );
    if ( p->pSave4    )  Aig_ManStop( (Aig_Man_t *)p->pSave4 );
    if ( p->pManDsd   )  If_DsdManFree( (If_DsdMan_t *)p->pManDsd, 0 );
    if ( p->pManDsd2  )  If_DsdManFree( (If_DsdMan_t *)p->pManDsd2, 0 );
    if ( p->pNtkBackup)  Abc_NtkDelete( p->pNtkBackup );
    if ( p->vPlugInComBinPairs ) 
    {
        char * pTemp;
        int i;
        Vec_PtrForEachEntry( char *, p->vPlugInComBinPairs, pTemp, i )
            ABC_FREE( pTemp );
        Vec_PtrFree( p->vPlugInComBinPairs );
    }
    Vec_IntFreeP( &p->vIndFlops );
    Vec_PtrFreeP( &p->vLTLProperties_global );
    if ( p->vSignalNames )
    Vec_PtrFreeFree( p->vSignalNames );
    ABC_FREE( p->pSpecName );
    Abc_FrameDeleteAllNetworks( p );
    ABC_FREE( p->pDrivingCell );
    ABC_FREE( p->pCex2 );
    ABC_FREE( p->pCex );
    Vec_IntFreeP( &p->pAbcWlcInv );
    Abc_NamDeref( p->pJsonStrs );
    Vec_WecFreeP( &p->vJsonObjs );
    Ndr_Delete( p->pNdr );
    ABC_FREE( p->pNdrArray );
    Abc_FrameStoreStop( p );

    Gia_ManStopP( &p->pGiaMiniAig );
    Gia_ManStopP( &p->pGiaMiniLut );
    Vec_IntFreeP( &p->vCopyMiniAig );
    Vec_IntFreeP( &p->vCopyMiniLut );
    ABC_FREE( p->pArray );
    ABC_FREE( p->pBoxes );
    

    if ( p->pLog )
        fclose( p->pLog );
    if ( s_GlobalFrame == p )
        s_GlobalFrame = NULL;
    ABC_FREE( p );
}


/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameRestart( Abc_Frame_t * p )
{
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameClearVerifStatus( Abc_Frame_t * p )
{
    p->nFrames = -1;
    p->Status  = -1;
    ABC_FREE( p->pCex );
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_FrameShowProgress( Abc_Frame_t * p )
{
    return Abc_FrameIsFlagEnabled( "progressbar" );
}


/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Ntk_t * Abc_FrameReadNtk( Abc_Frame_t * p )
{
    return p->pNtkCur;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Gia_Man_t * Abc_FrameReadGia( Abc_Frame_t * p )
{
    return p->pGia;
}

/**Function*************************************************************

  Synopsis    [Borrows the current vector of level-indexed AIG witnesses.]

  Description [The frame owns both the vector and its non-NULL entries.
  Abc_FrameReadGiasLutSize gives the LUT width for mapped levels, or zero
  when the vector uses AND levels. Standard-cell witnesses are packed in
  increasing pin delay and use -1.]

***********************************************************************/
Vec_Ptr_t * Abc_FrameReadGias( Abc_Frame_t * p )
{
    return p->pGias;
}

/**Function*************************************************************

  Synopsis    [Returns LUT width, zero for AND levels, or -1 for cell delays.]

***********************************************************************/
int Abc_FrameReadGiasLutSize( Abc_Frame_t * p )
{
    return p->nGiasLutSize;
}

/**Function*************************************************************

  Synopsis    [Returns the cell witness library signature, or zero for AIGs and LUTs.]

***********************************************************************/
word Abc_FrameReadGiasLibSignature( Abc_Frame_t * p )
{
    return p->GiasLibSignature;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
FILE * Abc_FrameReadOut( Abc_Frame_t * p )
{
    return p->Out;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
FILE * Abc_FrameReadErr( Abc_Frame_t * p )
{
    return p->Err;
}

/**Function*************************************************************

  Synopsis    [Copies a quiescent log without changing its write position.]

***********************************************************************/
int Abc_FrameCopyLog( Abc_Frame_t * p, FILE * pFile )
{
    char Buffer[4096];
    fpos_t Pos;
    size_t nBytes;
    int fOk = 1;
    if ( p == NULL || p->pLog == NULL || pFile == NULL || pFile == p->pLog )
    {
        errno = EINVAL;
        return 0;
    }
    if ( (fflush)(p->pLog) || fgetpos(p->pLog, &Pos) || fseek(p->pLog, 0, SEEK_SET) )
        return 0;
    while ( (nBytes = fread(Buffer, 1, sizeof(Buffer), p->pLog)) != 0 )
        if ( (fwrite)(Buffer, 1, nBytes, pFile) != nBytes )
        {
            fOk = 0;
            break;
        }
    if ( ferror(p->pLog) || (fflush)(pFile) )
        fOk = 0;
    if ( fsetpos(p->pLog, &Pos) )
        fOk = 0;
    return fOk;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_FrameReadMode( Abc_Frame_t * p )
{
    int fShortNames;
    char * pValue;
    pValue = Cmd_FlagReadByName( p, "namemode" );
    if ( pValue == NULL )
        fShortNames = 0;
    else 
        fShortNames = atoi(pValue);
    return fShortNames;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_FrameSetMode( Abc_Frame_t * p, int fNameMode )
{
    char Buffer[2];
    int fNameModeOld;
    fNameModeOld = Abc_FrameReadMode( p );
    Buffer[0] = '0' + fNameMode;
    Buffer[1] = 0;
    Cmd_FlagUpdateValue( p, "namemode", (char *)Buffer );
    return fNameModeOld;
}


/**Function*************************************************************

  Synopsis    [Sets the given network to be the current one.]

  Description [Takes the network and makes it the current network.
  The previous current network is attached to the given network as 
  a backup copy. In the stack of backup networks contains too many
  networks (defined by the paramater "savesteps"), the bottom
  most network is deleted.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameSetCurrentNetwork( Abc_Frame_t * p, Abc_Ntk_t * pNtkNew )
{
    Abc_Ntk_t * pNtk, * pNtk2, * pNtk3;
    int nNetsPresent;
    int nNetsToSave;
    char * pValue;

    if ( p->pNtkCur == pNtkNew )
        return;

    // link it to the previous network
    Abc_NtkSetBackup( pNtkNew, p->pNtkCur );
    // set the step of this network
    Abc_NtkSetStep( pNtkNew, ++p->nSteps );
    // set this network to be the current network
    p->pNtkCur = pNtkNew;

    // remove any extra network that may happen to be in the stack
    pValue = Cmd_FlagReadByName( p, "savesteps" );
    // if the value of steps to save is not set, assume 1-level undo
    if ( pValue == NULL )
        nNetsToSave = 1;
    else 
        nNetsToSave = atoi(pValue);
    
    // count the network, remember the last one, and the one before the last one
    nNetsPresent = 0;
    pNtk2 = pNtk3 = NULL;
    for ( pNtk = p->pNtkCur; pNtk; pNtk = Abc_NtkBackup(pNtk2) )
    {
        nNetsPresent++;
        pNtk3 = pNtk2;
        pNtk2 = pNtk;
    }

    // remove the earliest backup network if it is more steps away than we store
    if ( nNetsPresent - 1 > nNetsToSave )
    { // delete the last network
        Abc_NtkDelete( pNtk2 );
        // clean the pointer of the network before the last one
        Abc_NtkSetBackup( pNtk3, NULL );
    }
}

/**Function*************************************************************

  Synopsis    [This procedure swaps the current and the backup network.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameSwapCurrentAndBackup( Abc_Frame_t * p )
{
    Abc_Ntk_t * pNtkCur, * pNtkBack, * pNtkBack2;
    int iStepCur, iStepBack;

    pNtkCur  = p->pNtkCur;
    pNtkBack = Abc_NtkBackup( pNtkCur );
    iStepCur = Abc_NtkStep  ( pNtkCur );

    // if there is no backup nothing to reset
    if ( pNtkBack == NULL )
        return;

    // remember the backup of the backup
    pNtkBack2 = Abc_NtkBackup( pNtkBack );
    iStepBack = Abc_NtkStep  ( pNtkBack );

    // set pNtkCur to be the next after the backup's backup
    Abc_NtkSetBackup( pNtkCur, pNtkBack2 );
    Abc_NtkSetStep  ( pNtkCur, iStepBack );

    // set pNtkCur to be the next after the backup
    Abc_NtkSetBackup( pNtkBack, pNtkCur );
    Abc_NtkSetStep  ( pNtkBack, iStepCur );

    // set the current network
    p->pNtkCur = pNtkBack;
}


/**Function*************************************************************

  Synopsis    [Replaces the current network by the given one.]

  Description [This procedure does not modify the stack of saved
  networks.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameReplaceCurrentNetwork( Abc_Frame_t * p, Abc_Ntk_t * pNtk )
{
    if ( pNtk == NULL )
        return;

    if ( Abc_NtkPoNum(pNtk) == 0 )
        Abc_Print( 0, "The current network has no primary outputs. Some commands may not work correctly.\n" );

    // transfer the parameters to the new network
    if ( p->pNtkCur && Abc_FrameIsFlagEnabled( "backup" ) )
    {
        Abc_NtkSetBackup( pNtk, Abc_NtkBackup(p->pNtkCur) );
        Abc_NtkSetStep( pNtk, Abc_NtkStep(p->pNtkCur) );
        // delete the current network
        Abc_NtkDelete( p->pNtkCur );
    }
    else
    {
        Abc_NtkSetBackup( pNtk, NULL );
        Abc_NtkSetStep( pNtk, ++p->nSteps );
        // delete the current network if present but backup is disabled
        if ( p->pNtkCur )
            Abc_NtkDelete( p->pNtkCur );
    }
    // set the new current network
    p->pNtkCur = pNtk;
}

/**Function*************************************************************

  Synopsis    [Removes library binding of all currently stored networks.]

  Description [This procedure is called when the library is freed.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameUnmapAllNetworks( Abc_Frame_t * p )
{
    Abc_Ntk_t * pNtk;
    for ( pNtk = p->pNtkCur; pNtk; pNtk = Abc_NtkBackup(pNtk) )
        if ( Abc_NtkHasMapping(pNtk) )
            Abc_NtkMapToSop( pNtk );
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameDeleteAllNetworks( Abc_Frame_t * p )
{
    Abc_Ntk_t * pNtk, * pNtk2;
    // delete all the currently saved networks
    for ( pNtk  = p->pNtkCur, 
          pNtk2 = pNtk? Abc_NtkBackup(pNtk): NULL; 
          pNtk; 
          pNtk  = pNtk2, 
          pNtk2 = pNtk? Abc_NtkBackup(pNtk): NULL )
        Abc_NtkDelete( pNtk );
    // set the current network empty
    p->pNtkCur = NULL;
    Abc_FrameSetGias( p, NULL, 0, 0 );
//    fprintf( p->Out, "All networks have been deleted.\n" );
    Gia_ManStopP( &p->pGia );
    Gia_ManStopP( &p->pGia2 );
    Gia_ManStopP( &p->pGiaBest );
    Gia_ManStopP( &p->pGiaBest2 );
    Gia_ManStopP( &p->pGiaSaved );
}

/**Function*************************************************************

  Synopsis    [Installs the witness vector and its mapping metadata together.]

  Description [The frame owns the vector and each distinct non-NULL witness.
  A witness may occupy several slots. Entries in a new vector must be owned
  independently of the current GIA and of the vector being replaced. Passing
  the installed vector updates its metadata. Passing NULL clears the set.
  Use width zero for AIGs, a positive LUT width, or -1 with a cell library signature.]

***********************************************************************/
void Abc_FrameSetGias( Abc_Frame_t * p, Vec_Ptr_t * vNew, int nLutSize, word LibSignature )
{
    Gia_Man_t * pGia;
    int i;
    if ( p->pGiasFree && (p->pGias != vNew || p->nGiasLutSize != nLutSize ||
         (nLutSize == -1 && p->GiasLibSignature != LibSignature)) )
    {
        p->pGiasFree( p->pGiasData );
        p->pGiasData = NULL;
        p->pGiasFree = NULL;
    }
    if ( p->pGias && p->pGias != vNew )
    {
        Vec_PtrUniqify( p->pGias, NULL );
        Vec_PtrForEachEntry( Gia_Man_t *, p->pGias, pGia, i )
            if ( pGia ) Gia_ManStop( pGia );
        Vec_PtrFree( p->pGias );
    }
    p->pGias = vNew;
    p->nGiasLutSize = vNew ? nLutSize : 0;
    p->GiasLibSignature = vNew && nLutSize == -1 ? LibSignature : 0;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameSetGlobalFrame( Abc_Frame_t * p )
{
    s_GlobalFrame = p;
}

/**Function*************************************************************

  Synopsis    [Creates an initialized frame without making it current.]

***********************************************************************/
Abc_Frame_t * Abc_FrameCreate()
{
    Abc_Frame_t * pAbc = Abc_FrameAllocate();
    Abc_Frame_t * pPrevious = Abc_FrameEnter( pAbc );
    Abc_FrameInit( pAbc );
    Abc_FrameLeave( pPrevious );
    return pAbc;
}

/**Function*************************************************************

  Synopsis    [Creates a private frame using the calling thread's output destinations.]

  Description [The caller owns the streams and keeps them open through
  destruction of the child. The streams also capture initialization. ]

  SideEffects []

  SeeAlso     [Abc_FrameCreate Abc_FrameCreateWithLog]

***********************************************************************/
Abc_Frame_t * Abc_FrameCreateChildMode( int fSolverChild )
{
    Abc_Frame_t * pAbc = Abc_FrameAllocate(), * pPrevious;
    pAbc->fSolverChild = fSolverChild;
    pAbc->Out = Abc_IoReadOut();
    pAbc->Err = Abc_IoReadErr();
    pPrevious = Abc_FrameEnter( pAbc );
    Abc_FrameInit( pAbc );
    Abc_FrameLeave( pPrevious );
    return pAbc;
}

Abc_Frame_t * Abc_FrameCreateChild( void )
{
    return Abc_FrameCreateChildMode( 0 );
}

/**Function*************************************************************

  Synopsis    [Creates a frame owning an isolated temporary log file.]

  Description [Returns NULL if capture is unavailable or log creation fails.
  Both streams, including initialization messages, go into the owned log.
  Frames are initialized/destroyed serially; workers must join before copying
  the log or destroying its frame. Ordinary Abc_FrameCreate is unchanged.]

***********************************************************************/
Abc_Frame_t * Abc_FrameCreateWithLog( void )
{
    Abc_Frame_t * pAbc, * pPrevious;
    FILE * pLog;
    if ( !Abc_IoIsEnabled() )
    {
        errno = ENOSYS;
        return NULL;
    }
    pLog = tmpfile();
    if ( pLog == NULL )
        return NULL;
    pAbc = Abc_FrameAllocate();
    pAbc->Out = pAbc->Err = pAbc->pLog = pLog;
    pPrevious = Abc_FrameEnter( pAbc );
    Abc_FrameInit( pAbc );
    Abc_FrameLeave( pPrevious );
    return pAbc;
}

/**Function*************************************************************

  Synopsis    [Destroys an explicitly created frame.]

***********************************************************************/
void Abc_FrameDestroy( Abc_Frame_t * pAbc )
{
    Abc_Frame_t * pPrevious;
    assert( pAbc != NULL );
    assert( s_GlobalFrame != pAbc );
    pPrevious = Abc_FrameEnter( pAbc );
    Abc_FrameEnd( pAbc );
    Abc_FrameDeallocate( pAbc );
    Abc_FrameLeave( pPrevious );
}

/**Function*************************************************************

  Synopsis    [Makes the given frame current and returns the old frame.]

***********************************************************************/
Abc_Frame_t * Abc_FrameEnter( Abc_Frame_t * pAbc )
{
    Abc_Frame_t * pPrevious = s_GlobalFrame;
    assert( pAbc != NULL );
    s_GlobalFrame = pAbc;
    return pPrevious;
}

/**Function*************************************************************

  Synopsis    [Restores the frame returned by Abc_FrameEnter().]

***********************************************************************/
void Abc_FrameLeave( Abc_Frame_t * pPrevious )
{
    s_GlobalFrame = pPrevious;
}

/**Function*************************************************************

  Synopsis    [Returns the current frame and requires one to be set.]

***********************************************************************/
Abc_Frame_t * Abc_FrameCurrent()
{
    assert( s_GlobalFrame != NULL );
    return s_GlobalFrame;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Frame_t * Abc_FrameGetGlobalFrame()
{
    if ( s_GlobalFrame == 0 )
    {
        // start the framework
        s_GlobalFrame = Abc_FrameAllocate();
        // perform initializations
        Abc_FrameInit( s_GlobalFrame );
    }
    return s_GlobalFrame;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
Abc_Frame_t * Abc_FrameReadGlobalFrame()
{
    return s_GlobalFrame;
}

/**Function*************************************************************

  Synopsis    [Returns the NF2 library caches for the current ABC frame.]

  Description [An explicitly created frame can move between idle workers.
  Calls using the standalone mapper without a frame retain the thread-local
  caches and explicit cleanup provided by that interface.]

***********************************************************************/
Abc_Nf2Cache_t * Abc_FrameReadNf2Cache( void )
{
    static ABC_THREAD_LOCAL Abc_Nf2Cache_t Standalone;
    return s_GlobalFrame ? &s_GlobalFrame->Nf2Cache : &Standalone;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameSetSave1( void * pAig )
{
    Abc_Frame_t * pFrame = Abc_FrameGetGlobalFrame();
    if ( pFrame->pSave1 )
        Aig_ManStop( (Aig_Man_t *)pFrame->pSave1 );
    pFrame->pSave1 = pAig;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void Abc_FrameSetSave2( void * pAig )
{
    Abc_Frame_t * pFrame = Abc_FrameGetGlobalFrame();
    if ( pFrame->pSave2 )
        Aig_ManStop( (Aig_Man_t *)pFrame->pSave2 );
    pFrame->pSave2 = pAig;
}

/**Function*************************************************************

  Synopsis    []

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void * Abc_FrameReadSave1()  { void * pAig = Abc_FrameGetGlobalFrame()->pSave1; Abc_FrameGetGlobalFrame()->pSave1 = NULL; return pAig; }
void * Abc_FrameReadSave2()  { void * pAig = Abc_FrameGetGlobalFrame()->pSave2; Abc_FrameGetGlobalFrame()->pSave2 = NULL; return pAig; }

/**Function*************************************************************

  Synopsis    [Returns 0/1 if pNtkCur is an AIG and PO is 0/1; -1 otherwise.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int Abc_FrameCheckPoConst( Abc_Frame_t * p, int iPoNum )
{
    Abc_Obj_t * pObj;
    if ( p->pNtkCur == NULL )
        return -1;
    if ( !Abc_NtkIsStrash(p->pNtkCur) )
        return -1;
    if ( iPoNum < 0 || iPoNum >= Abc_NtkPoNum(p->pNtkCur) )
        return -1;
    pObj = Abc_NtkPo( p->pNtkCur, iPoNum );
    if ( !Abc_AigNodeIsConst(Abc_ObjFanin0(pObj)) )
        return -1;
    return !Abc_ObjFaninC0(pObj);
}
void Abc_FrameCheckPoConstTest( Abc_Frame_t * p )
{
    Abc_Obj_t * pObj;
    int i;
    Abc_NtkForEachPo( p->pNtkCur, pObj, i )
        printf( "%d = %d\n", i, Abc_FrameCheckPoConst(p, i) );
}


////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
