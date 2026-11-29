/**CFile****************************************************************

  FileName    [utilSignal.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Signal handling utilities.]

  Synopsis    [Signal handling utilities.]

  Author      [Baruch Sterin]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - February 1, 2011.]

  Revision    [$Id: utilSignal.h,v 1.00 2011/02/01 00:00:00 alanmi Exp $]

***********************************************************************/
 
#ifndef ABC__misc__util__utilSignal_h
#define ABC__misc__util__utilSignal_h

#include "abc_global.h"

////////////////////////////////////////////////////////////////////////
///                          INCLUDES                                ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                         PARAMETERS                               ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_HEADER_START

////////////////////////////////////////////////////////////////////////
///                         BASIC TYPES                              ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                      MACRO DEFINITIONS                           ///
////////////////////////////////////////////////////////////////////////

////////////////////////////////////////////////////////////////////////
///                    FUNCTION DECLARATIONS                         ///
////////////////////////////////////////////////////////////////////////

//=== utilFile.c =============================================================
extern int       Util_TempFileOpen( const char * pPrefix, const char * pSuffix, char ** ppName, int fPrivate );

/*=== utilSignal.c ==========================================================*/
typedef struct Util_Stop_t_ {
    int (*test)(void *);
    void * data;
} Util_Stop_t;
/* Worker threads explicitly inherit the caller's cooperative stop scope. */
extern Util_Stop_t Util_StopGet( void );
extern Util_Stop_t Util_StopSet( Util_Stop_t hook );
extern int         Util_StopRequested( void );
/* Call at an existing deadline poll in a timed algorithm. */
static inline int  Util_StopAt( abctime Deadline ) { return Abc_ClockHr() >= Deadline || Util_StopRequested(); }
extern int       Util_SignalTmpFile(const char* prefix, const char* suffix, char** out_name);
extern void      Util_SignalTmpFileRemove(const char* fname, int fLeave);
extern int       Util_SignalSystem(const char* cmd);

ABC_NAMESPACE_HEADER_END

#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
