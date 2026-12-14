/**CFile****************************************************************

  FileName    [giaMulBox.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Scalable AIG package.]

  Synopsis    [Product boundaries shared by mapping and XAIG extraction.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - December 12, 2026.]

  Revision    [$Id: giaMulBox.h,v 1.00 2026/12/12 00:00:00 alanmi Exp $]

***********************************************************************/

#ifndef ABC__aig__gia__giaMulBox_h
#define ABC__aig__gia__giaMulBox_h

#include <vector>
#include "gia.h"

ABC_NAMESPACE_CXX_HEADER_START

namespace GiaMulBox
{

////////////////////////////////////////////////////////////////////////
///                           BASIC TYPES                            ///
////////////////////////////////////////////////////////////////////////

struct Product
{
    // Original AIG literals in increasing order of significance.
    std::vector<int> left, right, outputs;
    bool isSigned;
};

////////////////////////////////////////////////////////////////////////
///                      FUNCTION DECLARATIONS                       ///
////////////////////////////////////////////////////////////////////////

std::vector<Product> FindSigned( Gia_Man_t * p );

} // namespace GiaMulBox

ABC_NAMESPACE_CXX_HEADER_END

#endif

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////
