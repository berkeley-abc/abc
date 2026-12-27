/**CFile****************************************************************

  FileName    [utilDec.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Utilities.]

  Synopsis    [Reading short decimal numbers in Liberty tables.]

***********************************************************************/

#ifndef ABC__misc__util__utilDec_h
#define ABC__misc__util__utilDec_h

#include <float.h>
#include <stdint.h>
#include <stdlib.h>
#include "misc/util/abc_namespaces.h"

ABC_NAMESPACE_HEADER_START

/**Function*************************************************************

  Synopsis    [Uses Clinger's exact fast path for short decimal tokens.]

  Description [At most 15 digits and powers of ten through 10^22 are
  exactly representable as binary64. A single multiply or divide gives
  the correctly rounded result. Use the system parser for other formats,
  excess precision, and locales with a different decimal separator.]

***********************************************************************/
static inline double Abc_DecRead( const char * pText, char ** ppEnd, int fDot )
{
#if FLT_RADIX == 2 && DBL_MANT_DIG == 53 && defined(FLT_EVAL_METHOD) && FLT_EVAL_METHOD == 0 && !defined(__FAST_MATH__)
    static const double Powers[] = {
        1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
        1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22 };
    const char * p = pText;
    uint64_t Digits = 0;
    int nDigits = 0, Power = 0, Negative = *p == '-';
    double Value;
    if ( !fDot ) return strtod(pText, ppEnd);
    if ( Negative || *p == '+' ) ++p;
    while ( (unsigned)(*p - '0') < 10 && nDigits < 15 )
        Digits = 10 * Digits + (*p++ - '0'), ++nDigits;
    if ( *p == '.' )
    {
        ++p;
        while ( (unsigned)(*p - '0') < 10 && nDigits < 15 )
            Digits = 10 * Digits + (*p++ - '0'), ++nDigits, --Power;
    }
    if ( *p == 'e' || *p == 'E' )
    {
        int Exp = 0, Minus = *++p == '-';
        if ( Minus || *p == '+' ) ++p;
        if ( (unsigned)(*p - '0') >= 10 ) return strtod(pText, ppEnd);
        while ( (unsigned)(*p - '0') < 10 && Exp < 100 )
            Exp = Exp * 10 + (*p++ - '0');
        Power += Minus ? -Exp : Exp;
    }
    if ( nDigits && Power >= -22 && Power <= 22 &&
         (!*p || *p == ',' || *p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') )
    {
        if ( ppEnd ) *ppEnd = (char *)p;
        Value = Negative ? -(double)Digits : (double)Digits;
        return Power < 0 ? Value / Powers[-Power] : Value * Powers[Power];
    }
#endif
    return strtod(pText, ppEnd);
}

ABC_NAMESPACE_HEADER_END

#endif
