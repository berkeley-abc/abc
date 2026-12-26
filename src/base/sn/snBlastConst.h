/**CFile****************************************************************

  FileName    [snBlastConst.h]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [New word-level design interface.]

  Synopsis    [Arithmetic with constant operands in the SN blasters.]

***********************************************************************/

#ifndef SN_BLAST_CONST_H
#define SN_BLAST_CONST_H

// Private to snBlast.h. Inspect evaluated literals, including constants
// propagated from a parent, after applying the operator's sizing rules.

/**Function*************************************************************

  Synopsis    [Checks for a completely known operand of arbitrary width.]

***********************************************************************/
static inline bool sn_blast_known(const int* x, uint32_t n)
{
    for (uint32_t i = 0; i < n; ++i)
        if (x[i] > 1) return false;
    return true;
}

/**Function*************************************************************

  Synopsis    [Returns a fixed shift distance capped at width, or UINT32_MAX.]

  Description [Read high bits first. A known prefix can already force an
               overshift. SN widths are below 2^31, so doubling is safe.]

***********************************************************************/
static inline uint32_t sn_blast_shift_distance(const int* a, uint32_t n, uint32_t width)
{
    uint32_t distance = 0;
    while (n)
    {
        int bit = a[--n];
        if (bit > 1) return UINT32_MAX;
        distance = 2 * distance + (uint32_t)bit;
        if (distance >= width) return width;
    }
    return distance;
}

/**Function*************************************************************

  Synopsis    [Decodes the first count shift amounts using shared half decoders.]

  Description [The extra high bits have already been combined into enable.
               Build the low half in the output buffer, then combine the
               rows backwards to leave this half intact until its last use.]

***********************************************************************/
static inline void sn_blast_shift_decode(sn_blast_ctx_t* ctx, const int* a, uint32_t n,
                                         int enable, int* out, uint32_t count)
{
    assert(count && count <= (UINT32_C(1) << n));
    if (n == 0) { out[0] = enable; return; }
    if (n == 1)
    {
        out[0] = sn_blast_and_lit(ctx, enable, a[0] ^ 1);
        if (count == 2) out[1] = sn_blast_and_lit(ctx, enable, a[0]);
        return;
    }
    uint32_t low = (n + 1) / 2, block = UINT32_C(1) << low;
    uint32_t rows = 1 + (count - 1) / block;
    int* high = sn_blast_alloc_bits(rows);
    sn_blast_shift_decode(ctx, a, low, 1, out, count < block ? count : block);
    sn_blast_shift_decode(ctx, a + low, n - low, enable, high, rows);
    for (uint32_t i = count; i-- > 0;)
        out[i] = sn_blast_and_lit(ctx, out[i % block], high[i / block]);
    free(high);
}

/**Function*************************************************************

  Synopsis    [Builds all thresholds amount <= i, then differences a run apart.]

  Description [Extend the low-bit thresholds by one new MSB per stage.
               The lower half requires a zero MSB. The upper half also
               accepts a one MSB when the low bits pass the threshold.]

***********************************************************************/
static inline void sn_blast_shift_mask(sn_blast_ctx_t* ctx, const int* amount, uint32_t bits,
                                       int* out, uint32_t span, uint32_t length)
{
    uint32_t size = 1;
    out[0] = 1;
    for (uint32_t k = 0; k < bits; ++k, size *= 2)
        for (uint32_t i = 0; i < size; ++i)
        {
            if (i + size < span) out[i + size] = sn_blast_or_lit(ctx, amount[k] ^ 1, out[i]);
            out[i] = sn_blast_and_lit(ctx, amount[k] ^ 1, out[i]);
        }
    for (uint32_t i = size; i < span; ++i) out[i] = 1;
    for (uint32_t i = span; i-- > length;)
        out[i] = sn_blast_and_lit(ctx, out[i], out[i-length] ^ 1);
}

/**Function*************************************************************

  Synopsis    [Shifts a single run of bits different from the fill bit.]

  Description [Number positions from the end where fill enters. For a run
               of length L, position j relative to its start is active iff
               j-L < amount <= j. Build all thresholds once, or use a
               decoder for L=1. The private word doubles as scratch space.]

***********************************************************************/
static inline bool sn_blast_shift_run(sn_blast_ctx_t* ctx, int* word, uint32_t width,
                                      const int* amount, uint32_t n, bool left, int fill)
{
    uint32_t start = 0, end = width;
    while (start < width && word[start] == fill) ++start;
    if (start == width) return true;
    while (word[end-1] == fill) --end;
    for (uint32_t i = start; i < end; ++i)
        if (word[i] == fill) return false;
    uint32_t length = end - start, span = left ? width - start : end;
    uint32_t bits = 0;
    while (bits < n && (UINT32_C(1) << bits) < span) ++bits;
    int enable = bits < n ? sn_blast_or(ctx, amount + bits, n - bits) ^ 1 : 1;
    int* out = left ? word + start : word;
    uint32_t count = UINT32_C(1) << bits;
    if (count > span) count = span;
    if (length == 1)
    {
        sn_blast_shift_decode(ctx, amount, bits, enable, out, count);
        for (uint32_t i = count; i < span; ++i) out[i] = 0;
    }
    else if (length <= count / 6)
    {
        // A short run crosses at most two adjacent blocks. Decode the
        // block number once, and share the low shift across all blocks.
        // Balance the block width against the total overlap at its edges.
        uint32_t low = 0, block = 1;
        while ((uint64_t)block * block < (uint64_t)count * length)
            ++low, block *= 2;
        uint32_t rows = 1 + (count - 1) / block;
        int* high = sn_blast_alloc_bits(rows);
        int* mask = sn_blast_alloc_bits(block + length - 1);
        sn_blast_shift_mask(ctx, amount, low, mask, block + length - 1, length);
        sn_blast_shift_decode(ctx, amount + low, bits - low, enable, high, rows);
        for (uint32_t i = 0; i < span; ++i)
        {
            uint32_t row = i / block, col = i % block;
            int x = row < rows ? sn_blast_and_lit(ctx, high[row], mask[col]) : 0;
            if (row && row <= rows && col < length - 1)
                x = sn_blast_or_lit(ctx, x, sn_blast_and_lit(ctx, high[row-1], mask[block+col]));
            out[i] = x;
        }
        free(mask);
        free(high);
    }
    else
    {
        sn_blast_shift_mask(ctx, amount, bits, out, span, length);
        if (enable != 1)
            for (uint32_t i = 0; i < span; ++i) out[i] = sn_blast_and_lit(ctx, enable, out[i]);
    }
    if (!left)
        for (uint32_t i = 0; i < span / 2; ++i)
        {
            int temp = out[i];
            out[i] = out[span-1-i];
            out[span-1-i] = temp;
        }
    if (fill)
        for (uint32_t i = 0; i < span; ++i) out[i] ^= 1;
    return true;
}

/**Function*************************************************************

  Synopsis    [Adds a constant word and an optional carry to x in place.]

  Description [A zero digit propagates the carry through an AND with x,
               a one digit through an OR. Compose these functions using
               Brent-Kung prefixes. A null word means an increment by
               the incoming carry alone.]

***********************************************************************/
static inline void sn_blast_add_constant(sn_blast_ctx_t* ctx, int* x, const int* k, uint32_t n, int carry)
{
    if (!carry)
    {
        if (!k) return;
        uint32_t i = 0;
        while (i < n && !k[i]) ++i;
        if (i == n) return;
        x += i; k += i; n -= i;
    }
    if (ctx->options.ripple_adders || n < 4)
    {
        for (uint32_t i = 0; i < n; ++i)
        {
            int bit = k ? k[i] : 0, a = x[i] ^ bit, b = carry ^ bit;
            int both = sn_blast_and_lit(ctx, a, b);
            x[i] = sn_blast_xor_with_and(ctx, a, b, both) ^ bit;
            carry = both ^ bit;
        }
        return;
    }
    uint32_t last = n - 1;
    int* g = sn_blast_alloc_bits(last);
    int* p = sn_blast_alloc_bits(last);
    for (uint32_t i = 0; i < last; ++i)
    {
        int bit = k ? k[i] : 0;
        g[i] = bit ? x[i] : 0;
        p[i] = bit ? 1 : x[i];
    }
    g[0] = sn_blast_or_lit(ctx, g[0], sn_blast_and_lit(ctx, p[0], carry));
    uint64_t step;
    for (step = 2; step <= last; step *= 2)
        for (uint64_t i = step - 1; i < last; i += step)
        {
            g[i] = sn_blast_or_lit(ctx, g[i], sn_blast_and_lit(ctx, p[i], g[i-step/2]));
            if (i != step - 1) p[i] = sn_blast_and_lit(ctx, p[i], p[i-step/2]);
        }
    for (step /= 2; step >= 2; step /= 2)
        for (uint64_t i = 3 * step / 2 - 1; i < last; i += step)
            g[i] = sn_blast_or_lit(ctx, g[i], sn_blast_and_lit(ctx, p[i], g[i-step/2]));
    for (uint32_t i = 0; i < n; ++i)
    {
        int bit = k ? k[i] : 0, a = x[i] ^ bit, b = (i ? g[i-1] : carry) ^ bit;
        // A one-bit prefix already computed this term in the required phase.
        int both = i < last && !(i & 1) ? g[i] ^ bit : sn_blast_and_lit(ctx, a, b);
        x[i] = sn_blast_xor_with_and(ctx, a, b, both) ^ bit;
    }
    free(p);
    free(g);
}

/**Function*************************************************************

  Synopsis    [Normalizes x - k and k - x before building any carry logic.]

  Description [Both extended operands are private scratch words. Fold the
               subtraction's carry into the constant modulo the result width.]

***********************************************************************/
static inline int* sn_blast_const_sum(sn_blast_ctx_t* ctx, int* a, int* b, uint32_t n, bool sub)
{
    bool right = sn_blast_known(b, n);
    if (!right && !sn_blast_known(a, n)) return NULL;
    int* k = right ? b : a;
    int* x = sn_blast_alloc_bits(n);
    int carry = sub;
    for (uint32_t i = 0; i < n; ++i)
    {
        x[i] = (right ? a[i] : b[i]) ^ (int)(sub && !right);
        int digit = (k[i] ^ (int)(sub && right)) + carry;
        k[i] = digit & 1;
        carry = digit >> 1;
    }
    sn_blast_add_constant(ctx, x, k, n, 0);
    return x;
}

/**Function*************************************************************

  Synopsis    [Computes a > b with one constant, or returns -1 if neither is known.]

  Description [Map signed ordering to unsigned by flipping the sign bits.
               Reverse the order by complementing both words when a is
               constant. Each zero run of the threshold contributes an OR,
               each one run an AND. Pair adjacent runs for a balanced tree.]

***********************************************************************/
static inline int sn_blast_const_gt(sn_blast_ctx_t* ctx, int* a, int* b, uint32_t n, bool sign)
{
    bool swap = !sn_blast_known(b, n);
    if (swap && !sn_blast_known(a, n)) return -1;
    int* x = swap ? b : a;
    int* k = swap ? a : b;
    x[n-1] ^= (int)sign;
    k[n-1] ^= (int)sign;
    uint32_t i = 0, runs = 0, depth = 0;
    while (i < n && k[i] != (int)swap) ++i;
    if (i == n) return 0;
    // A short list of runs needs no lookahead. Count only to the cutoff.
    uint32_t changes = 0;
    if (ctx->options.delay_comparators)
        for (uint32_t j = i + 1; j < n && changes < 4; ++j)
            changes += k[j] != k[j-1];
    int result = 0;
    while (i < n)
    {
        uint32_t start = i;
        int digit = k[i];
        // An OR run reduces complemented data and complements the result.
        do { x[i++] ^= digit ^ 1; } while (i < n && k[i] == digit);
        int phase = digit ^ 1 ^ (int)swap;
        uint32_t count = i - start;
        if (changes < 4)
        {
            // Group early inputs up to the preceding result's depth, then
            // include that result as one more leaf of the balanced tree.
            uint32_t group = depth < 31 ? 1u << depth : UINT32_MAX;
            uint32_t used = 0;
            for (uint32_t j = 0; j < count; )
            {
                uint32_t size = count - j < group ? count - j : group;
                x[start + used++] = sn_blast_reduce(ctx, x + start + j, size, false);
                j += size;
            }
            if (runs) { x[--start] = result ^ phase; ++used; }
            result = sn_blast_reduce(ctx, x + start, used, false) ^ phase;
            for (uint32_t j = used; j > 1; j = (j + 1) / 2) ++depth;
        }
        else
            x[runs] = sn_blast_reduce(ctx, x + start, count, false) ^ phase;
        ++runs;
    }
    if (changes < 4) return result;
    // Reuse the private operand storage for generate and propagate signals.
    for (i = 0; i < runs; ++i)
    {
        k[i] = (i & 1) ? x[i] : 1;
        if (i & 1) x[i] = 0;
    }
    for (uint64_t step = 1; step < runs; step *= 2)
        for (uint64_t j = 0; j + step < runs; j += 2 * step)
        {
            x[j] = sn_blast_or_lit(ctx, x[j+step], sn_blast_and_lit(ctx, k[j+step], x[j]));
            if (j) k[j] = sn_blast_and_lit(ctx, k[j+step], k[j]);
        }
    return x[0];
}

/**Function*************************************************************

  Synopsis    [Recognizes positive and signed negative powers of two.]

  Description [Returns the width for zero and all other divisors. In two's
               complement the bits above the lowest one all equal the sign.]

***********************************************************************/
static inline uint32_t sn_blast_div_shift(const int* divisor, uint32_t width, bool sign)
{
    if (!sign) return sn_blast_power_of_two(divisor, width);
    uint32_t shift = 0;
    while (shift < width && !divisor[shift]) ++shift;
    if (shift == width || divisor[shift] != 1 || divisor[width-1] > 1) return width;
    for (uint32_t i = shift + 1; i < width; ++i)
        if (divisor[i] != divisor[width-1]) return width;
    return shift;
}

/**Function*************************************************************

  Synopsis    [Divides by signed +/-2^k with truncation toward zero.]

  Description [Only negative dividends with nonzero discarded bits need
               rounding. The same condition sign-extends the remainder.
               Negating the quotient uses ~q + !round, with one extra bit
               for the most negative dividend. Division by -1 wraps.]

***********************************************************************/
static inline int* sn_blast_signed_shift_div(sn_blast_ctx_t* ctx, const int* a, uint32_t width,
                                             uint32_t shift, bool negative, bool remainder)
{
    int* result = sn_blast_alloc_bits(width);
    int sign = a[width-1];
    int round = shift ? sn_blast_and_lit(ctx, sign, sn_blast_or(ctx, a, shift)) : 0;
    if (remainder)
    {
        sn_blast_copy(result, a, shift);
        for (uint32_t i = shift; i < width; ++i) result[i] = round;
    }
    else
    {
        uint32_t count = width - shift;
        for (uint32_t i = 0; i < count; ++i) result[i] = a[shift+i] ^ (int)negative;
        if (negative && shift) result[count++] = sign ^ 1;
        sn_blast_add_constant(ctx, result, NULL, count, round ^ (int)negative);
        for (uint32_t i = count; i < width; ++i) result[i] = result[count-1];
    }
    return result;
}

/**Function*************************************************************

  Synopsis    [Compresses only the nonzero rows of a signed digit product.]

  Description [Each entry encodes +/- (shift + 1). Complement negative
               partial products and collect the subtracted ones in one
               correction row. The sign bit of signed x has negative weight.]

***********************************************************************/
static inline void sn_blast_const_rows(sn_blast_ctx_t* ctx, int* result, uint32_t n, const int* x,
                                        uint32_t nx, bool sign, const int* digits, uint32_t count)
{
    sn_blast_mul_timing_t timing;
    sn_blast_column_t* columns = sn_blast_columns_alloc(n, 8);
    sn_blast_mul_start(&timing, ctx, x, nx, NULL, 0);
    memset(result, 0, n * sizeof(int));
    for (uint32_t i = 0; i < count; ++i)
    {
        uint32_t shift = (uint32_t)abs(digits[i]) - 1;
        for (uint32_t j = 0; j < nx && j < n - shift; ++j)
        {
            int neg = (digits[i] < 0) ^ (sign && j == nx - 1);
            sn_blast_mul_push(&timing, columns, n, j + shift, x[j] ^ neg);
            result[j + shift] += neg;
        }
    }
    uint32_t borrow = 0;
    for (uint32_t j = 0; j < n; ++j)
    {
        borrow += (uint32_t)result[j];
        sn_blast_mul_push(&timing, columns, n, j, (int)(borrow & 1));
        borrow = (borrow >> 1) + (borrow & 1);
    }
    int* product = sn_blast_reduce_columns(&timing, columns, n, ctx->options.ripple_adders);
    for (uint32_t i = 0; i < n; ++i)
        result[i] = sn_blast_mul_lit(&timing, product[i]);
    free(product);
    sn_vec_destroy(&timing.nodes);
    sn_blast_columns_free(columns, n);
}

/**Function*************************************************************

  Synopsis    [Finds a pair of shifted copies of the same signed digit pattern.]

  Description [For example 45 = (1 + 4)(1 + 8). Allow one shared pair
               followed by one more addition. Compress larger patterns
               as rows to avoid a long series of carry propagations.]

***********************************************************************/
static inline int sn_blast_const_repeat(const int* digits, uint32_t count)
{
    if (count != 2 && count != 4) return 0;
    uint32_t half = count / 2;
    int shift = abs(digits[half]) - abs(digits[0]);
    bool neg = (digits[half] < 0) != (digits[0] < 0);
    for (uint32_t i = 1; i < half; ++i)
        if (abs(digits[i+half]) - abs(digits[i]) != shift ||
            ((digits[i+half] < 0) != (digits[i] < 0)) != neg) return 0;
    return neg ? -shift : shift;
}

/**Function*************************************************************

  Synopsis    [Builds a short shift-add chain or compresses the remaining rows.]

  Description [Strip repeated patterns recursively. Choose the subtraction
               order to absorb a negative low digit. The width is fixed, so
               truncation of each intermediate product is exact.]

***********************************************************************/
static inline void sn_blast_const_chain(sn_blast_ctx_t* ctx, int* result, uint32_t n, const int* x,
                                         uint32_t nx, bool sign, int* digits, uint32_t count)
{
    if (count == 1)
    {
        int negate = digits[0] < 0;
        int fill = sign ? x[nx-1] : 0;
        for (uint32_t i = 0; i < n; ++i) result[i] = (i < nx ? x[i] : fill) ^ negate;
        if (negate) sn_blast_add_constant(ctx, result, NULL, n, 1);
        return;
    }
    int delta = sn_blast_const_repeat(digits, count);
    if (!delta)
    {
        sn_blast_const_rows(ctx, result, n, x, nx, sign, digits, count);
        return;
    }
    uint32_t shift = (uint32_t)abs(delta);
    bool reverse = delta < 0 && digits[0] < 0;
    if (reverse)
        for (uint32_t i = 0; i < count / 2; ++i) digits[i] = -digits[i];
    sn_blast_const_chain(ctx, result, n, x, nx, sign, digits, count / 2);
    if (!reverse)
    {
        // The low bits pass through. Copy before modifying overlapping words.
        int* low = sn_blast_alloc_bits(n-shift);
        sn_blast_copy(low, result, n-shift);
        sn_blast_add_inplace(ctx, result + shift, low, n-shift, delta < 0, ctx->options.ripple_adders);
        free(low);
    }
    else
    {
        int* shifted = sn_blast_alloc_bits(n);
        memset(shifted, 0, shift * sizeof(int));
        sn_blast_copy(shifted + shift, result, n-shift);
        sn_blast_add_inplace(ctx, shifted, result, n, true, ctx->options.ripple_adders);
        sn_blast_copy(result, shifted, n);
        free(shifted);
    }
}

/**Function*************************************************************

  Synopsis    [Recodes a known multiplier in binary and canonical signed digits.]

  Description [Consider only digits retained by the result. Discard any
               final carry modulo 2^n. Prefer fewer rows and break ties in
               favor of a reusable shifted subexpression.]

***********************************************************************/
static inline int* sn_blast_const_product(sn_blast_ctx_t* ctx, const int* x, uint32_t nx,
                                           const int* k, uint32_t nk, uint32_t width, bool sign)
{
    uint32_t n = width < nx + nk ? width : nx + nk;
    if (!sn_blast_known(k, nk < n ? nk : n)) return NULL;
    int* out = sn_blast_alloc_bits(width);
    uint32_t low = 0;
    while (low < n && (low >= nk || !k[low])) ++low;
    memset(out, 0, low * sizeof(int));
    if (low < n)
    {
        int* binary = sn_blast_alloc_bits(n-low);
        int* csd = sn_blast_alloc_bits(n-low);
        int fill = sign ? k[nk-1] : 0, carry = 0;
        uint32_t nb = 0, nc = 0;
        for (uint32_t i = low; i < n; ++i)
        {
            int bit = i < nk ? k[i] : fill;
            int next = i+1 < nk ? k[i+1] : fill;
            int pos = (int)(i-low+1);
            if (bit) binary[nb++] = pos;
            if (bit != carry)
            {
                carry = next && i+1 < n;
                csd[nc++] = carry ? -pos : pos;
            }
        }
        bool use_csd = nc < nb || (nc == nb && !sn_blast_const_repeat(binary, nb) &&
                                    sn_blast_const_repeat(csd, nc));
        sn_blast_const_chain(ctx, out + low, n-low, x, nx, sign,
                             use_csd ? csd : binary, use_csd ? nc : nb);
        free(binary);
        free(csd);
    }
    for (uint32_t i = n; i < width; ++i) out[i] = sign ? out[n-1] : 0;
    return out;
}

#endif
