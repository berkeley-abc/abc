/**CFile****************************************************************

  FileName    [acecMulMatch.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [CEC for arithmetic circuits.]

  Synopsis    [Derives unsigned multiplier references by matching.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: acecMulMatch.cpp,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include <algorithm>
#include <cstdlib>
#include <functional>
#include <queue>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
#include "acecInt.h"
#include "base/wlc/wlc.h"
#include "misc/util/utilTruth.h"

ABC_NAMESPACE_IMPL_START

namespace {

// Dense operand patterns distinguish rare partial-product carries that often
// coincide on a single word of unbiased patterns.
struct Sig
{
    word W[4];
    Sig( word fill = 0 ) : W{fill,fill,fill,fill} {}
    Sig operator~() const { Sig s; for ( int i = 0; i < 4; i++ ) s.W[i] = ~W[i]; return s; }
    Sig operator&( const Sig & b ) const { Sig s; for ( int i = 0; i < 4; i++ ) s.W[i] = W[i] & b.W[i]; return s; }
    Sig operator|( const Sig & b ) const { Sig s; for ( int i = 0; i < 4; i++ ) s.W[i] = W[i] | b.W[i]; return s; }
    Sig operator^( const Sig & b ) const { Sig s; for ( int i = 0; i < 4; i++ ) s.W[i] = W[i] ^ b.W[i]; return s; }
    bool operator==( const Sig & b ) const { return W[0] == b.W[0] && W[1] == b.W[1] && W[2] == b.W[2] && W[3] == b.W[3]; }
};

// The literal is -1 during scoring, when only the signature is needed.
// Only an actual constant literal can be discarded from a bit heap.
struct Bit
{
    int Lit;
    Sig Sim;
};
typedef std::vector<Bit> Row;
typedef std::vector<Row> Heap;

const Bit Zero = { 0, 0 };
const Bit One  = { 1, ~(word)0 };

/**Function*************************************************************

  Synopsis    [Complements an arithmetic literal and its simulation signature.]

***********************************************************************/
Bit Inv( Bit a ) { return { a.Lit < 0 ? -1 : a.Lit ^ 1, ~a.Sim }; }
/**Function*************************************************************

  Synopsis    [Reads a row bit with zero extension outside its range.]

***********************************************************************/
Bit At( const Row & a, int i ) { return i < 0 || i >= (int)a.size() ? Zero : a[i]; }

/**Function*************************************************************

  Synopsis    [Indexes target signatures up to complementation.]

  Description [The table contributes hints only. A collision can change a
  grouping decision but cannot change the arithmetic of the reference.]

***********************************************************************/
class SignatureIndex
{
    std::vector<Sig> Table;
    std::vector<char> Used;
    std::vector<int> Representatives, Next;
    std::vector<Sig> Values;
    Gia_Man_t * Source;
    mutable std::vector<std::vector<int>> Fanouts;
    mutable std::vector<int> Visits;
    mutable int Epoch = 0;
    size_t Mask;

    static Sig Key( Sig x ) { return (x.W[0] & 1) ? ~x : x; }
    size_t Slot( word x ) const
    {
        x ^= x >> 33;
        x *= ABC_CONST(0xff51afd7ed558ccd);
        return (size_t)(x ^ (x >> 33)) & Mask;
    }
    void Insert( Sig x, int id )
    {
        x = Key(x);
        if ( x == Sig() ) return;
        size_t k = Slot(x.W[0]);
        while ( Used[k] && !(Table[k] == x) ) k = (k+1) & Mask;
        if ( !Used[k] ) { All.push_back(x); Representatives[k] = id; }
        else
        {
            int first=Representatives[k];
            Next[id]=Next[first];
            Next[first]=id;
        }
        Used[k] = 1;
        Table[k] = x;
    }
public:
    std::vector<Sig> All;
    Row Inputs;
    const bool PreferPrefix;
    SignatureIndex( Gia_Man_t * p, bool preferPrefix = false ) : Source(p), PreferPrefix(preferPrefix)
    {
        size_t n = 16;
        while ( n < 2*(size_t)Gia_ManObjNum(p) ) n *= 2;
        Table.resize(n);
        Used.resize(n); Representatives.resize(n,-1); Next.resize(Gia_ManObjNum(p),-1);
        Mask = n-1;
        std::vector<Sig> sims(Gia_ManObjNum(p));
        word seed = ABC_CONST(0x5cac27ab31415927);
        Gia_Obj_t * pObj;
        int i;
        auto random = [&]()
        {
            seed ^= seed >> 12;
            seed ^= seed << 25;
            seed ^= seed >> 27;
            return seed * ABC_CONST(0x2545f4914f6cdd1d);
        };
        Gia_ManForEachCi( p, pObj, i )
        {
            Sig value;
            for ( int w = 0; w < 4; w++ ) value.W[w] = random();
            value.W[2] |= random();
            word extra = random();
            value.W[3] |= extra & random();
            Inputs.push_back({-1, value});
            sims[Gia_ObjId(p, pObj)] = value;
            Insert(value,Gia_ObjId(p,pObj));
        }
        auto lit = [&](int l) { return Abc_LitIsCompl(l) ? ~sims[Abc_Lit2Var(l)] : sims[Abc_Lit2Var(l)]; };
        Gia_ManForEachAnd( p, pObj, i )
        {
            Sig x = lit(Gia_ObjFaninLit0(pObj, i)), y = lit(Gia_ObjFaninLit1(pObj, i));
            if ( Gia_ObjIsMux(p, pObj) )
            {
                Sig c = lit(Gia_ObjFaninLit2(p, i));
                sims[i] = (c & y) | (~c & x);
            }
            else sims[i] = Gia_ObjIsXor(pObj) ? x ^ y : x & y;
            Insert(sims[i],i);
        }
        Values.swap(sims);
    }
    bool Has( Sig x ) const
    {
        x = Key(x);
        if ( x == Sig() ) return false;
        for ( size_t k = Slot(x.W[0]); Used[k]; k = (k+1) & Mask )
            if ( Table[k] == x ) return true;
        return false;
    }
    bool Rare( int id ) const { return Key(Values[id])==Sig(); }
    template<class Accept> int Match( Sig value, Accept accept ) const
    {
        Sig key=Key(value);
        if ( key==Sig() ) return -1;
        for ( size_t k=Slot(key.W[0]); Used[k]; k=(k+1)&Mask )
            if ( Table[k]==key )
            {
                for ( int id=Representatives[k]; id>=0; id=Next[id] )
                {
                    int lit=2*id+int(!(Values[id]==value));
                    if ( accept(lit) ) return lit;
                }
                break;
            }
        return -1;
    }
    void Nearby( const Bit inputs[], int nInputs, std::vector<Sig> & found ) const
    {
        if ( Fanouts.empty() )
        {
            int id;
            Gia_Obj_t * obj;
            Fanouts.resize(Values.size());
            Visits.resize(Values.size());
            Gia_ManForEachAnd( Source, obj, id )
            {
                Fanouts[Gia_ObjFaninId0(obj,id)].push_back(id);
                Fanouts[Gia_ObjFaninId1(obj,id)].push_back(id);
                if ( Gia_ObjIsMux(Source,obj) ) Fanouts[Gia_ObjFaninId2(Source,id)].push_back(id);
            }
        }
        Epoch++;
        std::vector<int> todo;
        auto push = [&](int id)
        {
            if ( Visits[id] == Epoch ) return;
            Visits[id] = Epoch;
            todo.push_back(id);
        };
        for ( int j = 0; j < nInputs; j++ )
        {
            Sig key = Key(inputs[j].Sim);
            if ( key == Sig() ) continue;
            for ( size_t k = Slot(key.W[0]); Used[k]; k = (k+1) & Mask )
                if ( Table[k] == key ) { push(Representatives[k]); break; }
        }
        size_t first = 0, last = todo.size();
        for ( int depth = 0; depth < 8 && first < last && todo.size() < 500; depth++ )
        {
            for ( ; first < last; first++ )
                for ( int id : Fanouts[todo[first]] )
                {
                    push(id);
                    if ( todo.size() >= 500 ) break;
                }
            last = todo.size();
        }
        for ( int id : todo ) found.push_back(Values[id]);
    }

};

/**Function*************************************************************

  Synopsis    [Builds Boolean functions or evaluates them on the patterns.]

***********************************************************************/
struct Meter { int Seen = 0, Total = 0; };

struct Logic
{
    Gia_Man_t * Gia;
    Meter * Measure = NULL;
    Bit And( Bit a, Bit b ) const
    {
        if ( a.Lit == 0 || b.Lit == 1 ) return a;
        if ( b.Lit == 0 || a.Lit == 1 ) return b;
        return { Gia ? Gia_ManHashAnd(Gia, a.Lit, b.Lit) : -1, a.Sim & b.Sim };
    }
    Bit Or( Bit a, Bit b ) const { return Inv(And(Inv(a), Inv(b))); }
    Bit Xor( Bit a, Bit b ) const
    {
        if ( a.Lit == 0 || b.Lit == 1 ) return b.Lit == 1 ? Inv(a) : b;
        if ( b.Lit == 0 || a.Lit == 1 ) return a.Lit == 1 ? Inv(b) : a;
        return { Gia ? Gia_ManHashXor(Gia, a.Lit, b.Lit) : -1, a.Sim ^ b.Sim };
    }
    void Counter( Bit a, Bit b, Bit c, Bit & sum, Bit & carry ) const
    {
        Bit parity = Xor(a, b);
        sum = Xor(parity, c);
        carry = Or(And(a, b), And(parity, c));
    }
};

struct Encoding
{
    int Step;       // zero denotes ordinary partial products
    bool Swap;      // which operand supplies the recoded digit
    bool NegZero;   // preserve a negative zero until adding its correction
};

/**Function*************************************************************

  Synopsis    [Adds a partial product to its column if it contributes to the heap.]

***********************************************************************/
void Push( Heap & h, int col, Bit b )
{
    if ( col < (int)h.size() && b.Lit != 0 ) h[col].push_back(b);
}

/**Function*************************************************************

  Synopsis    [Creates an unsigned bit heap for ordinary or Booth digits.]

  Description [A Booth digit is overlap + low - high * radix/2. For a
  negative digit the complemented magnitude bits and a correction one
  implement two's complement. A complemented sign bit at the next weight
  and a fixed offset implement sign extension modulo the product width.]

***********************************************************************/
struct Layout
{
    int Extend = 0;     // number of repeated sign bits before sign folding
    int First = 0;      // extra sign bits in the low digit
    int Correct = 0;    // placement of digit corrections
    int ConstOrder = 0; // fixed bias first (-1), last (1), or in an open row
    int CarryBits = 0;  // number of low bits that absorb their Booth correction
    bool TopSlot = false;  // retain the zero sign correction of an unsigned top digit
    std::vector<char> TopMask = {}; // phases used to encode the unsigned top Booth row
    bool PadDigit = false; // reserve the unused positions between consecutive sign corrections
    int BiasNear = 0; // attach a fixed sign-extension bit to a nearby digit row
};

/**Function*************************************************************

  Synopsis    [Selects phases of masked upper partial products.]

  Description [A masked top bit is !(b & !a) instead of b & a. This adds !b times
  the mask to the row, which a second row subtracts modulo the word width.]

***********************************************************************/
std::vector<char> UpperPhases( const SignatureIndex & target, Encoding enc )
{
    int n = (int)target.Inputs.size()/2;
    if ( !enc.Step || n%enc.Step ) return {};
    int base = enc.Swap ? n : 0;
    Sig top = target.Inputs[2*n-1-base].Sim;
    std::vector<char> phase(n,0);
    for ( int i = 0; i < n; i++ )
    {
        Sig a = target.Inputs[base+i].Sim;
        phase[i] = target.Has(top & ~a) && !target.Has(top & a);
    }
    return phase;
}

/**Function*************************************************************

  Synopsis    [Builds partial-product columns and optionally the aligned operand rows.]

***********************************************************************/
Heap Products( const Logic & g, const Row & inputs, Encoding enc, Layout form = {}, Heap * rows = NULL )
{
    int n = (int)inputs.size()/2, width = 2*n;
    Row a(inputs.begin(), inputs.begin()+n), b(inputs.begin()+n, inputs.end());
    if ( enc.Swap ) a.swap(b);
    Heap heap(width);
    if ( enc.Step == 0 )
    {
        for ( int k = 0; k < n; k++ )
        {
            if ( rows ) rows->emplace_back(width,Zero);
            for ( int i = 0; i < n; i++ )
            {
                Bit v = g.And(a[i], b[k]);
                Push(heap, k+i, v);
                if ( rows ) rows->back()[k+i] = v;
            }
        }
        return heap;
    }
    int step = enc.Step, radix = 1 << step, len = n+step-1;
    std::vector<Row> multiple(radix/2+1, Row(len, Zero));
    for ( int m = 1; m <= radix/2; m++ )
    {
        Bit carry = m == 7 ? One : Zero;
        for ( int i = 0; i < len; i++ )
        {
            Bit shifted = At(multiple[m/2], i-1);
            if ( m == 7 ) g.Counter(At(a,i-3),Inv(At(a,i)),carry,multiple[m][i],carry);
            else if ( !(m & 1) ) multiple[m][i] = shifted;
            else g.Counter(shifted, At(a, i), carry, multiple[m][i], carry);
        }
    }
    int nRows = n/step+1;
    Heap matrix(nRows+2+!form.TopMask.empty(), Row(width,Zero));
    Heap ordered(width);
    Row lastConstants(width,Zero);
    std::vector<int> offset(width+1);
    auto place = [&](int r, int col, Bit v)
    {
        if ( col >= width || v.Lit == 0 ) return;
        if ( v.Lit == 1 ) { offset[col]++; return; }
        // Row placement is a layout preference. Keep both terms at their original weight.
        if ( matrix[r][col].Lit != 0 )
        {
            r = (int)matrix.size();
            matrix.emplace_back(width,Zero);
        }
        matrix[r][col] = v;
    };
    for ( int k = 0; k <= n; k += step )
    {
        if ( k == n && !form.TopMask.empty() )
        {
            Bit top = b.back();
            int carry = 1;
            for ( int i = 0; i < n; i++ )
            {
                bool invert = form.TopMask[i] != 0;
                Bit prod = invert ? Inv(g.And(top,Inv(a[i]))) : g.And(top,a[i]);
                place(k/step,k+i,prod);
                if ( form.Correct == 3 ) Push(ordered,k+i,prod);
                int value = int(!invert) + carry;
                carry = value >> 1;
                if ( value & 1 )
                {
                    place(nRows+2,k+i,Inv(top));
                    if ( form.Correct == 3 ) Push(ordered,k+i,Inv(top));
                }
            }
            continue;
        }
        Row select(radix/2+1, Zero), pos(radix/2+1,Zero), minus(radix/2+1,Zero);
        for ( int code = 0; code < 2*radix; code++ )
        {
            int digit = (code & 1) + ((code >> 1) & (radix/2-1)) - ((code & radix) ? radix/2 : 0);
            if ( digit == 0 && enc.NegZero ) continue;
            int m = digit < 0 ? -digit : digit;
            Bit cube = One;
            for ( int j = 0; j <= step; j++ )
            {
                Bit v = At(b, k+j-1);
                cube = g.And(cube, (code & (1 << j)) ? v : Inv(v));
            }
            select[m] = g.Or(select[m], cube);
            if ( digit > 0 ) pos[m] = g.Or(pos[m],cube);
            if ( digit < 0 ) minus[m] = g.Or(minus[m],cube);
        }
        Bit neg = At(b, k+step-1);
        if ( !enc.NegZero ) neg = g.And(neg, Inv(select[0]));
        // A correction can share a row with a more significant shifted digit.
        int idx = k/step;
        int fixRow = (form.Correct == 0 || form.Correct == 4) && !form.CarryBits ? idx+1 : nRows+1;
        Bit fix = neg;
        for ( int i = 0; i < len && k+i < width; i++ )
        {
            if ( form.Correct == 3 && i == form.CarryBits && fix.Lit != 1 )
                Push(ordered,k+i,fix);
            Bit prod = Zero;
            if ( !enc.NegZero && g.Gia )
                for ( int m = 1; m <= radix/2; m++ )
                {
                    prod = g.Or(prod,g.And(multiple[m][i],pos[m]));
                    prod = g.Or(prod,g.And(Inv(multiple[m][i]),minus[m]));
                }
            else
            {
                for ( int m = 1; m <= radix/2; m++ )
                    prod = g.Or(prod,g.And(multiple[m][i],select[m]));
                prod = g.Xor(prod,neg);
            }
            if ( i < form.CarryBits )
            {
                Bit old = prod;
                prod = g.Xor(old,fix);
                fix = g.And(old,fix);
            }
            place(idx, k+i, prod);
            if ( form.Correct == 3 && prod.Lit != 1 ) Push(ordered,k+i,prod);
        }
        place(fixRow,k+std::min(len,form.CarryBits),fix);
        if ( form.Correct == 3 && form.CarryBits >= len && fix.Lit != 1 )
            Push(ordered,k+len,fix);
        if ( neg.Lit != 0 )
        {
            int col = k+len;
            int copies = form.Extend + (idx == 0 ? form.First : 0);
            for ( int i = 0; i < copies && col < width; i++, col++ )
            {
                place(idx, col, neg);
                if ( form.Correct == 3 && neg.Lit != 1 ) Push(ordered,col,neg);
            }
            if ( col < width )
            {
                place(idx, col, Inv(neg));
                if ( form.Correct == 3 && neg.Lit != 0 ) Push(ordered,col,Inv(neg));
                offset[col]--;
            }
        }
    }
    for ( int i = 0; i < width; i++ )
    {
        // Euclidean division also works on compilers that truncate toward zero.
        int bit = (offset[i] % 2 + 2) % 2;
        if ( bit )
        {
            int r = 0;
            while ( r < (int)matrix.size() && matrix[r][i].Lit != 0 ) r++;
            if ( r == (int)matrix.size() ) matrix.emplace_back(width,Zero);
            if ( form.BiasNear )
            {
                int distance = width+len;
                for ( int j = 0; j < nRows; j++ )
                {
                    if ( matrix[j][i].Lit != 0 ) continue;
                    int sign = j*step+len+form.Extend+(j ? 0 : form.First);
                    int delta = std::abs(i-sign-form.BiasNear);
                    if ( delta < distance ) { distance = delta; r = j; }
                }
                matrix[r][i] = One;
            }
            else if ( form.Correct == 4 || form.ConstOrder ) lastConstants[i] = One;
            else matrix[r][i] = One;
            if ( form.Correct == 3 ) Push(ordered,i,One);
        }
        offset[i+1] += (offset[i]-bit)/2;
    }
    if ( form.ConstOrder < 0 ) matrix.insert(matrix.begin(),std::move(lastConstants));
    else if ( form.Correct == 4 || form.ConstOrder > 0 ) matrix.push_back(std::move(lastConstants));
    if ( form.Correct == 2 ) std::rotate(matrix.begin(),matrix.end()-1,matrix.end());
    for ( const Row & row : matrix )
        for ( int i = 0; i < width; i++ ) Push(heap, i, row[i]);
    if ( form.PadDigit )
        for ( int i = 0; i < n; i++ )
            if ( i % step )
            {
                Row & col = form.Correct == 3 ? ordered[i] : heap[i];
                col.push_back(Zero);
            }
    // A regular reduction may count a hard-wired zero as a row position.
    // Removing this top Booth correction too early changes the groups and
    // all subsequent carries even though it preserves the arithmetic sum.
    if ( form.TopSlot && (form.TopMask.empty() || !form.TopMask[0]) )
    {
        int k = (n/step)*step;
        if ( k+step-1 >= n )
        {
            Row & col = form.Correct == 3 ? ordered[k] : heap[k];
            auto end = col.end();
            if ( form.ConstOrder >= 0 && end != col.begin() && col.back().Lit == 1 ) --end;
            col.insert(end,Zero);
        }
    }
    if ( rows )
        for ( Row & row : matrix )
            if ( std::any_of(row.begin(),row.end(),[](Bit v) { return v.Lit != 0; }) )
                rows->push_back(std::move(row));
    return form.Correct == 3 ? ordered : heap;
}

/**Function*************************************************************

  Synopsis    [Chooses digit formation by the fraction of row bits observed.]

***********************************************************************/
Encoding ChooseEncoding( const SignatureIndex & target )
{
    Encoding best = {0, false, false};
    double bestScore = -1;
    for ( int step = 0; step <= 4; step++ )
        for ( int swap = 0; swap < (step ? 2 : 1); swap++ )
            for ( int nz = 0; nz < (step ? 2 : 1); nz++ )
            {
                Encoding trial = {step, swap != 0, nz != 0};
                Heap h = Products({NULL}, target.Inputs, trial);
                int seen = 0, total = 0;
                for ( const Row & col : h )
                    for ( Bit b : col )
                        if ( b.Lit < 0 ) { seen += target.Has(b.Sim); total++; }
                double score = (double)seen / Abc_MaxInt(1, total);
                if ( score > bestScore ) { best = trial; bestScore = score; }
            }
    return best;
}

struct Choice { int I, J, K; };
struct Counts { int Half = 0, Full = 0, Other = 0; };

/**Function*************************************************************

  Synopsis    [Finds counters among live bit occurrences of the same weight.]

  Description [A new sum creates only pairs and triples involving that sum.
  Stale candidates are discarded on use. Carries are made available one
  column higher. Unmatched bits are reduced by the same legal counter.]

***********************************************************************/
Bit Reduce( const Logic & g, const SignatureIndex & target, Row & bits, Row & next, Counts & stats, int & score, unsigned allowed = 0 )
{
    std::vector<char> live(bits.size(), 1);
    std::vector<Choice> choices[8];
    bool sparse = bits.size() > 40;
    std::vector<std::pair<int,int>> pairs;
    auto triple = [&](int i, int j, int k)
    {
        Sig x = bits[i].Sim, y = bits[j].Sim, z = bits[k].Sim, parity = x ^ y;
        bool sum = target.Has(parity ^ z), carry = target.Has((x & y) | (z & parity));
        if ( sum || carry ) choices[sum && carry ? 7 : sum ? 6 : 5].push_back({i,j,k});
    };
    auto propose = [&](int k)
    {
        if ( sparse )
            for ( auto pair : pairs )
                if ( live[pair.first] && live[pair.second] ) triple(pair.first,pair.second,k);
        for ( int j = 0; j < k; j++ )
        {
            if ( !live[j] ) continue;
            Sig y = bits[j].Sim, z = bits[k].Sim;
            bool parity = target.Has(y ^ z), carry = target.Has(y & z);
            if ( parity || carry ) choices[parity && carry ? 4 : parity ? 2 : 1].push_back({j,k,-1});
            if ( sparse && (parity || carry) )
            {
                pairs.emplace_back(j,k);
                for ( int i = 0; i < k; i++ ) if ( live[i] && i != j ) triple(i,j,k);
            }
            else
                for ( int i = sparse ? std::max(0,k-8) : 0; i < j; i++ )
                    if ( live[i] ) triple(i,j,k);
        }
    };
    for ( int k = 0; k < (int)bits.size(); k++ ) propose(k);
    int count = (int)bits.size();
    while ( count > 1 )
    {
        Choice c = {-1,-1,-1};
        for ( int score = 7; score >= 1 && c.I < 0; score-- )
            if ( !allowed || (allowed & (1u << score)) )
            while ( !choices[score].empty() )
            {
                Choice d = choices[score].back();
                choices[score].pop_back();
                if ( live[d.I] && live[d.J] && (d.K < 0 || live[d.K]) ) { c = d; break; }
            }
        if ( c.I < 0 && allowed ) break;
        if ( c.I < 0 )
        {
            for ( int i = 0; i < (int)bits.size(); i++ )
                if ( live[i] )
                {
                    if ( c.I < 0 ) c.I = i;
                    else if ( c.J < 0 ) c.J = i;
                    else { c.K = i; break; }
                }
            stats.Other++;
        }
        else if ( c.K < 0 ) stats.Half++;
        else stats.Full++;
        Bit a = bits[c.I], b = bits[c.J], z = c.K < 0 ? Zero : bits[c.K], sum, carry;
        live[c.I] = live[c.J] = 0;
        if ( c.K >= 0 )
        {
            live[c.K] = 0;
            if ( !target.Has(a.Sim ^ b.Sim) )
            {
                if ( target.Has(a.Sim ^ z.Sim) ) std::swap(b, z);
                else if ( target.Has(b.Sim ^ z.Sim) ) std::swap(a, z);
            }
        }
        g.Counter(a, b, z, sum, carry);
        score += 2*target.Has(sum.Sim) + 3*target.Has(carry.Sim);
        if ( carry.Lit != 0 ) next.push_back(carry);
        count -= c.K < 0 ? 2 : 3;
        if ( sum.Lit != 0 )
        {
            bits.push_back(sum);
            live.push_back(1);
            count++;
            if ( count > 1 ) propose((int)bits.size()-1);
        }
    }
    if ( allowed )
    {
        Row rest;
        for ( size_t i = 0; i < live.size(); i++ ) if ( live[i] ) rest.push_back(bits[i]);
        bits.swap(rest);
        return Zero;
    }
    for ( size_t i = 0; i < live.size(); i++ )
        if ( live[i] ) return bits[i];
    return Zero;
}
struct Stage
{
    Heap Parts[3];  // remaining bits, new sums, incoming carries
    int Score = 0;
    explicit Stage( int width )
    {
        for ( Heap & h : Parts ) h.resize(width);
    }
};

struct Rule { int Order, Reverse, HalfFirst, Kind, Height; int Flip = 0, Adapt = 0; };
typedef std::vector<Rule> Plan;

/**Function*************************************************************

  Synopsis    [Finds the maximum column height across a counter stage.]

***********************************************************************/
int Width( const Stage & s )
{
    int peak = 0;
    for ( size_t c = 0; c < s.Parts[0].size(); c++ )
        peak = std::max(peak, (int)(s.Parts[0][c].size()+s.Parts[1][c].size()+s.Parts[2][c].size()));
    return peak;
}

/**Function*************************************************************

  Synopsis    [Collects the live bits of a column in the selected order.]

***********************************************************************/
Row Gather( const Stage & stage, int col, int order, bool reverse, int flip = 0 )
{
    static const int perm[6][3] = { {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0} };
    Row row;
    if ( order < 6 )
        for ( int k : perm[order] )
        {
            const Row & src = stage.Parts[k][col];
            if ( (flip >> k) & 1 ) row.insert(row.end(), src.rbegin(), src.rend());
            else row.insert(row.end(), src.begin(), src.end());
        }
    else
    {
        const Row & rest = stage.Parts[0][col], & sums = stage.Parts[1][col], & carries = stage.Parts[2][col];
        if ( order & 2 ) row.insert(row.end(),rest.begin(),rest.end());
        const Row & a = (order & 1) ? carries : sums, & b = (order & 1) ? sums : carries;
        for ( size_t i = 0; i < std::max(a.size(),b.size()); i++ )
        {
            if ( i < a.size() ) row.push_back(a[i]);
            if ( i < b.size() ) row.push_back(b[i]);
        }
        if ( !(order & 2) ) row.insert(row.end(),rest.begin(),rest.end());
    }
    if ( reverse ) std::reverse(row.begin(), row.end());
    return row;
}

/**Function*************************************************************

  Synopsis    [Constructs the sum and carry of three bits and scores the observed matches.]

***********************************************************************/
void BuildCounter( const Logic & g, const SignatureIndex & target, Bit a, Bit b, Bit c, Bit & sum, Bit & carry, int & score )
{
    if ( !target.Has(a.Sim ^ b.Sim) )
    {
        if ( c.Lit != 0 && target.Has(a.Sim ^ c.Sim) ) std::swap(b,c);
        else if ( c.Lit != 0 && target.Has(b.Sim ^ c.Sim) ) std::swap(a,c);
    }
    g.Counter(a,b,c,sum,carry);
    if ( (a.Lit != 0) + (b.Lit != 0) + (c.Lit != 0) >= 2 )
    {
        int votes = 2*target.Has(sum.Sim) + 3*target.Has(carry.Sim);
        score += votes;
        if ( g.Measure )
        {
            g.Measure->Seen += votes;
            if ( !(sum.Sim == Zero.Sim || sum.Sim == One.Sim) ) g.Measure->Total += 2;
            if ( !(carry.Sim == Zero.Sim || carry.Sim == One.Sim) ) g.Measure->Total += 3;
        }
    }
}

/**Function*************************************************************

  Synopsis    [Counts up to seven equal-weight bits using full adders.]

  Description [Binary population count of at most seven equal-weight bits using four FAs.]

***********************************************************************/
void Counter7( const Logic & g, const SignatureIndex & target, const Row & row, int pos, int n, Bit out[3], int & score )
{
    Bit a[7] = {Zero,Zero,Zero,Zero,Zero,Zero,Zero};
    for ( int i = 0; i < n; i++ ) a[i] = row[pos+i];
    if ( g.Gia && n >= 5 )
    {
        // Different decompositions of a 7:3 counter have the same three
        // outputs. Select the two disjoint input triples with most evidence.
        int best = -1, order[7] = {};
        for ( int z = 0; z < 7; z++ )
            for ( int x = 0; x < 5; x++ )
                for ( int y = x+1; y < 6; y++ )
                    for ( int w = y+1; w < 7; w++ )
                    {
                        if ( z == x || z == y || z == w ) continue;
                        int v[7] = {x,y,w,0,0,0,z}, k = 3;
                        for ( int j = 0; j < 7; j++ )
                            if ( j != x && j != y && j != w && j != z ) v[k++] = j;
                        if ( v[0] > v[3] ) continue;
                        int value = 0;
                        for ( int j = 0; j <= 3; j += 3 )
                        {
                            Sig l = a[v[j]].Sim, m = a[v[j+1]].Sim, h = a[v[j+2]].Sim;
                            value += target.Has(l^m^h) + target.Has((l&m)|(h&(l^m)));
                        }
                        if ( value > best ) { best = value; std::copy(v,v+7,order); }
                    }
        Bit temp[7];
        for ( int j = 0; j < 7; j++ ) temp[j] = a[order[j]];
        std::copy(temp,temp+7,a);
    }
    Bit s0, s1, c0, c1, c2;
    BuildCounter(g,target,a[0],a[1],a[2],s0,c0,score);
    BuildCounter(g,target,a[3],a[4],a[5],s1,c1,score);
    BuildCounter(g,target,s0,s1,a[6],out[0],c2,score);
    BuildCounter(g,target,c0,c1,c2,out[1],out[2],score);
}

/**Function*************************************************************

  Synopsis    [Reads one bit of a packed simulation signature.]

***********************************************************************/
bool Test( const Sig & a, int i ) { return (a.W[i>>6] >> (i&63)) & 1; }
/**Function*************************************************************

  Synopsis    [Sets one bit of a packed simulation signature.]

***********************************************************************/
void Set( Sig & a, int i ) { a.W[i>>6] |= (word)1 << (i&63); }
/**Function*************************************************************

  Synopsis    [Chooses a common phase for signatures used in parity matching.]

***********************************************************************/
Sig Linear( Sig a ) { return a.W[0]&1 ? ~a : a; }

/**Function*************************************************************

  Synopsis    [Repairs a proposed stage using corroborated local counters.]

  Description [Groups for which both outputs are visible are reserved first.
  Other slots may take nearby unconsumed terms. Every occurrence stays in
  exactly one group or in the residual row.]

***********************************************************************/
Row Repair( const SignatureIndex & target, const Row & row, int nf, int nh, bool halfFirst )
{
    int n = (int)row.size(), start = 0;
    if ( nf < 0 || nh < 0 || nf > n/3 || nh > (n-3*nf)/2 ) return row;
    std::vector<std::vector<int>> groups(nf+nh);
    std::vector<char> used(n,0);
    std::vector<int> offset, size;
    auto points = [&](int i, int j, int k)
    {
        Sig x = row[i].Sim, y = row[j].Sim, z = k < 0 ? Sig() : row[k].Sim;
        return 2*(int)target.Has(x^y^z) + 3*(int)target.Has((x&y)|((x^y)&z));
    };
    for ( int t = 0; t < nf+nh; t++ )
    {
        int len = (halfFirst ? t < nh : t >= nf) ? 2 : 3;
        size.push_back(len); offset.push_back(start);
        if ( points(start,start+1,len==2 ? -1 : start+2) == 5 )
            for ( int j = start; j < start+len; j++ ) { used[j] = 1; groups[t].push_back(j); }
        start += len;
    }
    for ( int t = 0; t < nf+nh; t++ )
    {
        if ( !groups[t].empty() ) continue;
        std::vector<int> available;
        for ( int j = 0; j < n; j++ ) if ( !used[j] ) available.push_back(j);
        int pos = offset[t], len = size[t];
        if ( available.size() > 22 )
        {
            auto dist = [&](int a, int b) { return std::abs(a-pos) < std::abs(b-pos); };
            std::stable_sort(available.begin(),available.end(),dist);
            available.resize(22);
            std::sort(available.begin(),available.end());
        }
        int best = -1000000000;
        for ( int i = 0; i < (int)available.size()-len+1; i++ )
            for ( int j = i+1; j < (int)available.size()-(len-2); j++ )
                for ( int k = j+1; k < (len==2 ? j+2 : (int)available.size()); k++ )
                {
                    int a = available[i], b = available[j], c = len==2 ? -1 : available[k];
                    int distance = std::abs(a-pos)+std::abs(b-pos-1)+(c < 0 ? 0 : std::abs(c-pos-2));
                    int value = 1024*points(a,b,c)-distance;
                    if ( value <= best ) continue;
                    best = value; groups[t] = {a,b};
                    if ( c >= 0 ) groups[t].push_back(c);
                }
        for ( int j : groups[t] ) used[j] = 1;
    }
    Row result;
    std::fill(used.begin(),used.end(),0);
    auto append = [&](int j) {
        if ( !used[j] ) { result.push_back(row[j]); used[j]=1; }
    };
    for ( const auto & group : groups ) for ( int j : group ) append(j);
    for ( int j=0; j<n; j++ ) append(j);
    return result;
}

/**Function*************************************************************

  Synopsis    [Finds target parities in the span of one column's live bits.]

  Description [Row reduction recovers the contributing bit occurrences,
  regardless of the original parenthesization. Eight parity checks on the
  quotient space reject most target nodes before reconstructing their masks.]

***********************************************************************/
std::vector<Sig> Parities( const SignatureIndex & target, const Row & bits )
{
    Sig basis[256], mask[256];
    std::vector<int> pivots, free;
    for ( int i = 0; i < (int)bits.size(); i++ )
    {
        Sig s = Linear(bits[i].Sim), m;
        Set(m,i);
        for ( int j = 1; j < 256; j++ )
            if ( Test(s,j) )
            {
                if ( !Test(basis[j],j) ) { basis[j] = s; mask[j] = m; break; }
                s = s ^ basis[j]; m = m ^ mask[j];
            }
    }
    for ( int j = 1; j < 256; j++ )
        if ( Test(basis[j],j) ) pivots.push_back(j);
        else if ( free.size() < 8 ) free.push_back(j);
    for ( auto it = pivots.rbegin(); it != pivots.rend(); ++it )
        for ( int i : pivots )
        {
            if ( i == *it ) break;
            if ( Test(basis[i],*it) ) { basis[i] = basis[i] ^ basis[*it]; mask[i] = mask[i] ^ mask[*it]; }
        }
    unsigned char tab[32][256] = {};
    int bytes = 1;
    for ( int b = 0; b < 256; b++ )
    {
        unsigned val = 0;
        for ( int j = 0; j < (int)free.size(); j++ )
            if ( b == free[j] || (Test(basis[b],b) && Test(basis[b],free[j])) ) val |= 1u << j;
        if ( !val ) continue;
        bytes = 1+b/8;
        for ( int i = 0; i < 256; i++ )
            if ( (i >> (b&7)) & 1 ) tab[b/8][i] ^= (unsigned char)val;
    }
    std::vector<Sig> found;
    for ( const Sig & y : target.All )
    {
        int syndrome = 0;
        for ( int i = 0; i < bytes; i++ )
            syndrome ^= tab[i][(y.W[i/8] >> (8*(i&7))) & 255];
        if ( syndrome ) continue;
        Sig s, m;
        for ( int i : pivots ) if ( Test(y,i) ) { s = s ^ basis[i]; m = m ^ mask[i]; }
        if ( s == y ) found.push_back(m);
    }
    return found;
}

/**Function*************************************************************

  Synopsis    [Reconstructs counters whose sum is an observed column parity.]

  Description [The live masks partition the original token occurrences.
  An observed parity can consume only whole blocks of this partition. Its
  higher population-count bits distinguish binary counters from XOR cones.]

***********************************************************************/
Row AlgebraicTree( const Logic & g, const SignatureIndex & target, Heap columns )
{
    int width = (int)columns.size();
    columns.resize(width+2);
    Row outs;
    Counts stats;
    int score = 0;
    for ( int col = 0; col < width; col++ )
    {
        Row & row = columns[col];
        if ( row.size() >= 4 && row.size() < 249 )
        {
            std::vector<Sig> masks(row.size()), parities = Parities(target,row);
            for ( int j = 0; j < (int)masks.size(); j++ ) Set(masks[j],j);
            for ( ; ; )
            {
                int best = -1, bestRank = 0, split = -1;
                std::vector<int> take, selected;
                for ( int q = 0; q < (int)parities.size(); q++ )
                {
                    take.clear();
                    Sig joined;
                    for ( int j = 0; j < (int)masks.size(); j++ )
                    {
                        Sig common = masks[j] & parities[q];
                        if ( common == Sig() ) continue;
                        if ( !(common == masks[j]) || take.size() == 7 ) { take.clear(); break; }
                        take.push_back(j);
                        joined = joined ^ common;
                    }
                    int n = (int)take.size();
                    if ( n < 2 || !(joined == parities[q]) ) continue;
                    Sig low, mid, high;
                    for ( int j : take )
                    {
                        Sig c = low & row[j].Sim;
                        high = high ^ (mid & c);
                        mid = mid ^ c;
                        low = low ^ row[j].Sim;
                    }
                    int splitMask = -1;
                    if ( !target.Has(mid) || (n > 3 && !target.Has(high)) )
                    {
                        if ( n != 4 && n != 5 ) continue;
                        for ( int a = 0; a < n-2 && splitMask < 0; a++ )
                            for ( int b = a+1; b < n-1 && splitMask < 0; b++ )
                                for ( int c = b+1; c < n; c++ )
                                {
                                    Sig x = row[take[a]].Sim, y = row[take[b]].Sim, z = row[take[c]].Sim;
                                    Sig firstCarry = (x&y) | (z&(x^y));
                                    if ( target.Has(firstCarry) && target.Has(mid^firstCarry) )
                                    { splitMask = (1<<a)|(1<<b)|(1<<c); break; }
                                }
                        if ( splitMask < 0 ) continue;
                    }
                    if ( n > bestRank ) { best = q; bestRank = n; selected = take; split = splitMask; }
                }
                if ( best < 0 ) break;
                Row args;
                for ( int j : selected ) args.push_back(row[j]);
                Bit count[3];
                if ( split < 0 ) Counter7(g,target,args,0,(int)args.size(),count,score);
                else
                {
                    Row first, second;
                    for ( int i = 0; i < (int)args.size(); i++ )
                        ((split >> i) & 1 ? first : second).push_back(args[i]);
                    Bit parity;
                    BuildCounter(g,target,first[0],first[1],first[2],parity,count[1],score);
                    BuildCounter(g,target,parity,second[0],At(second,1),count[0],count[2],score);
                }
                for ( auto it = selected.rbegin(); it != selected.rend(); ++it )
                {
                    row.erase(row.begin()+*it); masks.erase(masks.begin()+*it);
                }
                row.push_back(count[0]); masks.push_back(parities[best]);
                parities.erase(parities.begin()+best);
                if ( count[1].Lit != 0 ) columns[col+1].push_back(count[1]);
                if ( count[2].Lit != 0 ) columns[col+(split < 0 ? 2 : 1)].push_back(count[2]);
            }
        }
        outs.push_back(Reduce(g,target,row,columns[col+1],stats,score));
    }
    return outs;
}

/**Function*************************************************************

  Synopsis    [Evaluates a legal parallel counter stage in a proposed order.]

  Description [A height-limited stage reduces only the excess bits in each
  column. The other stages group all available triples, optionally pairing
  the last two bits. Carries produced here belong to the following stage.]

***********************************************************************/
Stage Advance( const Logic & g, const SignatureIndex & target, const Stage & prev, Rule rule )
{
    int width = (int)prev.Parts[0].size();
    Stage next(width);
    Row links;
    for ( int col = 0; col < width; col++ )
    {
        Row row = Gather(prev, col, rule.Order, rule.Reverse != 0, rule.Flip);
        if ( rule.Adapt == 2 )
        {
            Row & incoming = next.Parts[2][col];
            row.insert(row.end(),incoming.begin(),incoming.end());
            incoming.clear();
        }
        int n = (int)row.size(), nf = n/3, nh = 0;
        if ( rule.Kind == 3 )
        {
            Row outgoing;
            int groups = std::max((n+3)/4,(int)links.size());
            for ( int j = 0; j < groups; j++ )
            {
                int k = 4*j, num = std::min(4,n-k);
                Bit link = At(links,j), sum, carry, co = Zero;
                if ( num >= 3 || rule.HalfFirst )
                {
                    BuildCounter(g,target,At(row,k),At(row,k+1),At(row,k+2),sum,co,next.Score);
                    BuildCounter(g,target,sum,At(row,k+3),link,sum,carry,next.Score);
                }
                else if ( link.Lit != 0 )
                    BuildCounter(g,target,At(row,k),At(row,k+1),link,sum,carry,next.Score);
                else
                {
                    for ( int i = 0; i < num; i++ ) Push(next.Parts[0],col,row[k+i]);
                    outgoing.push_back(Zero);
                    continue;
                }
                Push(next.Parts[1],col,sum);
                Push(next.Parts[2],col+1,carry);
                outgoing.push_back(co);
            }
            links.swap(outgoing);
            continue;
        }
        if ( rule.Kind == 4 )
        {
            int pos = 0;
            while ( pos+2 < n )
            {
                int num = std::min(7,n-pos);
                if ( num < 7 && !rule.HalfFirst ) num = 3;
                Bit out[3];
                Counter7(g,target,row,pos,num,out,next.Score);
                Push(next.Parts[1],col,out[0]);
                Push(next.Parts[2],col+1,out[1]);
                Push(next.Parts[2],col+2,out[2]);
                pos += num;
            }
            next.Parts[0][col].assign(row.begin()+pos,row.end());
            continue;
        }
        if ( rule.Kind == 0 )
        {
            int excess = std::max(0, n+(int)next.Parts[2][col].size()-rule.Height);
            nf = std::min(n/3, excess/2);
            nh = std::min((n-3*nf)/2, excess-2*nf);
        }
        else if ( rule.Kind == 2 ) nh = (n % 3 == 2);
        else if ( rule.Kind == 5 ) nh = (n > 2 && n % 3 == 2);
        else if ( rule.Kind == 6 ) nh = n % 3 == 2 && nf+2+(int)next.Parts[2][col].size() > rule.Height;
        else if ( rule.Kind == 7 && n % 3 == 2 )
        {
            Bit a = row[n-1], b = row[n-2];
            nh = target.Has(a.Sim^b.Sim) && target.Has(a.Sim&b.Sim);
        }
        if ( rule.Adapt && nf+nh > 0 ) row = Repair(target,row,nf,nh,rule.HalfFirst != 0);
        int used = 0;
        for ( int t = 0; t < nf+nh; t++ )
        {
            bool half = rule.HalfFirst ? t < nh : t >= nf;
            Bit a = row[used++], b = row[used++], c = half ? Zero : row[used++], sum, carry;
            BuildCounter(g, target, a, b, c, sum, carry, next.Score);
            Push(next.Parts[1], col, sum);
            Push(next.Parts[2], col+1, carry);
        }
        next.Parts[0][col].assign(row.begin()+used, row.end());
    }
    return next;
}

/**Function*************************************************************

  Synopsis    [Matches prefix carries for the final two operands.]

  Description [Group generate and propagate signals compose associatively.
  Each topology produces the same carries and sum. OR propagation is valid
  since a bit that both propagates and generates already fixes carry out.]

***********************************************************************/
Row PrefixAdd( const Logic & g, const SignatureIndex & target, const Row & a, const Row & b,
               int style, bool useOr, Meter & meter, const std::function<void(Bit &)> * align=NULL, bool carryIn=false )
{
    int n=(int)a.size();
    Row ps(n), gs(n), base(n);
    auto observe=[&](Bit x)
    {
        if ( x.Sim==Zero.Sim || x.Sim==One.Sim ) return;
        meter.Total++; meter.Seen+=target.Has(x.Sim);
    };
    for ( int i=0;i<n;i++ )
    {
        base[i]=g.Xor(a[i],b[i]);
        if ( align ) (*align)(base[i]);
        ps[i]=useOr ? g.Or(a[i],b[i]) : base[i];
        gs[i]=carryIn && !i ? g.Or(a[i],b[i]) : g.And(a[i],b[i]);
        if ( align ) { if ( useOr ) (*align)(ps[i]); (*align)(gs[i]); }
    }
    auto join=[&](int i,int j)
    {
        Bit link=g.And(ps[i],gs[j]);
        if ( align ) (*align)(link);
        gs[i]=g.Or(gs[i],link);
        ps[i]=g.And(ps[i],ps[j]);
        if ( align ) { (*align)(gs[i]); (*align)(ps[i]); }
        observe(link); observe(gs[i]); observe(ps[i]);
    };
    if ( style==0 )
        for ( int i=1;i<n;i++ ) join(i,i-1);
    else if ( style==1 )
        for ( int d=1;d<n;d*=2 )
            for ( int i=n-1;i>=d;i-- ) join(i,i-d);
    else if ( style==2 )
        for ( int d=1;d<n;d*=2 )
            for ( int mid=d;mid<n;mid+=2*d )
                for ( int i=mid;i<std::min(n,mid+d);i++ ) join(i,mid-1);
    else if ( style==3 )
    {
        int d=1;
        for ( ;d<n;d*=2 )
            for ( int i=2*d-1;i<n;i+=2*d ) join(i,i-d);
        for ( d/=4;d;d/=2 )
            for ( int i=3*d-1;i<n;i+=2*d ) join(i,i-d);
    }
    else if ( style == 6 )
    {
        for ( int i = 1; i < n; i += 2 ) join(i,i-1);
        for ( int d = 2; d < n; d *= 2 )
            for ( int i = (n % 2 ? n-2 : n-1); i > d; i -= 2 ) join(i,i-d);
        for ( int i = 2; i < n; i += 2 ) join(i,i-1);
    }
    else
    {
        int block=style==4 ? 4 : 8;
        for ( int start=0;start<n;start+=block )
        {
            for ( int i=start+1;i<std::min(n,start+block);i++ ) join(i,i-1);
            if ( start )
                for ( int i=start;i<std::min(n,start+block);i++ ) join(i,start-1);
        }
    }
    Row out(n);
    for ( int i=0;i<n;i++ ) out[i]=g.Xor(base[i],i ? gs[i-1] : carryIn ? One : Zero);
    return out;
}

/**Function*************************************************************

  Synopsis    [Detects expanded carry lookahead using interior propagate intervals.]

  Description [A fully expanded lookahead has a distinct signature: a generate bit
  gated by several successive propagate bits. Short interior intervals
  distinguish this structure from ripple and parallel-prefix adders.]

***********************************************************************/
bool HasExpandedCarry( const SignatureIndex & target, const Row & a, const Row & b )
{
    if ( a.size()<24 ) return false;
    int seen=0, total=0;
    for ( int i=4; i<(int)a.size(); i++ )
    {
        Sig prop=One.Sim;
        for ( int j=i; j>=std::max(0,i-8); j-- )
        {
            Sig term=prop&a[j].Sim&b[j].Sim;
            if ( j<=i-3 && Abc_TtCountOnes(term.W[0])+Abc_TtCountOnes(term.W[1])>=2 )
            {
                seen+=target.Has(term); total++;
            }
            prop=prop&(a[j].Sim^b[j].Sim);
        }
    }
    return total>=15 && seen>=2 && seen*50>=total;
}

/**Function*************************************************************

  Synopsis    [Builds a carry-lookahead adder using expanded propagate terms.]

***********************************************************************/
Row ExpandedCarry( const Logic & g, const SignatureIndex & target, const Row & a, const Row & b,
                   const std::function<void(Bit &)> * align, bool carryIn )
{
    int w=(int)a.size();
    Row prop(w), gen(w), out(w);
    auto observe=[&](Bit v) { if ( align ) (*align)(v); return v; };
    for ( int k=0; k<w; k++ )
    {
        prop[k]=observe(g.Xor(a[k],b[k]));
        gen[k]=observe(carryIn && !k ? g.Or(a[k],b[k]) : g.And(a[k],b[k]));
    }
    Bit previous=carryIn ? One : Zero;
    for ( int k=0; k<w; k++ )
    {
        out[k]=g.Xor(prop[k],previous);
        if ( k+1==w ) break;
        Bit prefix=One, partial=Zero;
        Row terms;
        for ( int j=k; j>=0 && prefix.Lit!=0; j-- )
        {
            Bit term=observe(g.And(prefix,gen[j]));
            if ( term.Lit!=0 )
            {
                terms.push_back(term);
                partial=observe(g.Or(partial,term));
            }
            prefix=observe(g.And(prefix,prop[j]));
        }
        // Logic synthesis can rebalance the OR of the generate terms.
        // Choose the grouping with the most matched intermediate cuts.
        int votes=0, levels=0;
        while ( terms.size()>1 )
        {
            size_t n=0;
            for ( size_t j=0; j<terms.size(); j+=2 )
            {
                Bit v=j+1<terms.size() ? observe(g.Or(terms[j],terms[j+1])) : terms[j];
                if ( j+1<terms.size() && !(v.Sim==Zero.Sim || v.Sim==One.Sim) )
                    { votes+=target.Has(v.Sim); levels++; }
                terms[n++]=v;
            }
            terms.resize(n);
        }
        previous=!terms.empty() && votes*2>levels ? terms.front() : partial;
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Infers a carry network from matched contiguous bit intervals.]

  Description [For adjacent low and high groups, P=P_h*P_l and
  G=G_h+P_h*G_l, where + denotes Boolean OR. Dynamic programming chooses
  a split with small unmatched cones independently for each generate and
  propagate. The chosen grouping preserves every carry.]

***********************************************************************/
Row IntervalAdder( const Logic & g, const SignatureIndex & target, const Row & a, const Row & b,
                   bool carryIn, const std::function<void(Bit &)> & align )
{
    int n=(int)a.size();
    struct Group
    {
        Sig P,G;
        double Pc=0,Gc=0;
        int Ps=0,Gs=0;
        Bit Prop={-2,0}, Gen={-2,0};
    };
    std::vector<Group> groups((size_t)n*n);
    auto at=[&](int hi,int lo)->Group & { return groups[(size_t)hi*n+lo]; };
    Row single(n);
    for ( int k=0; k<n; k++ )
    {
        Group & v=at(k,k);
        single[k]=g.Xor(a[k],b[k]); align(single[k]);
        v.Prop=single[k]; v.Gen=carryIn && !k ? g.Or(a[k],b[k]) : g.And(a[k],b[k]); align(v.Gen);
        v.P=v.Prop.Sim; v.G=v.Gen.Sim;
        v.Pc=target.Has(v.P) ? .2 : 1; v.Gc=target.Has(v.G) ? .2 : 1;
    }
    for ( int len=2; len<=n; len++ )
        for ( int lo=0,hi=len-1; hi<n; lo++,hi++ )
        {
            Group & v=at(hi,lo), & bit=at(hi,hi), & lower=at(hi-1,lo);
            v.P=bit.P&lower.P; v.G=bit.G|(bit.P&lower.G);
            v.Pc=v.Gc=1e20;
            for ( int m=lo; m<hi; m++ )
            {
                const Group & h=at(hi,m+1), & l=at(m,lo);
                double balance=.02*std::abs((hi-m)-(m-lo+1))/len;
                double pc=1+h.Pc+l.Pc+balance;
                double link=target.Has(h.P&l.G) ? .25 : 1+h.Pc+l.Gc;
                double gc=1+h.Gc+link+balance;
                if ( pc<v.Pc ) { v.Pc=pc; v.Ps=m; }
                if ( gc<v.Gc ) { v.Gc=gc; v.Gs=m; }
            }
            if ( target.Has(v.P) ) v.Pc=.25+.02*v.Pc;
            if ( target.Has(v.G) ) v.Gc=.25+.02*v.Gc;
        }
    std::function<Bit(int,int,bool)> build=[&](int hi,int lo,bool p)
    {
        Group & v=at(hi,lo);
        Bit & bit=p ? v.Prop : v.Gen;
        if ( bit.Lit!=-2 ) return bit;
        int m=p ? v.Ps : v.Gs;
        Bit prefix=build(hi,m+1,true);
        if ( p ) bit=g.And(prefix,build(m,lo,true));
        else
        {
            Bit link=g.And(prefix,build(m,lo,false)); align(link);
            bit=g.Or(build(hi,m+1,false),link);
        }
        align(bit); return bit;
    };
    Row out(n);
    for ( int k=0; k<n; k++ ) out[k]=g.Xor(single[k],k ? build(k-1,0,false) : carryIn ? One : Zero);
    return out;
}

/**Function*************************************************************

  Synopsis    [Selects a final adder using observed carry signatures.]

***********************************************************************/
Row BestPrefix( const Logic & g, const SignatureIndex & target, const Row & a, const Row & b,
                const std::function<void(Bit &)> * align=NULL, bool carryIn=false )
{
    if ( !target.PreferPrefix && HasExpandedCarry(target,a,b) ) return ExpandedCarry(g,target,a,b,align,carryIn);
    int first = 0, n = (int)a.size();
    while ( first < n && (a[first].Lit == 0 || b[first].Lit == 0) ) first++;
    if ( !carryIn && first == n )
    {
        Row out(n);
        for ( int i = 0; i < n; i++ ) out[i] = g.Xor(a[i],b[i]);
        return out;
    }
    // Zero columns often bypass the final adder in RTL. Its prefix origin
    // can differ from both product bit zero and the first live carry.
    std::vector<int> offsets = {0};
    if ( !carryIn && first ) offsets.push_back(first);
    for ( int delta : {1,2,3,4,8} )
        if ( !carryIn && first > delta ) offsets.push_back(first-delta);
    int best = 0, prop = 0, origin = 0;
    double rate = -1;
    for ( int offset : offsets )
    {
        Row x(a.begin()+offset,a.end()), y(b.begin()+offset,b.end());
        for ( int k = 0; k < 7; k++ )
            for ( int p = 0; p < 2; p++ )
            {
                Meter m;
                PrefixAdd({NULL},target,x,y,k,p!=0,m,NULL,carryIn);
                double q = (double)m.Seen/std::max(1,m.Total);
                if ( q > rate ) { rate = q; best = k; prop = p; origin = offset; }
            }
    }
    Meter m;
    Row x(a.begin()+origin,a.end()), y(b.begin()+origin,b.end());
    Row out;
    for ( int i = 0; i < origin; i++ ) out.push_back(g.Xor(a[i],b[i]));
    Row upper = PrefixAdd(g,target,x,y,best,prop!=0,m,align,carryIn);
    out.insert(out.end(),upper.begin(),upper.end());
    return out;
}

/**Function*************************************************************

  Synopsis    [Adds the final two rows of a column reduction.]

***********************************************************************/
Row Finish( const Logic & g, const SignatureIndex & target, const Stage & stage, int & score )
{
    if ( Width(stage)>2 ) return Row();
    int width = (int)stage.Parts[0].size();
    if ( g.Gia && width>=12 )
    {
        Row a,b;
        for ( int k=0;k<width;k++ )
        {
            Row col=Gather(stage,k,0,false);
            a.push_back(At(col,0));b.push_back(At(col,1));
        }
        return BestPrefix(g,target,a,b);
    }
    Bit carry = Zero;
    Row outs;
    for ( int k = 0; k < width; k++ )
    {
        Row row = Gather(stage, k, 0, false);
        Bit sum, next;
        BuildCounter(g, target, At(row,0), At(row,1), carry, sum, next, score);
        outs.push_back(sum);
        carry = next;
    }
    return outs;
}

/**Function*************************************************************

  Synopsis    [Infers a sequence of high-scoring carry-save reduction stages.]

  Description [Only counter schedules are fitted; no reference circuits or
  target node functions are imported. Order is selected again at each stage,
  allowing the grouping to change with the local height of the bit heap.]

***********************************************************************/
struct Fit { Layout Form; Plan Rules; int Score = -1; };

/**Function*************************************************************

  Synopsis    [Fits candidate column reduction schedules and records their scores.]

***********************************************************************/
void Infer( const SignatureIndex & target, const Heap & initial, Layout form, Fit fits[5], int kinds = 5 )
{
    Stage start((int)initial.size());
    start.Parts[0] = initial;
    int maxHeight = Width(start);
    for ( int kind = 0; kind < kinds; kind++ )
    {
        Stage cur = start;
        Plan path;
        std::vector<int> heights(1, 2);
        while ( heights.back() < maxHeight ) heights.push_back(3*heights.back()/2);
        if ( heights.size() > 1 ) heights.pop_back();
        int score = 0;
        while ( Width(cur) > 2 )
        {
            if ( path.size() >= initial.size() ) break;
            int height = heights.back();
            if ( heights.size() > 1 ) heights.pop_back();
            Stage top((int)initial.size());
            Rule chosen = {};
            top.Score = -1;
            for ( int order = 0; order < (path.empty() ? 1 : (kind >= 3 ? 10 : 6)); order++ )
                for ( int rev = 0; rev < 2; rev++ )
                    for ( int half = 0; half < (kind == 1 ? 1 : 2); half++ )
                    {
                        Rule rule = {order,rev,half,kind,height};
                        Stage attempt = Advance({NULL},target,cur,rule);
                        if ( attempt.Score > top.Score )
                        {
                            chosen = rule;
                            top = std::move(attempt);
                        }
                    }
            score += top.Score;
            path.push_back(chosen);
            cur = std::move(top);
        }
        if ( Width(cur) > 2 ) continue;
        Finish({NULL}, target, cur, score);
        if ( score > fits[kind].Score ) fits[kind] = {form,std::move(path),score};
    }
}

/**Function*************************************************************

  Synopsis    [Fits boundary half adders and the transition between two stages.]

  Description [Several choices can have the same present-stage score. A
  second stage distinguishes the carry ordering and treatment of short
  columns. The best intermediate boundary is retained for local completion.]

***********************************************************************/
Plan LookAhead( const SignatureIndex & target, const Heap & heap, int & quality )
{
    int width = (int)heap.size();
    Stage stage(width);
    stage.Parts[0] = heap;
    Plan path;
    quality = 0;
    while ( Width(stage) > 2 && path.size() < heap.size() )
    {
        int height = (2*Width(stage)+2)/3;
        double best = -1e30;
        int bestNow = 0;
        Rule chosen = {};
        Stage top(width);
        for ( int kind : {1,2,5,6,7} )
            for ( int rev = 0; rev < 2; rev++ )
                for ( int order = 0; order < (path.empty() ? 1 : 6); order++ )
                {
                    Rule r = {order,rev,0,kind,height};
                    Meter m;
                    Stage next = Advance({NULL,&m},target,stage,r);
                    int now = 3*m.Seen-2*m.Total;
                    if ( now < bestNow/2 && best > 0 ) continue;
                    int look = -1000000000;
                    int h = (2*Width(next)+2)/3;
                    for ( int o = 0; o < 6; o++ )
                    {
                        Meter v;
                        Advance({NULL,&v},target,next,{o,rev,0,kind,h});
                        look = std::max(look,3*v.Seen-2*v.Total);
                    }
                    double grade = now + 0.8*look;
                    if ( grade > best )
                    {
                        best = grade; bestNow = now; chosen = r;
                        top = std::move(next);
                    }
                }
        if ( bestNow <= 0 ) break;
        path.push_back(chosen);
        quality += bestNow;
        stage = std::move(top);
    }
    return path;
}

struct RowRule { int Size, Reverse, CarryFirst, Interleave; };

/**Function*************************************************************

  Synopsis    [Compresses aligned rows while preserving column weights.]

  Description [Keep row offsets, including leading zeros, when applying a word compressor.]

***********************************************************************/
Heap RowStage( const Logic & g, const SignatureIndex & target, const Heap & rows, RowRule rule, int & score )
{
    int height = (int)rows.size(), width = (int)rows[0].size();
    Heap left, sums, carries;
    auto at = [&](int r, int col) { return rows[rule.Reverse ? height-1-r : r][col]; };
    int k = 0;
    for ( ; k+2 < height; )
    {
        int count = std::min(rule.Size, height-k);
        Row sumsHere(width,Zero), carriesHere(width,Zero);
        Bit link = Zero;
        for ( int i = 0; i < width; i++ )
        {
            Bit sum, carry;
            BuildCounter(g,target,at(k,i),at(k+1,i),at(k+2,i),sum,carry,score);
            if ( count == 4 )
            {
                Bit co = carry;
                BuildCounter(g,target,sum,at(k+3,i),link,sum,carry,score);
                link = co;
            }
            sumsHere[i] = sum;
            if ( i+1 < width ) carriesHere[i+1] = carry;
        }
        sums.push_back(std::move(sumsHere));
        carries.push_back(std::move(carriesHere));
        k += count;
    }
    for ( ; k < height; k++ ) left.push_back(rows[rule.Reverse ? height-1-k : k]);
    if ( rule.CarryFirst ) sums.swap(carries);
    Heap out;
    if ( rule.Interleave & 2 ) out.swap(left);
    if ( rule.Interleave & 1 )
        for ( size_t j = 0; j < sums.size(); j++ )
        {
            out.push_back(std::move(sums[j]));
            out.push_back(std::move(carries[j]));
        }
    else
    {
        for ( Row & row : sums ) out.push_back(std::move(row));
        for ( Row & row : carries ) out.push_back(std::move(row));
    }
    for ( Row & row : left ) out.push_back(std::move(row));
    return out;
}

typedef std::vector<RowRule> RowPlan;

/**Function*************************************************************

  Synopsis    [Adds one or two equal-width rows and rejects incomplete reductions.]

***********************************************************************/
Row FinishRows( const Logic & g, const SignatureIndex & target, const Heap & rows, int & score )
{
    if ( rows.empty() || rows.size()>2 || rows[0].empty() ||
         (rows.size()==2 && rows[1].size()!=rows[0].size()) ) return Row();
    if ( g.Gia && rows[0].size()>=12 && rows.size()==2 )
        return BestPrefix(g,target,rows[0],rows[1]);
    Bit carry = Zero;
    Row outs;
    for ( int i = 0; i < (int)rows[0].size(); i++ )
    {
        Bit sum, next;
        BuildCounter(g,target,rows[0][i],rows.size() == 2 ? rows[1][i] : Zero,carry,sum,next,score);
        outs.push_back(sum);
        carry = next;
    }
    return outs;
}

/**Function*************************************************************

  Synopsis    [Fits row-aligned 3:2 and 4:2 compressors to the simulated AIG.]

  Description [In a 4:2 compressor the carry of the first full adder is
  the fifth input in the next column. Row permutations preserve weights.]

***********************************************************************/
RowPlan InferRows( const SignatureIndex & target, const Heap & initial, int & bestScore )
{
    RowPlan best;
    bestScore = -1;
    for ( int size = 3; size <= 4; size++ )
    {
        Heap cur = initial;
        RowPlan plan;
        int total = 0;
        for ( ; cur.size() > 2; )
        {
            int bestStep = -1, cost = 0;
            Heap top;
            RowRule chosen = {};
            for ( int rev = 0; rev < 2; rev++ )
                for ( int inv = 0; inv < 2; inv++ )
                    for ( int pack = 0; pack < 4; pack++ )
                    {
                        RowRule rule = {size,rev,inv,pack};
                        int curr = 0;
                        Heap next = RowStage({NULL},target,cur,rule,curr);
                        int look = 0;
                        if ( next.size() <= 2 ) FinishRows({NULL},target,next,look);
                        else
                        {
                            int l0 = 0, l1 = 0;
                            RowStage({NULL},target,next,{size,0,0,0},l0);
                            RowStage({NULL},target,next,{size,1,0,0},l1);
                            look = std::max(l0,l1);
                        }
                        if ( curr+look > bestStep )
                        {
                            bestStep = curr+look;
                            chosen = rule;
                            top = std::move(next);
                            cost = curr;
                        }
                    }
            total += cost;
            plan.push_back(chosen);
            cur = std::move(top);
        }
        FinishRows({NULL},target,cur,total);
        if ( total > bestScore ) { bestScore = total; best = plan; }
    }
    return best;
}

struct QueueRule { int Size, Reverse, CarryFirst, Level, Remainder; };

/**Function*************************************************************

  Synopsis    [Infers counter trees whose columns are reduced in arrival order.]

  Description [The carry outputs of a population counter can travel one or
  two columns. FIFO and level-ordered grouping make different intermediate
  signals even though every group preserves the integer sum.]

***********************************************************************/
Row CompressColumns( const Logic & g, const SignatureIndex & target, const Heap & heap, QueueRule rule, int & score )
{
    struct Entry { Bit Value; int Level; };
    int width = (int)heap.size();
    std::vector<std::vector<Entry>> carries(width+2);
    Stage last(width);
    for ( int col = 0; col < width; col++ )
    {
        std::vector<Entry> active;
        for ( Bit b : heap[col] ) active.push_back({b,0});
        if ( rule.Reverse ) std::reverse(active.begin(),active.end());
        if ( rule.CarryFirst ) active.insert(active.begin(),carries[col].begin(),carries[col].end());
        else active.insert(active.end(),carries[col].begin(),carries[col].end());
        int first = 0;
        while ( (int)active.size()-first > 2 )
        {
            int avail = (int)active.size()-first, n = std::min(rule.Size,avail);
            if ( n < rule.Size && rule.Remainder ) n = 3;
            if ( rule.Level )
                std::stable_sort(active.begin()+first,active.end(),[](const Entry & a, const Entry & b) { return a.Level < b.Level; });
            Row inputs;
            int level = 0;
            for ( int j = 0; j < n; j++ )
            {
                inputs.push_back(active[first].Value);
                level = std::max(level,active[first++].Level);
            }
            Bit out[3] = {Zero,Zero,Zero};
            if ( n == 3 ) BuildCounter(g,target,inputs[0],inputs[1],inputs[2],out[0],out[1],score);
            else Counter7(g,target,inputs,0,n,out,score);
            if ( out[0].Lit != 0 ) active.push_back({out[0],level+1});
            for ( int j = 1; j < 3; j++ )
                if ( out[j].Lit != 0 ) carries[col+j].push_back({out[j],level+1});
        }
        for ( ; first < (int)active.size(); first++ ) last.Parts[0][col].push_back(active[first].Value);
    }
    return Finish(g,target,last,score);
}

struct Regular { Layout Form; Rule Later; int FirstRev, Grade; };

/**Function*************************************************************

  Synopsis    [Computes the successive Dadda height limits for a partial-product heap.]

***********************************************************************/
std::vector<int> Heights( int height )
{
    std::vector<int> levels(1,2);
    while ( levels.back() < height ) levels.push_back(3*levels.back()/2);
    if ( levels.size() > 1 ) levels.pop_back();
    std::reverse(levels.begin(),levels.end());
    return levels;
}

/**Function*************************************************************

  Synopsis    [Samples windows of adjacent columns for fitting regular counter schedules.]

***********************************************************************/
Heap Sample( const Heap & heap )
{
    if ( heap.size() <= 48 ) return heap;
    Heap sample;
    // The preceding columns supply incoming carries to each sampled window.
    for ( int f : {1,3,4,5,7} )
    {
        int start = (int)heap.size()*f/8-3;
        for ( int j = 0; j < 7; j++ ) sample.push_back(heap[start+j]);
        sample.resize(sample.size()+2);
    }
    return sample;
}

/**Function*************************************************************

  Synopsis    [Infers regular counter ordering from a sample of adjacent columns.]

  Description [Input order, sum/carry placement, and reversal within each
  group are independent choices. A second stage exposes distinctions that
  are invisible in the first. Only shortlisted rules are expanded to the
  full word width.]

***********************************************************************/
void FitRegular( const SignatureIndex & target, Encoding enc, Fit final[6], double & coverage, int & topKind )
{
    std::vector<Regular> seeds[6];
    for ( int v = 0; v < (enc.Step ? 5 : 1); v++ )
    {
        Layout form = v == 0 ? Layout{0,0,4} : v == 1 ? Layout{} : v == 2 ? Layout{0,2,4} :
                      v == 3 ? Layout{1,0,4} : Layout{(int)target.Inputs.size(),0,4};
        Heap full = Products({NULL},target.Inputs,enc,form);
        int h = 0;
        for ( const Row & r : full ) h = std::max(h,(int)r.size());
        std::vector<int> dh = Heights(h);
        Heap probe = Sample(full);
        Stage first((int)probe.size());
        first.Parts[0].swap(probe);
        for ( int kind = 0; kind < 6; kind++ )
            for ( int reverse = 0; reverse < 2; reverse++ )
                for ( int half = 0; half < ((kind == 0 || kind == 3 || kind == 4) ? 2 : 1); half++ )
                {
                    Meter a;
                    Rule r = {0,reverse,half,kind,dh[0]};
                    Stage firstOut = Advance({NULL,&a},target,first,r);
                    if ( a.Seen*2 < a.Total ) continue;
                    for ( int order = 0; order < 6; order++ )
                        for ( int flip = 0; flip < 8; flip++ )
                        {
                            Rule next = {order,0,half,kind,dh[std::min(1,(int)dh.size()-1)],flip};
                            Meter b;
                            Advance({NULL,&b},target,firstOut,next);
                            int grade = 3*(a.Seen+b.Seen)-2*(a.Total+b.Total);
                            auto & list = seeds[kind];
                            if ( list.size() == 4 && grade <= list.back().Grade ) continue;
                            Regular rec = {form,next,reverse,grade};
                            auto it = std::find_if(list.begin(),list.end(),[&](const Regular & o){ return grade >= o.Grade; });
                            if ( it != list.end() && it->Grade == grade ) continue;
                            list.insert(it,rec);
                            if ( list.size() > 4 ) list.pop_back();
                        }
                }
    }
    double kept[6] = {};
    coverage = 0; topKind = 0;
    for ( int k = 0; k < 6; k++ )
        for ( const Regular & rec : seeds[k] )
        {
            Heap heap = Products({NULL},target.Inputs,enc,rec.Form);
            Stage stage((int)heap.size());
            stage.Parts[0].swap(heap);
            std::vector<int> dh = Heights(Width(stage));
            Meter m;
            Plan path;
            while ( Width(stage) > 2 && path.size() < target.Inputs.size() )
            {
                Rule r = rec.Later;
                r.Height = dh[std::min(path.size(),dh.size()-1)];
                if ( path.empty() ) { r.Order = r.Flip = 0; r.Reverse = rec.FirstRev; }
                Meter step;
                Stage nxt = Advance({NULL,&step},target,stage,r);
                if ( !step.Total ) break;
                m.Seen += step.Seen; m.Total += step.Total;
                path.push_back(r);
                stage = std::move(nxt);
            }
            if ( Width(stage) > 2 ) continue;
            int dummy = 0;
            Finish({NULL,&m},target,stage,dummy);
            int grade = 3*m.Seen-2*m.Total;
            if ( grade > final[k].Score )
            {
                final[k] = {rec.Form,std::move(path),grade};
                double frac = (double)m.Seen / std::max(1,m.Total);
                kept[k] = frac;
            }
        }
    topKind = (int)(std::max_element(kept,kept+6)-kept);
    coverage = kept[topKind];
}

/**Function*************************************************************

  Synopsis    [Scores consistent carry/sum orderings over complete reductions.]

***********************************************************************/
void FullRules( const SignatureIndex & target, Encoding enc, Fit best[6], double rates[6] )
{
    for ( int v = 0; v < (enc.Step ? 10 : 1); v++ )
    {
        Layout form;
        form.Correct = 4;
        if ( v == 1 ) form.ConstOrder = -1;
        if ( v == 2 ) form.First = 2;
        if ( v == 3 ) form.Extend = 1;
        if ( v == 4 ) form.CarryBits = 1;
        if ( v == 5 ) { form.CarryBits = 1; form.ConstOrder = -1; }
        if ( v == 6 ) form.Correct = 3;
        if ( v == 7 ) { form.Correct = 1; form.ConstOrder = -1; }
        if ( v >= 8 ) { form.TopSlot = true; form.First = v == 9 ? 2 : 0; }
        Heap heap = Products({NULL},target.Inputs,enc,form);
        Stage start((int)heap.size());
        start.Parts[0].swap(heap);
        auto dh = Heights(Width(start));
        for ( int kind : {0,1,2,3,4,5} )
            for ( int rev = 0; rev < (enc.Step ? 1 : 2); rev++ )
                for ( int order = 0; order < (kind == 3 || kind == 1 || kind == 2 ? 10 : 6); order++ )
                {
                    Stage stage = start;
                    Meter m;
                    Plan path;
                    while ( Width(stage) > 2 && path.size() < target.Inputs.size() )
                    {
                        Rule rule = {path.empty() ? 0 : order,path.empty() ? rev : 0,0,kind,dh[std::min(path.size(),dh.size()-1)]};
                        Meter step;
                        Stage next = Advance({NULL,&step},target,stage,rule);
                        if ( !step.Total || (path.size() < 3 && step.Seen < 0.5*step.Total) ) break;
                        m.Seen += step.Seen; m.Total += step.Total;
                        path.push_back(rule);
                        stage = std::move(next);
                    }
                    if ( Width(stage) > 2 ) continue;
                    int dummy = 0;
                    Finish({NULL,&m},target,stage,dummy);
                    double rate = (double)m.Seen/std::max(1,m.Total);
                    if ( rate > rates[kind] )
                    {
                        rates[kind] = rate;
                        best[kind] = {form,std::move(path),3*m.Seen-2*m.Total};
                    }
                }
    }
}

/**Function*************************************************************

  Synopsis    [Rebuilds the reduction chosen during schedule fitting.]

***********************************************************************/
Row Replay( const Logic & g, const SignatureIndex & target, const Row & ins, Encoding enc, const Fit & fit )
{
    Stage stage((int)ins.size());
    stage.Parts[0] = Products(g,ins,enc,fit.Form);
    for ( Rule r : fit.Rules ) stage = Advance(g,target,stage,r);
    if ( Width(stage) > 2 ) return Row();
    int dummy = 0;
    return Finish(g,target,stage,dummy);
}

/**Function*************************************************************

  Synopsis    [Consumes locally visible population counters across a bit heap.]

  Description [The search commits complete, disjoint cells in rounds before
  doing any fallback arithmetic. A high-weight raw group can therefore be
  recovered while hidden cells in lower columns are still unresolved.]

***********************************************************************/
struct PopGroup { int Column, Grade; std::vector<int> Ids; };
struct PopPlan
{
    Encoding Enc;
    Layout Form;
    std::vector<std::vector<PopGroup>> Stages;
    double Fraction = 0;
};

/**Function*************************************************************

  Synopsis    [Applies disjoint population counters to one column-reduction stage.]

***********************************************************************/
Heap PopApply( const Logic & g, const SignatureIndex & target, Heap h, const std::vector<PopGroup> & groups )
{
    int width = (int)h.size(), score=0;
    Heap fresh(width);
    std::vector<std::vector<char>> used(width);
    for ( int i=0; i < width; i++ ) used[i].resize(h[i].size());
    for ( const PopGroup & group : groups )
    {
        int i=group.Column;
        Row a;
        for ( int j : group.Ids ) { a.push_back(h[i][j]); used[i][j]=1; }
        Bit r[3];
        Counter7(g,target,a,0,(int)a.size(),r,score);
        for ( int k=0; k<3 && i+k<width; k++ ) if ( r[k].Lit!=0 ) fresh[i+k].push_back(r[k]);
    }
    for ( int i=0; i<width; i++ )
        for ( int j=0; j<(int)h[i].size(); j++ ) if ( !used[i][j] ) fresh[i].push_back(h[i][j]);
    return fresh;
}

/**Function*************************************************************

  Synopsis    [Fits disjoint population counters to the partial-product heap.]

***********************************************************************/
PopPlan FitPop( const SignatureIndex & target, Encoding enc )
{
    PopPlan plan={enc,{}, {},0};
    Heap h=Products({NULL},target.Inputs,enc,plan.Form);
    int width=(int)h.size(), start=0, removed=0;
    for ( const Row & row : h ) start += (int)row.size();
    for ( int pass=0; pass<18; pass++ )
    {
        std::vector<PopGroup> stage;
        for ( int i=0; i<width; i++ )
        {
            const Row & row=h[i];
            if ( row.size()<2 || row.size()>=249 ) continue;
            std::vector<PopGroup> possible;
            for ( Sig mask : Parities(target,row) )
            {
                PopGroup group={i,0,{}};
                Sig low,mid,high;
                for ( int j=0; j<(int)row.size() && group.Ids.size()<=7; j++ ) if ( Test(mask,j) )
                {
                    group.Ids.push_back(j);
                    Sig c=low&row[j].Sim;
                    high=high^(mid&c); mid=mid^c; low=low^row[j].Sim;
                }
                int n=(int)group.Ids.size();
                if ( n<2 || n>7 ) continue;
                bool a=target.Has(mid), b= n<4 || target.Has(high);
                if ( !(a&&b) && (pass<3 || n<5 || !(a||b)) ) continue;
                group.Grade = 10*(int)(a&&b) + n;
                possible.push_back(std::move(group));
            }
            std::sort(possible.begin(),possible.end(),[](const PopGroup & a,const PopGroup & b) {
                return a.Grade!=b.Grade ? a.Grade>b.Grade : a.Ids<b.Ids;
            });
            std::vector<char> used(row.size());
            for ( PopGroup & g : possible )
            {
                if ( std::any_of(g.Ids.begin(),g.Ids.end(),[&](int j){return used[j]!=0;}) ) continue;
                if ( (int)g.Ids.size()==2 && pass<2 ) continue;
                for ( int j : g.Ids ) used[j]=1;
                removed+=(int)g.Ids.size() - (g.Ids.size()>=4 ? 3:2);
                stage.push_back(std::move(g));
            }
        }
        if ( stage.empty() ) break;
        h=PopApply({NULL},target,std::move(h),stage);
        plan.Stages.push_back(std::move(stage));
    }
    plan.Fraction=(double)removed/std::max(1,start-width);
    return plan;
}

/**Function*************************************************************

  Synopsis    [Replays the inferred population counters and finishes the product.]

***********************************************************************/
Row MakePop( const Logic & g, const SignatureIndex & target, const Row & ins, const PopPlan & plan )
{
    Heap h=Products(g,ins,plan.Enc,plan.Form);
    // Keep the same abstract token slots when simplification removes a bit.
    // Only use a stored grouping when all indexed occurrences still exist.
    for ( const auto & stage : plan.Stages )
    {
        bool valid=true;
        for ( const PopGroup & group : stage )
            for ( int j : group.Ids ) if ( j>=(int)h[group.Column].size() ) valid=false;
        if ( !valid ) break;
        h=PopApply(g,target,std::move(h),stage);
    }
    h.resize(ins.size()+1);
    Counts stats; int score=0;
    Row out;
    for ( int j=0;j<(int)ins.size();j++ ) out.push_back(Reduce(g,target,h[j],h[j+1],stats,score));
    return out;
}

/**Function*************************************************************

  Synopsis    [Finds wide word counters by solving column parity equations.]

  Description [A column in the middle of the word supplies proposed groups
  of three or seven rows. Independent columns test each proposed word cell.
  An observed triple also proposes a 4:2 cell, whose sum includes the first
  carry from the preceding bit. Disjoint high-scoring groups form a stage.]

***********************************************************************/
struct WideOp { std::vector<int> Id; };
struct WidePlan
{
    Encoding Enc;
    Layout Form;
    std::vector<WideOp> Ops;
    double Rate = 0;
};

/**Function*************************************************************

  Synopsis    [Computes signatures for the outputs of a candidate word compressor.]

***********************************************************************/
int WideValues( const Logic & g, const SignatureIndex & target, const Heap & rows, const WideOp & op,
                int col, Bit out[3], int & dummy )
{
    const std::vector<int> & id = op.Id;
    if ( id.size() == 4 )
    {
        Bit a=rows[id[0]][col], b=rows[id[1]][col], c=rows[id[2]][col];
        Bit p, co, link=Zero;
        g.Counter(a,b,c,p,co);
        if ( col )
        {
            a=rows[id[0]][col-1]; b=rows[id[1]][col-1]; c=rows[id[2]][col-1];
            link=g.Or(g.And(a,b),g.And(g.Xor(a,b),c));
        }
        g.Counter(p,rows[id[3]][col],link,out[0],out[1]);
        return 2;
    }
    if ( id.size() == 3 )
    {
        g.Counter(rows[id[0]][col],rows[id[1]][col],rows[id[2]][col],out[0],out[1]);
        return 2;
    }
    Row a;
    for ( int j : id ) a.push_back(rows[j][col]);
    Counter7(g,target,a,0,(int)a.size(),out,dummy);
    return 3;
}

void AddQuad( const Logic & g, const SignatureIndex & target, Heap & rows, const WideOp & op, Meter & m, bool adapt );

/**Function*************************************************************

  Synopsis    [Builds the outputs of a word compressor and records matching signatures.]

***********************************************************************/
void AddWide( const Logic & g, const SignatureIndex & target, Heap & rows, const WideOp & op, Meter & m )
{
    if ( op.Id.size() == 4 ) { AddQuad(g,target,rows,op,m,true); return; }
    int width = (int)rows[0].size(), count = op.Id.size() >= 5 ? 3 : 2;
    Heap out(count,Row(width,Zero));
    int dummy = 0;
    for ( int i = 0; i < width; i++ )
    {
        Bit vals[3];
        WideValues(g,target,rows,op,i,vals,dummy);
        int n = 0;
        for ( int id : op.Id ) n += rows[id][i].Lit != 0;
        for ( int k = 0; k < count && i+k < width; k++ )
        {
            out[k][i+k] = vals[k];
            if ( n > 1 && vals[k].Lit != 0 ) { m.Seen += target.Has(vals[k].Sim); m.Total++; }
        }
    }
    for ( Row & row : out ) rows.push_back(std::move(row));
}

/**Function*************************************************************

  Synopsis    [Scores a candidate word compressor against the signature index.]

***********************************************************************/
int GradeWide( const SignatureIndex & target, const Heap & rows, const WideOp & op )
{
    int width = (int)rows[0].size(), hit = 0, count = 0, run = 0, longest = 0;
    int step = std::max(1,width/40);
    for ( int i = step/2; i < width; i += step )
    {
        int active = 0;
        for ( int j : op.Id ) active += !(rows[j][i].Sim == Zero.Sim);
        if ( active < (int)op.Id.size()-1 || active < 3 ) continue;
        Sig p, c, high;
        if ( op.Id.size() == 4 )
        {
            Sig a=rows[op.Id[0]][i].Sim, b=rows[op.Id[1]][i].Sim, z=rows[op.Id[2]][i].Sim;
            Sig d=rows[op.Id[3]][i].Sim, link;
            if ( i )
            {
                Sig u=rows[op.Id[0]][i-1].Sim, v=rows[op.Id[1]][i-1].Sim, w=rows[op.Id[2]][i-1].Sim;
                link=(u&v)|((u^v)&w);
            }
            Sig t=a^b^z;
            p=t^d^link; c=(t&d)|((t^d)&link);
        }
        else
            for ( int j : op.Id )
            {
                Sig v = rows[j][i].Sim, low = p&v;
                high = high^(c&low); c = c^low; p = p^v;
            }
        int slots = op.Id.size() >= 5 ? 3 : 2;
        int seen = target.Has(p)+target.Has(c)+(slots == 3 && target.Has(high));
        run = seen == slots ? run+1 : 0;
        longest = std::max(longest,run);
        hit += seen; count += slots;
    }
    if ( count < 6 || (hit < .70*count && longest < 4) ) return 0;
    return (int)(1000.0*hit/count) + 3*std::min(longest,20) + ((int)op.Id.size()-3)*110;
}

/**Function*************************************************************

  Synopsis    [Chooses interchangeable carries at the edges of a word compressor.]

  Description [Every choice realizes four input words as two result words.
  The adjacent output parity distinguishes a carry chained to the next bit
  from an equal-weight carry retained in the second result word.]

***********************************************************************/
/**Function*************************************************************

  Synopsis    [Builds a transfer function from its truth table.]

  Description [A local truth table realizes a redundant carry even when optimization
  has changed its dependence on the incoming fifth bit.]

***********************************************************************/
Bit TransferLut( const Logic & g, const Bit * a, unsigned table, int n )
{
    if ( !n ) return table & 1 ? One : Zero;
    int half = 1 << (n-1);
    unsigned mask = (1u << half)-1u;
    unsigned low = table & mask, high = (table >> half) & mask;
    if ( low == high ) return TransferLut(g,a,low,n-1);
    Bit x = TransferLut(g,a,low,n-1), y = TransferLut(g,a,high,n-1);
    return g.Or(g.And(Inv(a[n-1]),x),g.And(a[n-1],y));
}

/**Function*************************************************************

  Synopsis    [Compresses four aligned rows using a selected carry structure.]

***********************************************************************/
void AddQuad( const Logic & g, const SignatureIndex & target, Heap & rows, const WideOp & op, Meter & m, bool adapt )
{
    int width=(int)rows[0].size(), score=0;
    Row sum(width), carries(width,Zero);
    Bit link=Zero;
    for ( int i=0; i<width; i++ )
    {
        Bit a[4];
        Sig next;
        for ( int j=0; j<4; j++ )
        {
            a[j]=rows[op.Id[j]][i];
            if ( i+1<width ) next=next^rows[op.Id[j]][i+1].Sim;
        }
        int pick=3, exchange=0, best=-1, tie=-1;
        auto support = [&](Sig f) { return target.Has(f) ? 3 : f==Zero.Sim || f==One.Sim ? 1 : 0; };
        auto grade = [&](Sig fwd, Sig ext)
        {
            int value=4*support(ext)+support(fwd);
            return i+1<width ? value+9*support(next^fwd) : value;
        };
        if ( adapt )
            for ( int t=3;t>=0;t-- )
            {
                Sig x=a[(t+1)%4].Sim, y=a[(t+2)%4].Sim, z=a[(t+3)%4].Sim;
                Sig p=x^y^z, u=(x&y)|((x^y)&z), v=(p&a[t].Sim)|((p^a[t].Sim)&link.Sim);
                for ( int swap=0;swap<2;swap++ )
                {
                    int score=grade(swap?v:u,swap?u:v);
                    if ( score>best ) { pick=t;exchange=swap;best=score; }
                }
            }
        static const int pairs[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        if ( adapt && best<40 )
        {
            // A carry independent of cin must be zero below two and one above
            // two raw ones. Each of the six weight-two input assignments can
            // independently select either redundant carry.
            Sig x=a[0].Sim,y=a[1].Sim,z=a[2].Sim,d=a[3].Sim;
            Sig high=((x&y)&(z|d)) | ((z&d)&(x|y));
            Sig par=x^y^z, mid=((x&y)|(z&(x^y))) ^ ((par&d)|((par^d)&link.Sim));
            Sig pairBits[6], table[64];
            for ( int k=0;k<6;k++ ) pairBits[k]=a[pairs[k][0]].Sim & a[pairs[k][1]].Sim;
            table[0]=high;
            int size=1;
            for ( int k=0;k<6;k++,size*=2 )
                for ( int j=0;j<size;j++ ) table[size+j]=table[j]|pairBits[k];
            for ( int j=0;j<64;j++ )
                for ( int swap=0;swap<2;swap++ )
                {
                    Sig u=table[j],v=mid^u;
                    int score=grade(swap?v:u,swap?u:v);
                    if ( score>best ) { tie=j;exchange=swap;best=score; }
                }
        }
        unsigned lut = 0;
        bool foundLut = false;
        if ( adapt && g.Gia && best < 40 && i+1 < width )
        {
            Bit args[5] = {a[0],a[1],a[2],a[3],link};
            Sig patterns[32], ones, zeros, mid;
            patterns[0] = One.Sim;
            for ( int j = 0; j < 5; j++ )
                for ( int k = 0; k < (1<<j); k++ )
                {
                    patterns[k+(1<<j)] = patterns[k] & args[j].Sim;
                    patterns[k] = patterns[k] & ~args[j].Sim;
                }
            for ( int k = 0; k < 32; k++ )
            {
                int pop = Abc_TtCountOnes((word)k);
                if ( pop < 2 ) zeros = zeros | patterns[k];
                if ( pop >= 4 ) ones = ones | patterns[k];
                if ( pop & 2 ) mid = mid | patterns[k];
            }
            std::vector<Sig> local;
            target.Nearby(args,5,local);
            Sig nextParity;
            for ( int j = 0; j < 4; j++ ) nextParity = nextParity ^ rows[op.Id[j]][i+1].Sim;
            for ( Sig raw : local )
                for ( int phase = 0; phase < 2; phase++ )
                    for ( int forward = 0; forward < 2; forward++ )
                    {
                        Sig q = phase ? ~raw : raw;
                        if ( forward ) q = q ^ nextParity;
                        if ( !((q & zeros) == Zero.Sim && (~q & ones) == Zero.Sim) ) continue;
                        Sig rest = q ^ mid;
                        int norm = grade(q,rest), rev = grade(rest,q);
                        if ( std::max(norm,rev) <= best ) continue;
                        unsigned candidate = 0;
                        bool valid = true;
                        for ( int k = 0; k < 32; k++ )
                        {
                            Sig seen = patterns[k] & q;
                            if ( !(seen == Zero.Sim || seen == patterns[k]) ) { valid = false; break; }
                            int pop = Abc_TtCountOnes((word)k);
                            bool one = pop >= 4 || (pop >= 2 && !(seen == Zero.Sim));
                            if ( one ) candidate |= 1u << k;
                        }
                        if ( !valid ) continue;
                        lut = candidate;foundLut = true;exchange = rev > norm;
                        best = std::max(norm,rev);
                    }
        }
        Bit p,co,c;
        BuildCounter(g,target,a[(pick+1)%4],a[(pick+2)%4],a[(pick+3)%4],p,co,score);
        BuildCounter(g,target,p,a[pick],link,sum[i],c,score);
        if ( tie>=0 )
        {
            Bit mid=g.Xor(co,c), xy=g.And(a[0],a[1]), zd=g.And(a[2],a[3]);
            co=g.Or(g.And(xy,g.Or(a[2],a[3])),g.And(zd,g.Or(a[0],a[1])));
            for ( int k=0;k<6;k++ ) if ( tie&(1<<k) ) co=g.Or(co,g.And(a[pairs[k][0]],a[pairs[k][1]]));
            c=g.Xor(mid,co);
        }
        if ( foundLut )
        {
            Bit args[5] = {a[0],a[1],a[2],a[3],link};
            Bit mid = g.Xor(co,c);
            co = TransferLut(g,args,lut,5);
            c = g.Xor(mid,co);
        }
        if ( exchange ) std::swap(co,c);
        if ( i+1<width ) carries[i+1]=c;
        link=co;
        for ( Bit b : {sum[i],c} )
            if ( !(b.Sim==Zero.Sim || b.Sim==One.Sim) ) { m.Seen+=target.Has(b.Sim);m.Total++; }
    }
    rows.push_back(std::move(sum));
    rows.push_back(std::move(carries));
}

/**Function*************************************************************

  Synopsis    [Recovers adjacent four-word groups, retaining ungrouped rows.]

***********************************************************************/
WidePlan FitQuads( const SignatureIndex & target, Encoding e, Layout form, bool adapt, bool holes, bool carryFirst )
{
    Heap rows;
    Products({NULL},target.Inputs,e,form,&rows);
    int width=(int)target.Inputs.size();
    std::vector<int> live;
    for ( int i=0;i<(int)rows.size();i++ ) live.push_back(i);
    WidePlan result={e,form,{},0};
    Meter m;
    while ( live.size()>=4 )
    {
        std::vector<int> next;
        bool did=false;
        for ( int j=0; j<(int)live.size(); )
        {
            if ( j+4>(int)live.size() ) { next.insert(next.end(),live.begin()+j,live.end()); break; }
            WideOp best;
            int top=0;
            for ( int single=0;single<4;single++ )
            {
                WideOp op;
                for ( int k=0;k<4;k++ ) if(k!=single) op.Id.push_back(live[j+k]);
                op.Id.push_back(live[j+single]);
                int grade=GradeWide(target,rows,op);
                if ( grade>top ) { top=grade;best=op; }
            }
            if ( !top && (holes || (!did && result.Ops.empty())) )
            {
                next.push_back(live[j++]);
                continue;
            }
            if ( !top ) best.Id={live[j+1],live[j+2],live[j+3],live[j]};
            int r=(int)rows.size();
            AddQuad({NULL},target,rows,best,m,adapt);
            next.push_back(r+carryFirst); next.push_back(r+!carryFirst);
            result.Ops.push_back(std::move(best));
            did=true;j+=4;
        }
        live.swap(next);
        if ( !did ) break;
    }
    if ( live.size()>2 ) m.Total+=3*width*((int)live.size()-2);
    result.Rate=(double)m.Seen/std::max(1,m.Total);
    return result;
}

/**Function*************************************************************

  Synopsis    [Recovers a binary tree of redundant two-word operands.]

  Description [Two input rows form one operand. Two arbitrary live
  operands may combine in a four-word compressor. Its two outputs stay
  together at the next level, so an early leaf need not have the same
  depth as its neighbors. A singleton at either end uses a three-word
  counter when paired with a two-word operand.]

***********************************************************************/
WidePlan FitPairs( const SignatureIndex & target, Encoding enc, Layout layout, bool oddFirst )
{
    Heap rows;
    Products({NULL},target.Inputs,enc,layout,&rows);
    WidePlan plan = {enc,layout,{},0};
    int count = (int)rows.size(), width = (int)target.Inputs.size();
    if ( count < 4 || count > 160 ) return plan;
    // Use a three-word counter for a singleton paired with a full operand.
    // A singleton ID occurs only once in its list of physical rows.
    std::vector<std::vector<int>> pairs;
    int first = oddFirst && (count & 1);
    if ( first ) pairs.push_back({0});
    for ( int i = first; i < count; i += 2 )
    {
        pairs.push_back({i});
        if ( i + 1 < count ) pairs.back().push_back(i+1);
    }
    struct Trial
    {
        int Grade, A, B;
        WideOp Op;
        bool operator<( const Trial & b ) const
        {
            if ( Grade != b.Grade ) return Grade < b.Grade;
            if ( A != b.A ) return A > b.A;
            return B > b.B;
        }
    };
    std::priority_queue<Trial> heap;
    std::vector<char> active(pairs.size(),1);
    auto propose = [&](int a, int b)
    {
        std::vector<int> input = pairs[a];
        input.insert(input.end(),pairs[b].begin(),pairs[b].end());
        Trial best = {0,a,b,{}};
        for ( int sing = 0; sing < (input.size()==4 ? 4 : 1); sing++ )
        {
            WideOp op;
            for ( int k = 0; k < (int)input.size(); k++ )
                if ( k != sing ) op.Id.push_back(input[k]);
            op.Id.push_back(input[sing]);
            int grade = GradeWide(target,rows,op);
            if ( grade > best.Grade ) { best.Grade = grade; best.Op = std::move(op); }
        }
        if ( best.Grade ) heap.push(best);
    };
    for ( int j = 1; j < (int)pairs.size(); j++ )
        for ( int i = 0; i < j; i++ ) propose(i,j);
    Meter m;
    int left = (int)pairs.size();
    while ( !heap.empty() )
    {
        Trial t = heap.top();
        heap.pop();
        if ( !active[t.A] || !active[t.B] ) continue;
        int slot = (int)rows.size();
        AddWide({NULL},target,rows,t.Op,m);
        active[t.A] = active[t.B] = 0;
        pairs.push_back({slot,slot+1});
        active.push_back(1);
        int id = (int)pairs.size()-1;
        for ( int j = 0; j < id; j++ )
            if ( active[j] ) propose(j,id);
        plan.Ops.push_back(std::move(t.Op));
        left--;
    }
    m.Total += 3*width*(left-1);
    plan.Rate = (double)m.Seen/std::max(1,m.Total);
    return plan;
}

/**Function*************************************************************

  Synopsis    [Fits multirow compressors to the observed word signatures.]

***********************************************************************/
WidePlan FitWide( const SignatureIndex & target, Encoding enc, Layout layout )
{
    WidePlan plan = {enc,layout,{},0};
    Heap rows;
    Products({NULL},target.Inputs,enc,layout,&rows);
    int width = (int)target.Inputs.size(), original = (int)rows.size();
    if ( width < 20 || original < 4 || original >= 249 ) return plan;
    std::vector<char> live(original,1);
    std::vector<int> low,high;
    for ( int j=0;j<original;j++ ) { low.push_back(j);high.push_back(j); }
    Meter m;
    while ( true )
    {
        std::vector<int> active;
        for ( int j = 0; j < (int)rows.size(); j++ ) if ( live[j] ) active.push_back(j);
        if ( active.size() < 3 ) break;
        std::set<std::vector<int>> keys;
        std::vector<int> order=active;
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return low[a]+high[a]<low[b]+high[b];});
        for ( int a=0;a<(int)order.size();a++ )
            for ( int b=a+1;b<std::min(a+6,(int)order.size());b++ )
                for ( int c=b+1;c<std::min(a+7,(int)order.size());c++ )
                {
                    std::vector<int> key={order[a],order[b],order[c]};
                    std::sort(key.begin(),key.end());keys.insert(std::move(key));
                }
        for ( int probe : {width/2-1,width*3/8,width*5/8} )
        {
            Row at;
            for ( int j : active ) at.push_back(rows[j][probe]);
            for ( Sig mask : Parities(target,at) )
            {
                std::vector<int> set;
                for ( int j = 0; j < (int)active.size() && set.size() <= 7; j++ )
                    if ( Test(mask,j) ) set.push_back(active[j]);
                if ( set.size() == 3 || set.size() == 5 || set.size() == 6 || set.size() == 7 ) keys.insert(set);
            }
        }
        struct Pick { int Grade; WideOp Op; };
        std::vector<Pick> picks;
        bool wide = false;
        for ( const auto & set : keys )
        {
            WideOp op = {set};
            int grade = GradeWide(target,rows,op);
            if ( grade ) { picks.push_back({grade,op}); wide |= set.size() > 3; }
            if ( set.size() != 3 ) continue;
            for ( int j : active )
            {
                if ( std::find(set.begin(),set.end(),j) != set.end() ) continue;
                int lo=std::min({low[set[0]],low[set[1]],low[set[2]]});
                int hi=std::max({high[set[0]],high[set[1]],high[set[2]]});
                if ( high[j]<lo-5 || low[j]>hi+5 ) continue;
                op.Id.push_back(j);
                grade = GradeWide(target,rows,op);
                if ( grade ) { picks.push_back({grade,op}); wide = true; }
                op.Id.pop_back();
            }
        }
        if ( picks.empty() || (!wide && plan.Ops.empty()) ) break;
        std::sort(picks.begin(),picks.end(),[](const Pick & a,const Pick & b) {
            return a.Grade != b.Grade ? a.Grade > b.Grade : a.Op.Id < b.Op.Id; });
        for ( const Pick & p : picks )
        {
            if ( std::any_of(p.Op.Id.begin(),p.Op.Id.end(),[&](int j){ return !live[j]; }) ) continue;
            int lo=original,hi=0;
            for ( int j : p.Op.Id ) { lo=std::min(lo,low[j]);hi=std::max(hi,high[j]); }
            AddWide({NULL},target,rows,p.Op,m);
            for ( int j : p.Op.Id ) live[j] = 0;
            live.resize(rows.size(),1);
            low.resize(rows.size(),lo);high.resize(rows.size(),hi);
            plan.Ops.push_back(p.Op);
        }
    }
    int remaining = (int)std::count(live.begin(),live.end(),(char)1);
    if ( remaining > 2 ) m.Total += 2*width*(remaining-2);
    plan.Rate = (double)m.Seen / std::max(1,m.Total);
    return plan;
}

/**Function*************************************************************

  Synopsis    [Uses matched counter outputs and records their exact residuals.]

  Description [Replacing bit a by bit b at weight k adds the correction
  (a-b)*2^k. Later cells can therefore use b immediately. An unproved
  correspondence always retains its correction, including on a faulty
  input circuit.]

***********************************************************************/
class CounterMatches
{
    const SignatureIndex & Target;
    Gia_Man_t * Source;
    std::vector<int> Copy;
    Gia_Man_t * Graph;
    int Words, Done;
    Acec_CellProof_t * Proof;
    Acec_CellProof_t * Ties=NULL;
    bool UsePrefix, UseRails, UseOutputs, UseWindows;
    std::unordered_map<word,std::vector<int>> Rare;
    bool Indexed=false;
    std::vector<word> Sims;
    word RandomState = ABC_CONST(0x349f336ebc74b175);
    word Random()
    {
        RandomState^=RandomState>>12; RandomState^=RandomState<<25; RandomState^=RandomState>>27;
        return RandomState*ABC_CONST(0x2545f4914f6cdd1d);
    }
    // Dense operands, sparse operands and long contiguous runs expose
    // accidental matches in the low and high corners of a carry-save tree.
    void Patterns( int n, const std::vector<word> & history )
    {
        int points=std::min(n,128);
        int extra=(int)history.size()/(2*n);
        Words=points+12+extra;
        Done=Gia_ManCiNum(Graph)+1;
        Sims.resize((size_t)Done*Words);
        for ( int i=0; i<2*n; i++ )
        {
            int operand=i/n, k=i%n, id=Gia_ManCiIdToId(Graph,i);
            word * sim=&Sims[(size_t)id*Words];
            for ( int w=0; w<points; w++ )
            {
                int pos=points==1 ? 0 : w*(n-1)/(points-1);
                const bool shapes[]={false,true,k%2==0,k%2!=0,k==0,k<=1,k>=n-1,k%4<2};
                const bool sweep[]={k==pos,k!=pos,k<pos,k>=pos};
                for ( int j=0; j<64; j++ )
                {
                    bool v=(j/32==operand) ? sweep[(j/8)%4] : shapes[j%8];
                    if ( v ) sim[w]|=word(1)<<j;
                }
            }
            for ( int w=points; w<points+12; w++ )
            {
                word r=Random();
                for ( int k=0; k<(w-points)/2; k++ ) r&=Random();
                sim[w]=(w-points)%2==operand ? r : ~r;
            }
            for ( int w=0; w<extra; w++ ) sim[points+12+w]=history[(size_t)w*2*n+i];
        }
    }
    bool Agrees( int a, int b )
    {
        if ( a==b ) return true;
        int last=std::max(a,b)/2+1;
        if ( last>Done )
        {
            Sims.resize((size_t)last*Words);
            for ( ; Done<last; Done++ )
            {
                Gia_Obj_t * o=Gia_ManObj(Graph,Done);
                int u=Gia_ObjFaninLit0(o,Done), v=Gia_ObjFaninLit1(o,Done);
                const word * x=&Sims[(size_t)(u>>1)*Words], * y=&Sims[(size_t)(v>>1)*Words];
                word xc=0-word(u&1), yc=0-word(v&1), * dst=&Sims[(size_t)Done*Words];
                for ( int w=0; w<Words; w++ ) dst[w]=(x[w]^xc)&(y[w]^yc);
            }
        }
        word phase=0-word((a^b)&1);
        for ( int w=0; w<Words; w++ )
            if ( (Sims[(size_t)(a>>1)*Words+w]^Sims[(size_t)(b>>1)*Words+w])!=phase ) return false;
        return true;
    }
    bool StrongKey( int lit, word & key, int & phase )
    {
        if ( (lit>>1)>=Done ) Agrees(lit,lit^1);
        const word * v=&Sims[(size_t)(lit>>1)*Words];
        word flip=0-(v[0]&1), any=0;
        phase=(int)((v[0]^lit)&1); key=ABC_CONST(0xcbf29ce484222325);
        for ( int w=0; w<Words; w++ )
        {
            word x=v[w]^flip;
            any|=x; key=(key^x)*ABC_CONST(0x100000001b3);
        }
        return any!=0;
    }
    template<class Accept> void Matches( const Bit & bit, Accept accept )
    {
        if ( !(bit.Sim==Zero.Sim || bit.Sim==One.Sim) )
        {
            Target.Match(bit.Sim,[&](int lit) { return accept(Copy[lit>>1]^(lit&1)); });
            return;
        }
        if ( !Indexed )
        {
            Indexed=true;
            Gia_Obj_t * obj; int i;
            Gia_ManForEachAnd(Source,obj,i)
            {
                if ( !Target.Rare(i) ) continue;
                word key; int phase;
                if ( StrongKey(Copy[i],key,phase) ) Rare[key].push_back(Copy[i]^phase);
            }
        }
        word key; int phase;
        if ( !StrongKey(bit.Lit,key,phase) ) return;
        auto it=Rare.find(key);
        if ( it!=Rare.end() ) for ( int lit : it->second ) if ( accept(lit^phase) ) break;
    }
public:
    Vec_Int_t * Checks;
    int OriginalSize, FinalStart=-1;
    std::vector<int> Frontier;
    CounterMatches( Gia_Man_t * source, Gia_Man_t * graph, const SignatureIndex & target, const Row & inputs, const std::vector<word> & history, bool certified=false, bool prefix=false, bool rails=false, bool outputs=false, bool windows=false ) :
        Target(target), Source(source), Copy(Gia_ManObjNum(source)), Graph(graph), Proof(certified ? Acec_MulCellStart(graph) : NULL), UsePrefix(prefix), UseRails(rails), UseOutputs(outputs), UseWindows(windows), Checks(Vec_IntAlloc(1024))
    {
        Gia_Obj_t * obj; int i;
        Patterns((int)inputs.size()/2,history);
        Gia_ManForEachCi(source,obj,i) Copy[Gia_ObjId(source,obj)]=inputs[i].Lit;
        auto lit=[&](int v) { return Copy[v>>1]^(v&1); };
        Gia_ManForEachAnd(source,obj,i)
        {
            int a=lit(Gia_ObjFaninLit0(obj,i)), b=lit(Gia_ObjFaninLit1(obj,i));
            Copy[i]=Gia_ObjIsMux(source,obj) ? Gia_ManHashMux(graph,lit(Gia_ObjFaninLit2(source,i)),b,a) :
                    Gia_ObjIsXor(obj) ? Gia_ManHashXor(graph,a,b) : Gia_ManHashAnd(graph,a,b);
        }
        OriginalSize=Gia_ManObjNum(graph);
    }
    ~CounterMatches() { if ( Proof ) Acec_MulCellStop(Proof); if ( Ties ) Acec_MulCellStop(Ties); Vec_IntFree(Checks); }
    void Replace( Bit & bit, int col, int alternative=-1 )
    {
        if ( bit.Lit<2 || col>=Gia_ManCoNum(Source) ) return;
        int next=alternative;
        if ( next<0 || !Agrees(bit.Lit,next) || (Proof && next!=bit.Lit && !Acec_MulCellCheck(Proof,bit.Lit,next)) )
        {
            next=-1;
            Matches(bit,[&](int lit)
            {
                if ( lit==bit.Lit ) { next=lit; return true; }
                if ( !Agrees(bit.Lit,lit) ) return false;
                if ( Proof )
                {
                    if ( !Acec_MulCellCheck(Proof,bit.Lit,lit) ) return false;
                    next=lit; return true;
                }
                if ( next<0 ) { next=lit; return false; }
                if ( !Ties ) Ties=Acec_MulCellStart(Graph);
                if ( Acec_MulCellCheck(Ties,bit.Lit,next) ) return true;
                if ( !Acec_MulCellCheck(Ties,bit.Lit,lit) ) return false;
                next=lit; return true;
            });
        }
        if ( next<0 || next==bit.Lit ) return;
        if ( !Proof ) { Vec_IntPush(Checks,col); Vec_IntPush(Checks,bit.Lit); Vec_IntPush(Checks,next); }
        bit.Lit=next;
    }
    void ReplaceOutput( Bit & bit, int col )
    {
        int actual=Output(col);
        if ( actual==bit.Lit || !Agrees(bit.Lit,actual) ) return;
        if ( Proof && !Acec_MulCellCheck(Proof,bit.Lit,actual) ) return;
        if ( !Proof ) { Vec_IntPush(Checks,col); Vec_IntPush(Checks,bit.Lit); Vec_IntPush(Checks,actual); }
        bit.Lit=actual;
    }
    int Output( int i ) const
    {
        int z=Gia_ObjFaninLit0p(Source,Gia_ManCo(Source,i));
        return Copy[z>>1]^(z&1);
    }
    void MatchRows( Heap & rows, size_t first )
    {
        for ( size_t j=first; j<rows.size(); j++ )
            for ( int k=0; k<(int)rows[j].size(); k++ )
                if ( rows[j][k].Lit>=2 ) Replace(rows[j][k],k);
    }
    int CarryHint( const Bit & bit, int i, int fallback )
    {
        Gia_Obj_t * x, * y;
        if ( Gia_ObjRecognizeExor(Gia_ManObj(Graph,Output(i)>>1),&x,&y) )
            for ( Gia_Obj_t * o : {x,y} )
                for ( int phase=0; phase<2; phase++ )
                {
                    int lit=Gia_Obj2Lit(Graph,o)^phase;
                    if ( Agrees(bit.Lit,lit) ) return lit;
                }
        return fallback;
    }
    void Boundary( const Heap & heap )
    {
        FinalStart=Vec_IntSize(Checks);
        for ( const Row & col : heap )
            for ( int j=0; j<2; j++ ) Frontier.push_back(At(col,j).Lit);
    }
    int ObservedCarry( int actual, Bit & parity )
    {
        int cin=-1;
        Gia_Obj_t * x,* y;
        if ( Gia_ObjRecognizeExor(Gia_ManObj(Graph,actual>>1),&x,&y) )
        {
            int v=Gia_Obj2Lit(Graph,x), u=Gia_Obj2Lit(Graph,y)^(actual&1);
            for ( int flip=0; flip<2 && cin<0; flip++ )
            {
                for ( int phase=0; phase<2 && cin<0; phase++ )
                {
                    int pin=v^phase;
                    if ( pin!=parity.Lit )
                    {
                        if ( !Agrees(parity.Lit,pin) ) continue;
                        if ( !Ties ) Ties=Acec_MulCellStart(Graph);
                        if ( !Acec_MulCellCheck(Ties,parity.Lit,pin) ) continue;
                    }
                    cin=u^phase; parity.Lit=pin;
                }
                std::swap(v,u);
            }
        }
        return cin<0 ? Gia_ManHashXor(Graph,actual,parity.Lit) : cin;
    }
    // Across [j,i), an erroneous incoming carry can change bit i only
    // when the entire interval propagates.  Each interval gives the same
    // exact discrepancy even if the observed multiplier is faulty.
    Row CarryWindows( const Logic & g, const Heap & heap, bool carryIn )
    {
        if ( !UseWindows ) return {};
        int w=(int)heap.size();
        std::vector<int> hint(w), error(w);
        Row prop(w),gen(w),out(w);
        if ( !Ties ) Ties=Acec_MulCellStart(Graph);
        auto certify=[&](int a,int b)
        {
            return a==b || (Agrees(a,b) && Acec_MulCellCheck(Ties,a,b));
        };
        auto align=[&](Bit & bit)
        {
            if ( bit.Lit<2 || bit.Lit/2<OriginalSize ) return;
            Matches(bit,[&](int lit)
            {
                if ( !certify(bit.Lit,lit) ) return false;
                bit.Lit=lit; return true;
            });
        };
        for ( int i=0; i<w; i++ )
        {
            Bit a=At(heap[i],0), b=At(heap[i],1);
            prop[i]=g.Xor(a,b); gen[i]=g.And(a,b);
            hint[i]=ObservedCarry(Output(i),prop[i]); align(gen[i]);
        }
        error[0]=hint[0]^(int)carryIn;
        if ( certify(error[0],0) ) error[0]=0;
        out[0]={Gia_ManHashXor(Graph,Output(0),error[0]),0};
        for ( int i=1; i<w; i++ )
        {
            int d=1;
            Bit pass=One, produce=Zero;
            for ( int j=i-1; j>=0 && d; j-- )
            {
                produce=g.Or(produce,g.And(pass,gen[j]));
                pass=g.And(pass,prop[j]);
                int length=i-j;
                if ( j && length!=3 && (length&(length-1)) ) continue;
                if ( length<=16 ) { align(produce); align(pass); }
                int cn=Gia_ManHashOr(Graph,produce.Lit,Gia_ManHashAnd(Graph,pass.Lit,hint[j]));
                int local=certify(cn,hint[i]) ? 0 : Gia_ManHashXor(Graph,cn,hint[i]);
                int through=Gia_ManHashAnd(Graph,pass.Lit,error[j]);
                if ( through && certify(through,0) ) through=0;
                int alternative=Gia_ManHashXor(Graph,local,through);
                d=Gia_ManHashAnd(Graph,d,alternative);
                if ( d && certify(d,0) ) d=0;
                if ( pass.Lit==0 ) break;
            }
            error[i]=d;
            out[i]={Gia_ManHashXor(Graph,Output(i),d),0};
        }
        return out;
    }
    // For real sum bit t and two reconstructed input bits a,b, let
    // c=t XOR a XOR b. Then t+2*majority(a,b,c)=a+b+c. Summing these
    // identities leaves only the differences between consecutive carries.
    Row OutputCarries( const Logic & g, const Heap & heap, bool carryIn )
    {
        if ( !UseOutputs ) return {};
        int w=(int)heap.size();
        Row out(w);
        int previous=(int)carryIn;
        for ( int k=0; k<w; k++ )
        {
            Bit a=At(heap[k],0), b=At(heap[k],1), parity=g.Xor(a,b);
            int actual=Output(k), cin=ObservedCarry(actual,parity);
            if ( previous!=cin )
            {
                Vec_IntPush(Checks,k); Vec_IntPush(Checks,previous); Vec_IntPush(Checks,cin);
            }
            int gen=Gia_ManHashAnd(Graph,a.Lit,b.Lit);
            previous=Gia_ManHashOr(Graph,gen,Gia_ManHashAnd(Graph,parity.Lit,cin));
            out[k]={actual,Zero.Sim};
        }
        return out;
    }
    // Two heap entries have the same integer weight as their XOR plus
    // twice their AND. Matching these symmetric functions can recover a
    // final adder even when neither individual row bit is visible.
    Row Rails( const Logic & g, const Heap & heap, bool carryIn )
    {
        if ( !UseRails ) return {};
        int w=(int)heap.size();
        Row prop(w),gen(w),out(w);
        for ( int k=0; k<w; k++ )
        {
            Bit a=At(heap[k],0), b=At(heap[k],1);
            Bit parity=g.Xor(a,b);
            int exposed=CarryHint(parity,k,-1);
            Gia_Obj_t * x,* y;
            if ( exposed>=2 && Gia_ObjRecognizeExor(Gia_ManObj(Graph,exposed>>1),&x,&y) )
            {
                int u=Gia_Obj2Lit(Graph,x), v=Gia_Obj2Lit(Graph,y)^(exposed&1);
                bool done=false;
                for ( int flip=0; flip<2 && !done; flip++ )
                {
                    for ( int phase=0; phase<2 && !done; phase++ )
                        if ( Agrees(a.Lit,u^phase) && Agrees(b.Lit,v^phase) )
                        {
                            Replace(a,k,u^phase); Replace(b,k,v^phase); done=true;
                        }
                    std::swap(u,v);
                }
            }
            prop[k]=g.Xor(a,b); gen[k]=g.And(a,b);
            Replace(prop[k],k,exposed); Replace(gen[k],k+1);
        }
        Bit cin=carryIn ? One : Zero;
        for ( int k=0; k<w; k++ )
        {
            out[k]=g.Xor(prop[k],cin);
            ReplaceOutput(out[k],k);
            if ( k+1==w ) break;
            Bit transfer=g.And(prop[k],cin), surplus=g.And(gen[k],transfer);
            // Independently substituted generate and propagate rails may
            // overlap. g+h = (g OR h) + (g AND h) for every assignment.
            if ( surplus.Lit )
            {
                Vec_IntPush(Checks,k+1); Vec_IntPush(Checks,surplus.Lit); Vec_IntPush(Checks,0);
            }
            cin=g.Or(gen[k],transfer);
            int hint=Gia_ManHashXor(Graph,Output(k+1),prop[k+1].Lit);
            Replace(cin,k+1,CarryHint(cin,k+1,hint));
        }
        return out;
    }
    Row Prefix( const Logic & g, const Heap & heap, bool carryIn )
    {
        if ( !UsePrefix ) return {};
        Row a,b;
        for ( const Row & col : heap ) { a.push_back(At(col,0)); b.push_back(At(col,1)); }
        Acec_CellProof_t * cells=Acec_MulCellStart(Graph);
        std::unordered_map<int,int> cached;
        std::function<void(Bit &)> align=[&](Bit & bit)
        {
            if ( bit.Lit<2 ) return;
            int old=bit.Lit;
            auto found=cached.find(old>>1);
            if ( found!=cached.end() ) { bit.Lit=found->second^(old&1); return; }
            Matches(bit,[&](int lit)
            {
                if ( lit==bit.Lit ) return true;
                if ( !Agrees(bit.Lit,lit) || !Acec_MulCellCheck(cells,bit.Lit,lit) ) return false;
                bit.Lit=lit;
                return true;
            });
            cached[old>>1]=bit.Lit^(old&1);
        };
        Row out=BestPrefix(g,Target,a,b,&align,carryIn);
        if ( a.size()>=32 && a.size()<=384 )
        {
            auto merge=[&](const Row & other)
            {
                for ( int k=0; k<(int)out.size(); k++ )
                {
                    int actual=Output(k),x=out[k].Lit,y=other[k].Lit;
                    if ( x==y || x==actual ) continue;
                    if ( y==actual ) { out[k].Lit=actual; continue; }
                    int d=Gia_ManHashAnd(Graph,Gia_ManHashXor(Graph,actual,x),Gia_ManHashXor(Graph,actual,y));
                    out[k].Lit=Gia_ManHashXor(Graph,actual,d);
                }
            };
            merge(IntervalAdder(g,Target,a,b,carryIn,align));
            int start=0,n=(int)a.size();
            if ( !carryIn ) while ( start<n && (a[start].Lit==0 || b[start].Lit==0) ) start++;
            if ( start<n )
            {
                Row x(a.begin()+start,a.end()),y(b.begin()+start,b.end()),dense(n);
                Meter meter;
                Row upper=PrefixAdd(g,Target,x,y,1,false,meter,&align,carryIn);
                for ( int k=0; k<start; k++ ) dense[k]=g.Xor(a[k],b[k]);
                std::copy(upper.begin(),upper.end(),dense.begin()+start);
                merge(dense);
            }
        }
        Acec_MulCellStop(cells);
        for ( int i=0; i<(int)out.size(); i++ ) ReplaceOutput(out[i],i);
        return out;
    }
};

/**Function*************************************************************

  Synopsis    [Completes matched rows by exact counters and carry propagation.]

***********************************************************************/
Row FinishMatched( const Logic & g, const SignatureIndex & target, CounterMatches & matches, Heap h, bool carryIn=false )
{
    int score=0;
    for ( int i=0; i<(int)h.size(); i++ )
    {
        Row & col=h[i];
        while ( col.size()>2 )
        {
            Bit a=col.back(); col.pop_back();
            Bit b=col.back(); col.pop_back();
            Bit c=col.back(); col.pop_back();
            Bit sum, carry;
            BuildCounter(g,target,a,b,c,sum,carry,score);
            matches.Replace(sum,i); col.push_back(sum);
            if ( i+1<(int)h.size() ) { matches.Replace(carry,i+1); h[i+1].push_back(carry); }
        }
    }
    matches.Boundary(h);
    Row windows=matches.CarryWindows(g,h,carryIn);
    if ( !windows.empty() ) return windows;
    Row physical=matches.OutputCarries(g,h,carryIn);
    if ( !physical.empty() ) return physical;
    Row rails=matches.Rails(g,h,carryIn);
    if ( !rails.empty() ) return rails;
    Row prefix=matches.Prefix(g,h,carryIn);
    if ( !prefix.empty() ) return prefix;
    Row output;
    Bit carry=carryIn ? One : Zero;
    for ( int i=0; i<(int)h.size(); i++ )
    {
        Bit a=At(h[i],0), b=At(h[i],1), sum, next;
        g.Counter(a,b,carry,sum,next);
        matches.ReplaceOutput(sum,i);
        output.push_back(sum);
        if ( i+1<(int)h.size() )
        {
            Bit parity=g.Xor(At(h[i+1],0),At(h[i+1],1));
            int hint=Gia_ManHashXor(g.Gia,matches.Output(i+1),parity.Lit);
            matches.Replace(next,i+1,matches.CarryHint(next,i+1,hint));
        }
        carry=next;
    }
    return output;
}

/**Function*************************************************************

  Synopsis    [Reconstructs a tree of radix-two signed digits.]

  Description [Each pair of rails represents P-N. Complementing the bits
  of an odd partial product puts it on the negative rail. The missing end
  terms go into a separate correction row. Two ordinary full adders per
  column then combine two pairs of rails without a long carry chain.]

***********************************************************************/
struct SignedRow
{
    Row P,N;
    int Low,High;
    SignedRow( int w,int l,int h ) : P(w,Zero),N(w,Zero),Low(l),High(std::min(w-1,h)) {}
};

/**Function*************************************************************

  Synopsis    [Builds signed-digit rows with compensating carries.]

***********************************************************************/
Row SignedDigits( const Logic & g, const SignatureIndex & target, const Row & inputs, Encoding enc,
                  CounterMatches * matches, bool finish )
{
    int w=(int)inputs.size(), n=w/2, step=enc.Step ? enc.Step : 1;
    Row a(inputs.begin(),inputs.begin()+n), b(inputs.begin()+n,inputs.end());
    if ( enc.Swap ) a.swap(b);
    int length=n+step-1, count=n/step;
    std::vector<SignedRow> rows;
    SignedRow correction(w,enc.Step ? 0 : 1,enc.Step ? w-3 : n);
    for ( int j=0; j<count; j++ )
    {
        int shift=j*step, high=shift+length;
        if ( !(j&1) ) rows.emplace_back(w,shift,high+step);
        SignedRow & row=rows.back();
        Bit sign=enc.Step ? b[shift+1] : Zero;
        Bit single=enc.Step ? g.Xor(At(b,shift-1),b[shift]) : b[shift];
        Bit twice=enc.Step ? g.And(Inv(single),g.Xor(b[shift],sign)) : Zero;
        for ( int k=0; k<length && shift+k<w; k++ )
        {
            Bit magnitude=g.Or(g.And(single,At(a,k)),g.And(twice,At(a,k-1)));
            Bit digit=g.Xor(magnitude,sign);
            if ( j&1 ) row.N[shift+k]=Inv(digit);
            else row.P[shift+k]=digit;
        }
        // With m magnitude bits, the digit is D+s-2^m*s. Equivalently
        // it is -~D-(1-s)+2^m*(1-s) on the negative rail.
        if ( j&1 )
        {
            correction.N[shift]=Inv(sign);
            if ( high<w ) row.P[high]=Inv(sign);
        }
        else
        {
            correction.P[shift]=sign;
            if ( high<w ) correction.N[high]=sign;
        }
    }
    if ( enc.Step )
    {
        rows.emplace_back(w,n,w-1);
        for ( int k=0; k<n; k++ ) rows.back().P[n+k]=g.And(a[k],b.back());
    }
    rows.push_back(std::move(correction));
    if ( matches )
        for ( SignedRow & row : rows )
            for ( int k=row.Low; k<=row.High; k++ )
            {
                matches->Replace(row.P[k],k);
                Bit complement=Inv(row.N[k]);
                matches->Replace(complement,k); row.N[k]=Inv(complement);
            }
    int score=0;
    auto combine=[&](const SignedRow & x,const SignedRow & y)
    {
        int start=std::max(x.Low,y.Low), top=std::max(x.High,y.High);
        SignedRow z(w,std::min(x.Low,y.Low),top+1);
        for ( int k=z.Low; k<start; k++ )
        {
            const SignedRow & low=x.Low<y.Low ? x : y;
            z.P[k]=low.P[k]; z.N[k]=low.N[k];
        }
        Bit carry=Zero, negative=Zero;
        for ( int k=start; k<=top; k++ )
        {
            Bit s,c,u,v;
            BuildCounter(g,target,Inv(x.N[k]),x.P[k],Inv(y.N[k]),s,c,score);
            if ( matches ) { matches->Replace(s,k); matches->Replace(c,k+1); }
            BuildCounter(g,target,s,y.P[k],carry,u,v,score);
            if ( matches ) { matches->Replace(u,k); matches->Replace(v,k+1); }
            z.P[k]=u; z.N[k]=negative;
            carry=c; negative=Inv(v);
        }
        if ( top+1<w ) { z.P[top+1]=carry; z.N[top+1]=negative; }
        return z;
    };
    // Keep the depth balanced when the number of input rows is not a
    // power of two. The shorter first level compresses the earliest rows.
    while ( rows.size()>1 )
    {
        size_t pow=1;
        while ( 2*pow<rows.size() ) pow*=2;
        size_t pairs=rows.size()-pow;
        std::vector<SignedRow> next;
        for ( size_t j=0; j<pairs; j++ ) next.push_back(combine(rows[2*j],rows[2*j+1]));
        for ( size_t j=2*pairs; j<rows.size(); j++ ) next.push_back(std::move(rows[j]));
        rows.swap(next);
    }
    if ( !finish ) return {};
    // P-N = P+~N+1. Preserving the carry-in also exposes the product
    // terms of a fully expanded lookahead in their physical polarity.
    Row & neg=rows[0].N;
    for ( Bit & v : neg ) v=Inv(v);
    if ( !matches ) return BestPrefix(g,target,rows[0].P,neg,NULL,true);
    Heap heap(w);
    for ( int k=0; k<w; k++ ) { Push(heap,k,rows[0].P[k]); Push(heap,k,neg[k]); }
    return FinishMatched(g,target,*matches,std::move(heap),true);
}

/**Function*************************************************************

  Synopsis    [Matches bounded four-to-two compressors, including their ends.]

  Description [A carry chained between columns starts where four words
  overlap. Where only three inputs remain it continues through a 3:2
  counter and a half adder. The first column with at most two inputs
  absorbs the chain back into the two result rows.]

***********************************************************************/
Row BoundedQuads( const Logic & g, const SignatureIndex & target, const Row & inputs, Encoding enc,
                  CounterMatches * matches, bool finish )
{
    struct Span { Row Bits; int Low,High; };
    int w=(int)inputs.size(), n=w/2;
    Layout layout;
    layout.BiasNear=1;
    Heap matrix;
    Products(g,inputs,enc,layout,&matrix);
    int rows=enc.Step ? n/2+2 : n;
    if ( (int)matrix.size()!=rows || rows%2 ) return {};
    std::vector<Span> live;
    for ( int j=0; j<rows; j++ )
    {
        int lo=j, hi=j+n-1;
        if ( enc.Step )
        {
            lo=std::max(0,2*j-2); hi=2*j+n+2;
            if ( j==rows-1 ) { lo=n; hi=n+1; }
        }
        // Preserve an unexpected relocated bias bit in the row envelope.
        for ( int k=0; k<w; k++ ) if ( matrix[j][k].Lit!=0 )
            { lo=std::min(lo,k); hi=std::max(hi,k); }
        live.push_back({std::move(matrix[j]),lo,std::min(w-1,hi)});
    }
    if ( matches )
        for ( Span & row : live ) for ( int k=row.Low; k<=row.High; k++ ) matches->Replace(row.Bits[k],k);
    int score=0;
    while ( live.size()>2 )
    {
        size_t pow=2;
        while ( 2*pow<live.size() ) pow*=2;
        int groups=((int)live.size()-(int)pow)/2;
        std::vector<Span> next;
        for ( int j=0; j<groups; j++ )
        {
            Span sum={Row(w,Zero),w,-1},carry={Row(w,Zero),w,-1};
            Bit link=Zero;
            bool chained=false;
            for ( int k=0; k<w; k++ )
            {
                Bit a[4]={Zero,Zero,Zero,Zero};
                int count=0;
                for ( int t=0; t<4; t++ )
                {
                    const Span & v=live[4*j+t];
                    if ( v.Low<=k && k<=v.High ) a[count++]=v.Bits[k];
                }
                if ( !count && !chained ) continue;
                int pins=count+(int)chained;
                Bit s,c,u=Zero;
                if ( count==4 || (count==3 && chained) )
                {
                    Bit middle;
                    int offset=count==4;
                    BuildCounter(g,target,a[offset],a[offset+1],a[offset+2],middle,u,score);
                    if ( matches ) { matches->Replace(middle,k); matches->Replace(u,k+1); }
                    BuildCounter(g,target,middle,offset ? a[0] : Zero,link,s,c,score);
                    chained=true;
                }
                else
                {
                    if ( chained ) a[count]=link;
                    BuildCounter(g,target,a[0],a[1],a[2],s,c,score);
                    chained=false;
                }
                if ( matches ) { matches->Replace(s,k); matches->Replace(c,k+1); }
                link=u;
                sum.Bits[k]=s; sum.Low=std::min(sum.Low,k); sum.High=k;
                if ( pins>=2 && k+1<w )
                {
                    carry.Bits[k+1]=c;
                    carry.Low=std::min(carry.Low,k+1); carry.High=k+1;
                }
            }
            next.push_back(std::move(sum)); next.push_back(std::move(carry));
        }
        for ( int j=4*groups; j<(int)live.size(); j++ ) next.push_back(std::move(live[j]));
        live.swap(next);
    }
    if ( !finish ) return {};
    if ( matches )
    {
        Heap heap(w);
        for ( int k=0; k<w; k++ )
            for ( const Span & row : live ) Push(heap,k,row.Bits[k]);
        return FinishMatched(g,target,*matches,std::move(heap));
    }
    return BestPrefix(g,target,live[0].Bits,live[1].Bits);
}

/**Function*************************************************************

  Synopsis    [Emits a product using the fitted multirow compressor schedule.]

***********************************************************************/
Row MakeWide( const Logic & g, const SignatureIndex & target, const Row & ins, const WidePlan & plan, int quad = -1, CounterMatches * matches=NULL )
{
    Heap rows;
    Products(g,ins,plan.Enc,plan.Form,&rows);
    if ( matches ) matches->MatchRows(rows,0);
    std::vector<char> live(rows.size(),1);
    Meter m;
    for ( const WideOp & op : plan.Ops )
    {
        if ( std::any_of(op.Id.begin(),op.Id.end(),[&](int j){return j>=(int)rows.size() || !live[j];}) ) break;
        size_t first=rows.size();
        if ( quad >= 0 ) AddQuad(g,target,rows,op,m,quad != 0);
        else AddWide(g,target,rows,op,m);
        if ( matches ) matches->MatchRows(rows,first);
        for ( int j : op.Id ) live[j] = 0;
        live.resize(rows.size(),1);
    }
    if ( matches )
    {
        Heap columns(ins.size());
        for ( size_t j=0; j<rows.size(); j++ ) if ( live[j] )
            for ( int i=0; i<(int)ins.size(); i++ ) Push(columns,i,rows[j][i]);
        return FinishMatched(g,target,*matches,std::move(columns));
    }
    if ( std::count(live.begin(),live.end(),(char)1)<=2 )
    {
        Heap left;
        for ( int j=0;j<(int)rows.size();j++ ) if(live[j]) left.push_back(std::move(rows[j]));
        int dummy=0;
        return FinishRows(g,target,left,dummy);
    }
    Heap h(ins.size()+1);
    for ( int j = 0; j < (int)rows.size(); j++ ) if ( live[j] )
        for ( int i = 0; i < (int)ins.size(); i++ ) Push(h,i,rows[j][i]);
    Row out;
    Counts stats;
    int score=0;
    for ( int i=0; i < (int)ins.size(); i++ ) out.push_back(Reduce(g,target,h[i],h[i+1],stats,score));
    return out;
}

/**Function*************************************************************

  Synopsis    [Reduces a bit heap while retaining constant positions.]

  Description [In a structural description even a folded zero occupies a
  position until the end of the stage. Carry-save and height-limited stages
  keep untouched bits first, followed by incoming carries and new sums.
  Words in a linked 4:2 stage grow from the least significant usable column,
  with a fifth input when a new chain has no incoming carry.]

***********************************************************************/
Heap PackedStage( const Logic & g, const SignatureIndex & target, Heap h, int kind, int height, CounterMatches * matches = NULL )
{
    int width = (int)h.size(), score = 0;
    Heap out(width);
    if ( kind == 4 )
    {
        Heap emitted[3]={Heap(width),Heap(width),Heap(width)};
        for ( int col=0; col<width; col++ )
        {
            const Row & row=h[col];
            int used=0;
            while ( used+1<(int)row.size() )
            {
                int excess=(int)row.size()-used-height;
                for ( const Heap & group : emitted ) excess+=(int)group[col].size();
                if ( excess<=0 ) break;
                int n=std::min(7,std::min(1+excess,(int)row.size()-used));
                Bit bits[3];
                Counter7({g.Gia},target,row,used,n,bits,score);
                used+=n;
                for ( int k=0; k<(n<4 ? 2 : 3) && col+k<width; k++ )
                {
                    if ( matches ) matches->Replace(bits[k],col+k);
                    emitted[2-k][col+k].push_back(bits[k]);
                    if ( g.Measure && !(bits[k].Sim==Zero.Sim || bits[k].Sim==One.Sim) )
                    {
                        g.Measure->Seen+=target.Has(bits[k].Sim); g.Measure->Total++;
                    }
                }
            }
            out[col].assign(row.begin()+used,row.end());
            for ( const Heap & group : emitted ) out[col].insert(out[col].end(),group[col].begin(),group[col].end());
        }
        return out;
    }
    if ( kind == 3 )
    {
        Heap emitted(width);
        for ( int i = 0; i < width; i++ )
        {
            const Row & row = h[i];
            int j = 0;
            while ( (int)row.size()-j >= 2 )
            {
                int left = (int)row.size()-j;
                if ( left >= 7 )
                {
                    Bit bits[3];
                    Counter7({g.Gia},target,row,j,7,bits,score);
                    for ( int k = 0; k < 3 && i+k < width; k++ )
                    {
                        if ( matches ) matches->Replace(bits[k],i+k);
                        emitted[i+k].push_back(bits[k]);
                        if ( g.Measure ) { g.Measure->Seen += target.Has(bits[k].Sim); g.Measure->Total++; }
                    }
                    j += 7;
                }
                else
                {
                    int n = std::min(3,left);
                    Bit s,c;
                    BuildCounter(g,target,row[j],row[j+1],n == 3 ? row[j+2] : Zero,s,c,score);
                    if ( matches ) { matches->Replace(s,i); matches->Replace(c,i+1); }
                    emitted[i].push_back(s);
                    if ( i+1 < width ) emitted[i+1].push_back(c);
                    j += n;
                }
            }
            out[i].assign(row.begin()+j,row.end());
            out[i].insert(out[i].end(),emitted[i].begin(),emitted[i].end());
        }
        return out;
    }
    if ( kind < 2 )
    {
        Heap sums(width), carries(width);
        for ( int i = 0; i < width; i++ )
        {
            const Row & row = h[i];
            int j = 0, n = (int)row.size();
            while ( n-j >= 2 )
            {
                int excess = n-j+(int)(carries[i].size()+sums[i].size())-height;
                if ( kind && excess <= 0 ) break;
                bool full = n-j >= 3 && (!kind || excess > 1);
                Bit s, c;
                BuildCounter(g,target,row[j],row[j+1],full ? row[j+2] : Zero,s,c,score);
                j += full ? 3 : 2;
                if ( matches ) { matches->Replace(s,i); matches->Replace(c,i+1); }
                sums[i].push_back(s);
                if ( i+1 < width ) carries[i+1].push_back(c);
            }
            out[i].assign(row.begin()+j,row.end());
            out[i].insert(out[i].end(),carries[i].begin(),carries[i].end());
            out[i].insert(out[i].end(),sums[i].begin(),sums[i].end());
        }
        return out;
    }
    struct Chain
    {
        int Start;
        Bit Link;
        Row Sum, Carry;
        int Used = 0;
    };
    int maximum = 0;
    for ( const Row & row : h ) maximum = std::max(maximum,(int)row.size());
    int first = 0, need = maximum > 5 ? 5 : maximum > 4 ? 4 : 3;
    while ( first < width && (int)h[first].size() < need ) { out[first] = h[first]; first++; }
    std::vector<Chain> chains;
    for ( int i = first; i < width; i++ )
    {
        const Row & row = h[i];
        int j = 0, c = 0;
        while ( j+1 < (int)row.size() || c < (int)chains.size() )
        {
            int n = std::min(4,(int)row.size()-j);
            Bit a[4] = {Zero,Zero,Zero,Zero};
            for ( int k = 0; k < n; k++ ) a[k] = row[j++];
            if ( c == (int)chains.size() )
            {
                Bit cin = j < (int)row.size() ? row[j++] : Zero;
                chains.push_back({i,cin,{},{},0});
            }
            Chain & chain = chains[c++];
            // Reserve all positions until the last raw input, including bits
            // simplified to constants by Boolean optimization.
            if ( n ) chain.Used = i-chain.Start+1;
            Bit s, co, y, carry;
            BuildCounter(g,target,a[0],a[1],a[2],s,co,score);
            BuildCounter(g,target,s,a[3],chain.Link,y,carry,score);
            if ( matches ) { matches->Replace(y,i); matches->Replace(carry,i+1); matches->Replace(co,i+1); }
            chain.Sum.push_back(y);
            chain.Carry.push_back(carry);
            chain.Link = co;
        }
        out[i].assign(row.begin()+j,row.end());
    }
    for ( const Chain & c : chains )
    {
        for ( int j = 0; j < c.Used; j++ )
        {
            int k = c.Start+j;
            out[k].push_back(c.Sum[j]);
            if ( k+1 < width ) out[k+1].push_back(c.Carry[j]);
        }
        if ( c.Start+c.Used < width )
            out[c.Start+c.Used].push_back(c.Sum[c.Used]);
    }
    return out;
}

struct PackedPlan
{
    Encoding Enc;
    Layout Form;
    int Kind = 0;
    double Rate = 0;
};

/**Function*************************************************************

  Synopsis    [Builds a packed counter tree and optionally returns the final operand rows.]

***********************************************************************/
Row Packed( const Logic & g, const SignatureIndex & target, const Row & ins, const PackedPlan & plan, Heap * operands = NULL, CounterMatches * matches = NULL )
{
    Heap h = Products(g,ins,plan.Enc,plan.Form);
    int height = 0, score = 0;
    for ( const Row & r : h ) height = std::max(height,(int)r.size());
    std::vector<int> limits = Heights(height);
    if ( plan.Kind==4 )
    {
        limits={2,3};
        while ( limits.back()<height )
        {
            int h=limits.back();
            limits.push_back(7*(h/3)+h%3);
        }
        while ( limits.size()>1 && limits.back()>=height ) limits.pop_back();
        std::reverse(limits.begin(),limits.end());
    }
    if ( matches )
        for ( int i=0; i<(int)h.size(); i++ )
            for ( Bit & b : h[i] ) matches->Replace(b,i);
    for ( int k = 0; height > 2 && k < (int)ins.size()+2; k++ )
    {
        h = PackedStage(g,target,std::move(h),plan.Kind,limits[std::min(k,(int)limits.size()-1)],matches);
        height = 0;
        for ( const Row & r : h ) height = std::max(height,(int)r.size());
    }
    if ( height > 2 ) return Row();
    if ( matches ) return FinishMatched(g,target,*matches,std::move(h));
    if ( operands )
    {
        operands->assign(2,Row());
        for ( const Row & column : h )
            for ( int j = 0; j < 2; j++ ) (*operands)[j].push_back(At(column,j));
    }
    Stage stage((int)ins.size());
    stage.Parts[0].swap(h);
    return Finish(g,target,stage,score);
}

/**Function*************************************************************

  Synopsis    [Scores regular column schedules directly from the input AIG.]

***********************************************************************/
PackedPlan FitPacked( const SignatureIndex & target, Encoding enc )
{
    PackedPlan best = {};
    std::vector<char> phase = UpperPhases(target,enc);
    bool mixed = std::count(phase.begin(),phase.end(),1) > (int)phase.size()/8;
    for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
        for ( int layout = 0; layout < (enc.Step ? (enc.NegZero ? (mixed ? 8 : 6) : 2) : 1); layout++ )
            for ( int kind = 0; kind < (enc.Step && layout < 4 ? 3 : 4); kind++ )
            {
                Encoding e = enc;
                if ( axis ) e.Swap = !e.Swap;
                Layout f = {0,0,4};
                f.TopSlot = !(layout & 1);
                if ( layout >= 2 ) f.Correct = 0;
                if ( layout >= 4 && layout < 6 ) f.PadDigit = true;
                if ( layout >= 6 ) f.TopMask = phase;
                PackedPlan p = {e,f,kind,0};
                Meter m;
                if ( Packed({NULL,&m},target,target.Inputs,p).empty() ) continue;
                p.Rate = (double)m.Seen/std::max(1,m.Total);
                if ( p.Rate > best.Rate ) best = p;
            }
    if ( best.Rate<.93 )
        for ( int axis=0; axis<(enc.Step ? 1 : 2); axis++ )
            for ( int j=0; j<(enc.Step && enc.NegZero ? 8 : 1); j++ )
            {
                Encoding e=enc;
                if ( axis ) e.Swap=!e.Swap;
                Layout f;
                f.First=j&4 ? 2 : 0; f.TopSlot=(j&1)!=0; f.PadDigit=(j&2)!=0;
                PackedPlan plan={e,f,4,0};
                Meter m;
                if ( Packed({NULL,&m},target,target.Inputs,plan).empty() ) continue;
                plan.Rate=(double)m.Seen/std::max(1,m.Total);
                if ( plan.Rate>best.Rate ) best=plan;
                if ( best.Rate>.998 ) return best;
            }
    return best;
}

/**Function*************************************************************

  Synopsis    [Recovers arbitrary word-level carry-save trees.]

  Description [A whole row may be compressed with any two live rows. A
  queue scores a triple only when its newest row is created. The scores use
  columns where all three operands are active, so copying sparse edges does
  not make an unrelated triple look like an adder.]

***********************************************************************/
struct WordOp { int A, B, C; };
struct WordPlan
{
    Encoding Enc;
    Layout Form;
    std::vector<WordOp> Ops;
    double Rate = 0;
};

/**Function*************************************************************

  Synopsis    [Compresses three aligned words into sum and carry rows.]

***********************************************************************/
void AddWords( const Logic & g, const SignatureIndex & target, Heap & rows, WordOp op, int & score )
{
    int width = (int)rows[0].size();
    Row s(width), c(width,Zero);
    for ( int i = 0; i < width; i++ )
    {
        Bit carry;
        BuildCounter(g,target,rows[op.A][i],rows[op.B][i],rows[op.C][i],s[i],carry,score);
        if ( i+1 < width ) c[i+1] = carry;
    }
    rows.push_back(std::move(s));
    rows.push_back(std::move(c));
}

struct WordTrial
{
    int Score;
    WordOp Op;
    bool operator<( const WordTrial & other ) const
    {
        if ( Score != other.Score ) return Score < other.Score;
        return std::tie(Op.A,Op.B,Op.C) > std::tie(other.Op.A,other.Op.B,other.Op.C);
    }
};

/**Function*************************************************************

  Synopsis    [Fits word-aligned three-input compressors to observed signatures.]

***********************************************************************/
WordPlan FitWords( const SignatureIndex & target, Encoding e, Layout f, bool finishSparse = false )
{
    Heap rows;
    Products({NULL},target.Inputs,e,f,&rows);
    int width = (int)target.Inputs.size(), original = (int)rows.size();
    WordPlan plan = {e,f,{},0};
    if ( width < 12 || original < 3 ) return plan;
    std::vector<int> lo, hi;
    std::vector<char> live(original,1);
    std::priority_queue<WordTrial> queue;
    auto bounds = [&](const Row & row)
    {
        int a = 0, b = width;
        while ( a < b && !row[a].Lit ) a++;
        while ( b > a && !row[b-1].Lit ) b--;
        lo.push_back(a); hi.push_back(b);
    };
    for ( const Row & row : rows ) bounds(row);
    auto offer = [&](int i,int j,int k)
    {
        int a = std::max(lo[i],std::max(lo[j],lo[k])), b = std::min(hi[i],std::min(hi[j],hi[k]));
        if ( b-a < 3 ) return;
        int step = std::max(1,(b-a)/20), hit = 0, count = 0, run = 0, longest = 0;
        for ( int p = a+step/2; p < b; p += step )
        {
            Bit x = rows[i][p], y = rows[j][p], z = rows[k][p];
            if ( x.Sim == Zero.Sim || y.Sim == Zero.Sim || z.Sim == Zero.Sim ) continue;
            Sig s = x.Sim^y.Sim, c = (x.Sim&y.Sim)|(s&z.Sim);
            int q = target.Has(s^z.Sim)+target.Has(c);
            hit += q; count++;
            run = q == 2 ? run+1 : 0;
            longest = std::max(longest,run);
        }
        if ( count >= 3 && (hit >= 1.4*count || longest >= 4) )
            queue.push({1000*hit/(2*count) + 2*std::min(b-a,width/2),{i,j,k}});
    };
    // Short matrices can afford all initial triples, including a separated
    // correction row. Larger matrices start with nearby rows. All later
    // sums and carries can combine with any two remaining words.
    int span = original <= 40 ? original : 9;
    for ( int k = 2; k < original; k++ )
        for ( int j = std::max(1,k-span+1); j < k; j++ )
            for ( int i = std::max(0,k-span); i < j; i++ ) offer(i,j,k);
    Meter m;
    int score = 0;
    for ( ; !queue.empty(); )
    {
        WordOp op = queue.top().Op;
        queue.pop();
        if ( !live[op.A] || !live[op.B] || !live[op.C] ) continue;
        int first = (int)rows.size();
        AddWords({NULL,&m},target,rows,op,score);
        live[op.A] = live[op.B] = live[op.C] = 0;
        live.resize(rows.size(),1);
        plan.Ops.push_back(op);
        for ( int k = first; k < (int)rows.size(); k++ )
        {
            bounds(rows[k]);
            for ( int j = 1; j < k; j++ ) if ( live[j] )
                for ( int i = 0; i < j; i++ ) if ( live[i] ) offer(i,j,k);
        }
    }
    int active = original-(int)plan.Ops.size();
    // A row containing one sign correction never supplies three overlapping
    // data bits. Its cell still acts as a half adder wherever the other two
    // words overlap. Complete a mostly recovered tree using these positions.
    while ( finishSparse && active >= 3 && active <= 12 )
    {
        WordOp best = {};
        double rate = 0;
        for ( int k = 2; k < (int)rows.size(); k++ ) if ( live[k] )
            for ( int j = 1; j < k; j++ ) if ( live[j] )
                for ( int i = 0; i < j; i++ ) if ( live[i] )
                {
                    int seen = 0, total = 0;
                    for ( int col = 0; col < width; col++ )
                    {
                        Bit x = rows[i][col], y = rows[j][col], z = rows[k][col];
                        if ( (x.Lit != 0)+(y.Lit != 0)+(z.Lit != 0) < 2 ) continue;
                        Sig p = x.Sim^y.Sim;
                        seen += target.Has(p^z.Sim)+target.Has((x.Sim&y.Sim)|(p&z.Sim));
                        total += 2;
                    }
                    double q = (double)seen/std::max(1,total);
                    if ( total >= 6 && q > rate ) { rate = q; best = {i,j,k}; }
                }
        if ( rate < .35 ) break;
        AddWords({NULL,&m},target,rows,best,score);
        live[best.A] = live[best.B] = live[best.C] = 0;
        live.resize(rows.size(),1);
        plan.Ops.push_back(best);
        active--;
    }
    if ( active > 2 ) m.Total += 3*(active-2)*width;
    plan.Rate = (double)m.Seen / std::max(1,m.Total);
    return plan;
}

/**Function*************************************************************

  Synopsis    [Replays the fitted word compressor stages and emits the final sum.]

***********************************************************************/
Row MakeWords( const Logic & g, const SignatureIndex & target, const Row & ins, const WordPlan & plan, CounterMatches * matches=NULL )
{
    Heap rows;
    Products(g,ins,plan.Enc,plan.Form,&rows);
    if ( matches ) matches->MatchRows(rows,0);
    int score = 0, width = (int)ins.size();
    std::vector<char> live(rows.size()+2*plan.Ops.size(),1);
    for ( WordOp op : plan.Ops )
    {
        if ( op.A >= (int)rows.size() || op.B >= (int)rows.size() || op.C >= (int)rows.size()
          || !live[op.A] || !live[op.B] || !live[op.C] ) break;
        AddWords(g,target,rows,op,score);
        if ( matches ) matches->MatchRows(rows,rows.size()-2);
        live[op.A] = live[op.B] = live[op.C] = 0;
    }
    Heap left;
    for ( int j = 0; j < (int)rows.size(); j++ ) if ( live[j] ) left.push_back(std::move(rows[j]));
    if ( matches )
    {
        Heap columns(width);
        for ( const Row & row : left )
            for ( int i=0; i<width; i++ ) Push(columns,i,row[i]);
        return FinishMatched(g,target,*matches,std::move(columns));
    }
    if ( left.size() <= 2 ) return FinishRows(g,target,left,score);
    Heap h(width+1);
    for ( const Row & row : left )
        for ( int j = 0; j < width; j++ ) Push(h,j,row[j]);
    Counts stats;
    Row out;
    for ( int j = 0; j < width; j++ ) out.push_back(Reduce(g,target,h[j],h[j+1],stats,score));
    return out;
}

/**Function*************************************************************

  Synopsis    [Infers the redundant carries of a column of 4:2 compressors.]

  Description [The two carries have the same weight. One feeds the adjacent
  compressor and the other survives to the next stage. A prospective carry
  can be checked against the parity of the next compressor before choosing
  which three same-weight inputs produce it.]

***********************************************************************/
Stage LinkedStage( const Logic & g, const SignatureIndex & target, const Heap & in, bool adapt )
{
    int width = (int)in.size();
    Stage out(width);
    Row links;
    for ( int i = 0; i < width; i++ )
    {
        const Row & row = in[i];
        Row outgoing;
        for ( int j = 0; 4*j < (int)row.size() || j < (int)links.size(); j++ )
        {
            int k = 4*j, n = std::min(4,(int)row.size()-k);
            Bit ci = At(links,j), args[4];
            for ( int t = 0; t < 4; t++ ) args[t] = At(row,k+t);
            if ( n <= 0 || (n == 1 && ci.Lit == 0) )
            {
                Push(out.Parts[0],i,n > 0 ? args[0] : ci);
                outgoing.push_back(Zero);
                continue;
            }
            Sig next;
            bool hasNext = i+1 < width && (int)in[i+1].size() > k;
            if ( hasNext )
                for ( int t = k; t < std::min(k+4,(int)in[i+1].size()); t++ )
                    next = next ^ in[i+1][t].Sim;
            int single = 3, swap = 0, best = -1;
            // Try the conventional assignment first to break ties.
            if ( adapt )
                for ( int t = 3; t >= 0; t-- )
                {
                    Sig a = args[(t+1)%4].Sim, b = args[(t+2)%4].Sim, c = args[(t+3)%4].Sim;
                    Sig p = a^b^c, u = (a&b) | ((a^b)&c);
                    Sig v = (p&args[t].Sim) | ((p^args[t].Sim)&ci.Sim);
                    for ( int s = 0; s < 2; s++ )
                    {
                        Sig fwd = s ? v : u, left = s ? u : v;
                        int score = 4*target.Has(left) + 2*target.Has(fwd) + target.Has(p);
                        if ( hasNext ) score += 8*target.Has(fwd^next);
                        if ( score > best ) { best = score; single = t; swap = s; }
                    }
                }
            Bit mid, co, sum, carry;
            BuildCounter(g,target,args[(single+1)%4],args[(single+2)%4],args[(single+3)%4],mid,co,out.Score);
            BuildCounter(g,target,mid,args[single],ci,sum,carry,out.Score);
            if ( swap ) std::swap(carry,co);
            outgoing.push_back(co);
            Push(out.Parts[1],i,sum);
            Push(out.Parts[2],i+1,carry);
        }
        links.swap(outgoing);
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Fits successive linked compressors and their row packing.]

***********************************************************************/
struct LinkedPlan
{
    Encoding Enc;
    Layout Form;
    std::vector<int> Steps;
    double Rate = 0;
};

/**Function*************************************************************

  Synopsis    [Fits a schedule with linked carries between adjacent columns.]

***********************************************************************/
LinkedPlan FitLinked( const SignatureIndex & target, Encoding enc )
{
    LinkedPlan best = {};
    int width = (int)target.Inputs.size();
    for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
        for ( int layout = 0; layout < (enc.Step ? 3 : 1); layout++ )
        {
            Encoding e = enc;
            if ( axis ) e.Swap = !e.Swap;
            Layout f = {0,0,4};
            f.TopSlot = layout == 1;
            if ( layout == 2 ) f.First = 2;
            Stage prev(width);
            prev.Parts[0] = Products({NULL},target.Inputs,e,f);
            Meter m;
            std::vector<int> path;
            while ( Width(prev) > 2 && path.size() < 16 )
            {
                int bestGrade = -1000000000, choice = 0;
                Meter level;
                Stage selected(width);
                for ( int order : {7,6,9,8,1,0,3,5} )
                {
                    Heap in(width);
                    for ( int i = 0; i < width; i++ ) in[i] = Gather(prev,i,order,false);
                    for ( int adapt = 0; adapt < 2; adapt++ )
                    {
                        Meter cur;
                        Stage next = LinkedStage({NULL,&cur},target,in,adapt != 0);
                        int grade = 3*cur.Seen-2*cur.Total;
                        if ( grade > bestGrade )
                        {
                            bestGrade = grade; choice = 2*order+adapt; level = cur;
                            selected = std::move(next);
                        }
                    }
                    if ( path.empty() ) break;
                }
                if ( path.empty() && level.Seen < 0.72*level.Total ) break;
                if ( Width(selected) >= Width(prev) && path.size() > 1 ) break;
                path.push_back(choice);
                prev = std::move(selected);
                m.Seen += level.Seen; m.Total += level.Total;
            }
            if ( path.empty() ) continue;
            int dummy = 0;
            if ( Width(prev) <= 2 ) Finish({NULL,&m},target,prev,dummy);
            else m.Total += 5*Width(prev)*(int)prev.Parts[0].size()/2;
            double rate = (double)m.Seen / std::max(1,m.Total);
            if ( rate > best.Rate ) best = {e,f,std::move(path),rate};
        }
    return best;
}

/**Function*************************************************************

  Synopsis    [Replays a fitted linked-carry schedule.]

***********************************************************************/
Row MakeLinked( const Logic & g, const SignatureIndex & target, const Row & ins, const LinkedPlan & plan )
{
    int width = (int)ins.size();
    Stage stage(width);
    stage.Parts[0] = Products(g,ins,plan.Enc,plan.Form);
    for ( int q : plan.Steps )
    {
        Heap in(width);
        for ( int i = 0; i < width; i++ ) in[i] = Gather(stage,i,q/2,false);
        stage = LinkedStage(g,target,in,(q&1) != 0);
    }
    int score = 0;
    if ( Width(stage) <= 2 ) return Finish(g,target,stage,score);
    Counts stats;
    Heap h(width+1);
    for ( int i = 0; i < width; i++ ) h[i] = Gather(stage,i,0,false);
    Row out;
    for ( int i = 0; i < width; i++ ) out.push_back(Reduce(g,target,h[i],h[i+1],stats,score));
    return out;
}

/**Function*************************************************************

  Synopsis    [Accumulates partial-product rows with ripple or carry-save adders.]

  Description [Rows may arrive from either end. In the carry-save form the
  two accumulator words have full product width and the carry is shifted.]

***********************************************************************/
Row Accumulate( const Logic & g, const SignatureIndex & target, const Heap & rows, bool reverse, int mode, int & score,
                CounterMatches * matches = NULL )
{
    int width = (int)rows[0].size();
    Row a(width,Zero), b(width,Zero);
    bool ripple = mode == 1;
    int first = 0;
    if ( mode == 2 && rows.size() >= 2 )
    {
        a = rows[reverse ? rows.size()-1 : 0];
        b = rows[reverse ? rows.size()-2 : 1];
        first = 2;
    }
    for ( int r = first; r < (int)rows.size(); r++ )
    {
        const Row & add = rows[reverse ? (int)rows.size()-1-r : r];
        Bit carry = Zero;
        Row next(width,Zero);
        for ( int i = 0; i < width; i++ )
        {
            Bit c;
            BuildCounter(g,target,a[i],add[i],ripple ? carry : b[i],a[i],c,score);
            if ( matches )
            {
                matches->Replace(a[i],i);
                if ( i+1<width ) matches->Replace(c,i+1);
            }
            if ( ripple ) carry = c;
            else if ( i+1 < width ) next[i+1] = c;
        }
        b.swap(next);
    }
    if ( ripple ) return a;
    if ( matches )
    {
        Heap heap(width);
        for ( int k=0; k<width; k++ ) heap[k]={a[k],b[k]};
        return FinishMatched(g,target,*matches,std::move(heap));
    }
    return FinishRows(g,target,{a,b},score);
}

struct ArrayPlan
{
    Encoding Enc;
    Layout Form;
    int Mode = -1;
    bool Reverse = false;
};

/**Function*************************************************************

  Synopsis    [Tests whether enough of the sampled counter signatures matched.]

***********************************************************************/
bool StrongCounterVotes( const Meter & m, int width )
{
    return m.Total >= width && m.Seen >= 0.955*m.Total;
}

/**Function*************************************************************

  Synopsis    [Fits a regular array to simulated partial-product row counters.]

***********************************************************************/
ArrayPlan FitArray( const SignatureIndex & target, Encoding enc, int verbose )
{
    int n = (int)target.Inputs.size()/2, dummy = 0;
    for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
    {
        Encoding e = enc;
        if ( axis ) e.Swap = !e.Swap;
        for ( int style = 0; style < (enc.Step ? 3 : 1); style++ )
        {
            Layout form = {0,0,style};
            Heap rows;
            Products({NULL},target.Inputs,e,form,&rows);
            for ( int mode : {2,0,1} )
                for ( int rev = 0; rev < 2; rev++ )
                {
                    Meter m;
                    Accumulate({NULL,&m},target,rows,rev != 0,mode,dummy);
                    if ( !StrongCounterVotes(m,n) ) continue;
                    if ( verbose ) Abc_Print(1,"&mulmatch: %.2f%% of array counter votes matched.\n",100.0*m.Seen/m.Total);
                    return {e,form,mode,rev!=0};
                }
        }
    }
    return {};
}

/**Function*************************************************************

  Synopsis    [Replays a high-coverage sequence of regular adder stages.]

***********************************************************************/
Row FastStages( const Logic & g, const SignatureIndex & target, const Row & ins, Encoding enc, int verbose )
{
    int n = (int)ins.size()/2, dummy = 0;
    if ( !enc.Step )
    {
        Fit fits[5];
        Heap heap = Products({NULL},target.Inputs,enc);
        Infer(target,heap,{},fits,3);
        for ( int k = 0; k < 3; k++ )
        {
            if ( fits[k].Score < 0 ) continue;
            Meter m;
            Stage stage(2*n);
            stage.Parts[0] = heap;
            for ( Rule rule : fits[k].Rules ) stage = Advance({NULL,&m},target,stage,rule);
            if ( Width(stage) > 2 ) continue;
            Finish({NULL,&m},target,stage,dummy);
            if ( !StrongCounterVotes(m,n) ) continue;
            stage = Stage(2*n);
            stage.Parts[0] = Products(g,ins,enc);
            for ( Rule rule : fits[k].Rules ) stage = Advance(g,target,stage,rule);
            if ( Width(stage) > 2 ) continue;
            if ( verbose ) Abc_Print(1,"&mulmatch: %.2f%% of stage counter votes matched.\n",100.0*m.Seen/m.Total);
            return Finish(g,target,stage,dummy);
        }
    }
    return Row();
}

/**Function*************************************************************

  Synopsis    [Cleans the candidate and aligns its arithmetic cones with the target.]

***********************************************************************/
Gia_Man_t * Complete( Gia_Man_t * pGia, Gia_Man_t * p, int verbose, bool carryRows = false, bool simple = false )
{
    Gia_ManHashStop(p);
    Gia_Man_t * clean = Gia_ManCleanup(p);
    Gia_ManStop(p);
    Gia_Man_t * aligned = Acec_MulAlign(pGia,clean,verbose,carryRows,simple);
    Gia_ManStop(clean);
    return aligned;
}

/**Function*************************************************************

  Synopsis    [Constructs common PI patterns with long runs in the product.]

  Description [For an odd A, bitwise modular inversion chooses B for any
  desired low product word. For the high word Q, choose B=ceil(Q*2^N/A)
  with Q<A. Its product lies between Q*2^N and (Q+1)*2^N. Long zero or
  one runs exercise carry propagation seldom reached by random operands.]

***********************************************************************/
void ProductRuns( int n, word * patterns, int words )
{
    word state=ABC_CONST(0x58e932f172d74bb3);
    auto random=[&]() { state^=state>>12; state^=state<<25; state^=state>>27; return state*ABC_CONST(0x2545f4914f6cdd1d); };
    std::vector<unsigned char> a(n),b(n),q(n),rem(n+1);
    for ( int w=0; w<words; w++ )
        for ( int lane=0; lane<64; lane++ )
        {
            for ( int k=0; k<n; k++ ) { word r=random(); a[k]=(unsigned char)(r&1); q[k]=(unsigned char)((r>>1)&1); }
            a[0]=a[n-1]=1;
            int length=std::min(n,std::max(3,(int)(random()%(unsigned)n)+1));
            int first=(int)(random()%(unsigned)(n-length+1));
            for ( int k=first; k<first+length; k++ ) q[k]=(lane>>1)&1;
            if ( (w+lane)&1 )
            {
                // Divide Q*2^N by A. Repair an out-of-range high word by
                // raising A, preserving the chosen run wherever possible.
                auto less=[](const std::vector<unsigned char> & x,const std::vector<unsigned char> & y)
                { return std::lexicographical_compare(x.rbegin(),x.rend(),y.rbegin(),y.rend()); };
                if ( !less(q,a) ) { std::fill(a.begin(),a.end(),1); if ( !less(q,a) ) q[0]=0; }
                std::copy(q.begin(),q.end(),rem.begin()); rem[n]=0;
                for ( int i=n-1; i>=0; i-- )
                {
                    for ( int k=n; k>0; k-- ) rem[k]=rem[k-1];
                    rem[0]=0;
                    int k=n-1;
                    while ( k>=0 && rem[k]==a[k] ) k--;
                    b[i]=rem[n] || k<0 || rem[k]>a[k];
                    if ( b[i] )
                    {
                        int borrow=0;
                        for ( int h=0; h<n; h++ )
                        {
                            int v=(int)rem[h]-a[h]-borrow;
                            borrow=v<0; rem[h]=(unsigned char)(v+2*borrow);
                        }
                        rem[n]=0;
                    }
                }
                if ( std::find(rem.begin(),rem.end(),1)!=rem.end() )
                    for ( int k=0; k<n; k++ ) { b[k]^=1; if ( b[k] ) break; }
            }
            else
            {
                int carry=0;
                for ( int k=0; k<n; k++ )
                {
                    for ( int j=1; j<=k; j++ ) carry+=a[j]&b[k-j];
                    b[k]=(unsigned char)((carry&1)^q[k]);
                    carry=(carry+b[k])/2;
                }
            }
            if ( lane&4 ) a.swap(b);
            for ( int k=0; k<n; k++ )
            {
                patterns[(size_t)w*2*n+k]|=(word)a[k]<<lane;
                patterns[(size_t)w*2*n+n+k]|=(word)b[k]<<lane;
            }
        }
}

/**Function*************************************************************

  Synopsis    [Rebuilds counter matches using formally distinguished input patterns.]

***********************************************************************/
Acec_MulAttempt_t MatchedTree( Gia_Man_t * pGia, const SignatureIndex & target, int fVerbose, bool simple,
                         const std::function<Row(const Logic &,const Row &,CounterMatches *)> & build )
{
    int nIns=Gia_ManCiNum(pGia);
    Gia_Man_t * fastGraph=Gia_ManStart(Gia_ManObjNum(pGia));
    char fastName[]="mulmatch";
    fastGraph->pName=Abc_UtilStrsav(fastName);
    Gia_ManHashStart(fastGraph);
    Row in=target.Inputs;
    for ( Bit & b : in ) b.Lit=Gia_ManAppendCi(fastGraph);
    Row fastBits=build({fastGraph},in,NULL);
    Gia_Man_t * fast=NULL;
    std::vector<char> known(nIns);
    if ( !fastBits.empty() )
    {
        for ( Bit b : fastBits ) Gia_ManAppendCo(fastGraph,b.Lit);
        fast=Complete(pGia,fastGraph,0,false,simple);
        if ( !fast ) return {NULL,1};
        if ( simple ) return {fast,0};
        int verdict=Acec_MulProbe(pGia,fast,650,known.data(),NULL,0,NULL);
        if ( verdict==ACEC_MUL_INCONSISTENT ||
             (verdict==ACEC_MUL_UNDECIDED && !Acec_MulCheckProduct(fast,nIns/2)) )
        {
            Gia_ManStop(fast);
            return {NULL,1};
        }
        if ( verdict!=ACEC_MUL_UNDECIDED ) return {fast,0};
    }
    else Gia_ManStop(fastGraph);
    std::vector<word> history, patterns(nIns);
    Gia_Man_t * best=NULL;
    int bestPending=0;
    std::vector<Gia_Man_t *> alternatives;
    auto releaseCandidates = [&]() {
        if ( fast ) Gia_ManStop(fast);
        if ( best ) Gia_ManStop(best);
        for ( Gia_Man_t * alt : alternatives ) Gia_ManStop(alt);
    };
    std::vector<int> bounds, observed(nIns);
    bool tryWindows=nIns>=128 && nIns<=384;
    bool openWindows=false;
    for ( int round=0; round<4+(int)tryWindows; round++ )
    {
        Gia_Man_t * graph=Gia_ManStart(std::max(nIns+1,Gia_ManObjNum(pGia)));
        char name[]="mulmatch";
        graph->pName=Abc_UtilStrsav(name);
        Gia_ManHashStart(graph);
        Row inputs=target.Inputs;
        for ( Bit & b : inputs ) b.Lit=Gia_ManAppendCi(graph);
        bool window=tryWindows && round==1;
        int mode=round-(int)(tryWindows && round>=1);
        CounterMatches matches(pGia,graph,target,inputs,history,false,mode>=2,mode==2,mode==1,window);
        Row out=build({graph},inputs,&matches);
        if ( out.empty() ) { Gia_ManStop(graph); break; }
        Vec_Int_t * bits=Vec_IntAlloc(nIns);
        for ( Bit b : out ) Vec_IntPush(bits,b.Lit);
        std::fill(patterns.begin(),patterns.end(),0);
        int pending, refine;
        for ( int k=0; k<nIns; k++ ) observed[k]=matches.Output(k);
        bounds.resize(bounds.size()+2*nIns);
        Gia_Man_t * res=Acec_MulRepair(graph,matches.Checks,bits,matches.OriginalSize,matches.FinalStart,matches.Frontier.data(),(int)matches.Frontier.size(),patterns.data(),&pending,&refine,fVerbose,observed.data(),bounds.data()+bounds.size()-2*nIns);
        Vec_IntFree(bits); Gia_ManStop(graph);
        // Known bits and signed bounds are shared only among candidates for the same product.
        if ( !res || !Acec_MulCheckProduct(res,nIns/2) )
        {
            if ( res ) Gia_ManStop(res);
            releaseCandidates();
            return {NULL,1};
        }
        Gia_Man_t * proved=NULL;
        int verdict=Acec_MulProbe(pGia,res,600,known.data(),bounds.data(),(int)(bounds.size()/(2*nIns)),&proved);
        if ( verdict!=ACEC_MUL_UNDECIDED )
        {
            releaseCandidates();
            if ( verdict==ACEC_MUL_INCONSISTENT )
            {
                Gia_ManStop(res);
                return {NULL,1};
            }
            if ( proved )
            {
                if ( fVerbose ) Abc_Print(1,"&mulmatch: all output bits certified using signed correction bounds.\n");
                Gia_ManStop(res); res=proved;
            }
            return {res,0};
        }
        if ( !best || pending<bestPending )
        {
            if ( best ) alternatives.push_back(best);
            best=res; bestPending=pending;
        }
        else alternatives.push_back(res);
        openWindows|=window;
        if ( (!pending && !window) || (!refine && mode>=3) ) break;
        if ( round==0 )
        {
            int directed=nIns<=512 ? std::min(16,4096/nIns) : 0;
            history.resize((8+directed)*(size_t)nIns);
            Acec_MulRarePatterns(pGia,history.data(),8);
            if ( directed ) ProductRuns(nIns/2,history.data()+8*(size_t)nIns,directed);
        }
        if ( refine ) history.insert(history.end(),patterns.begin(),patterns.end());
    }
    Gia_Man_t * other=NULL;
    if ( best && (bestPending || openWindows) )
    {
        Gia_Man_t * graph=Gia_ManStart(Gia_ManObjNum(pGia));
        Gia_ManHashStart(graph);
        Row inputs=target.Inputs;
        for ( Bit & b : inputs ) b.Lit=Gia_ManAppendCi(graph);
        CounterMatches certified(pGia,graph,target,inputs,history,true,true);
        Row out=build({graph},inputs,&certified);
        if ( !out.empty() )
        {
            for ( Bit b : out ) Gia_ManAppendCo(graph,b.Lit);
            Gia_ManHashStop(graph);
            other=Gia_ManCleanup(graph);
        }
        Gia_ManStop(graph);
    }
    if ( !best ) return {fast,0};
    alternatives.insert(alternatives.begin(),best);
    if ( other ) alternatives.push_back(other);
    if ( fast ) alternatives.push_back(fast);
    Gia_Man_t * ref=Acec_MulPolishChoices(pGia,alternatives.data(),(int)alternatives.size(),fVerbose,bounds.data(),(int)(bounds.size()/(2*nIns)));
    return {ref,ref==NULL};
}

/**Function*************************************************************

  Synopsis    [Tries packed and signed-digit counter trees supported by the observed votes.]

***********************************************************************/
Acec_MulAttempt_t MatchDigitTrees( Gia_Man_t * pGia, const SignatureIndex & target, Encoding enc,
                             const PackedPlan & packed, int fSimple, int fVerbose )
{
    int n=Gia_ManPiNum(pGia)/2;
    if ( n>=64 && packed.Rate>=.92 && (packed.Kind==0 || packed.Kind==4) )
    {
        Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,fSimple!=0,[&](const Logic & g,const Row & in,CounterMatches * m) {
            return Packed(g,target,in,packed,NULL,m); });
        if ( result.fFailed || result.pRef ) return result;
    }
    if ( n>=16 && n%4==0 && packed.Rate<.76 && (!enc.Step || (enc.Step==2 && enc.NegZero)) )
    {
        double coverage=0;
        Encoding candidate=enc;
        for ( int flip=0; flip<(enc.Step ? 1 : 2); flip++ )
        {
            Encoding e=enc;
            if ( flip ) e.Swap=!e.Swap;
            Meter m;
            SignedDigits({NULL,&m},target,target.Inputs,e,NULL,false);
            double rate=(double)m.Seen/std::max(1,m.Total);
            if ( rate>coverage ) { candidate=e; coverage=rate; }
        }
        if ( fVerbose ) Abc_Print(1,"&mulmatch: signed-digit counter coverage %.2f%%.\n",100*coverage);
        if ( coverage>=.74 )
        {
            Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,fSimple!=0,[&](const Logic & g,const Row & in,CounterMatches * m) {
                return SignedDigits(g,target,in,candidate,m,true); });
            if ( result.fFailed || result.pRef ) return result;
        }
    }
    if ( n>=16 && n%4==0 && packed.Rate<.83 && (!enc.Step || (enc.Step==2 && enc.NegZero)) )
    {
        Encoding candidate=enc;
        double best=0;
        for ( int flip=0; flip<(enc.Step ? 1 : 2); flip++ )
        {
            Encoding e=enc;
            if ( flip ) e.Swap=!e.Swap;
            Meter m;
            BoundedQuads({NULL,&m},target,target.Inputs,e,NULL,false);
            double rate=(double)m.Seen/std::max(1,m.Total);
            if ( rate>best ) { best=rate; candidate=e; }
        }
        if ( fVerbose ) Abc_Print(1,"&mulmatch: bounded four-to-two counter coverage %.2f%%.\n",100*best);
        if ( best>=.85 )
        {
            Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,fSimple!=0,[&](const Logic & g,const Row & in,CounterMatches * m) {
                return BoundedQuads(g,target,in,candidate,m,true); });
            if ( result.fFailed || result.pRef ) return result;
        }
    }
    return {NULL,0};
}

struct ReductionPlans
{
    PackedPlan Packed = {};
    PopPlan Population = {};
    WidePlan Quads = {}, Pairs = {}, Wide = {};
    WordPlan Words = {};
    LinkedPlan Linked = {};
    int QuadMode = 0;
    Fit Standard[6], Regular[6];
    double Rates[6] = {}, RegularFraction = 0;
};

/**Function*************************************************************

  Synopsis    [Builds and ranks complete arithmetic alternatives when no single schedule dominates.]

***********************************************************************/
Gia_Man_t * SelectMultiplierCones( Gia_Man_t * pGia, Gia_Man_t * p, const SignatureIndex & target,
                                   const Row & ins, Encoding enc, const ReductionPlans & plans,
                                   int fSimple, int fVerbose )
{
    int nIns=Gia_ManPiNum(pGia);
    Fit fits[5];
    Layout rowForm;
    RowPlan rowPlan;
    int rowScore = -1;
    for ( int correct = 0; correct < (enc.Step ? 4 : 1); correct++ )
        for ( int variant = 0; variant < (enc.Step ? 5 : 1); variant++ )
        {
            Layout form = {variant < 3 ? variant : 0, variant < 3 ? 0 : variant-2, correct};
            Heap rows;
            Heap heap = Products({NULL}, target.Inputs, enc, form, &rows);
            Infer(target,heap,form,fits);
            int score;
            if ( correct == 3 ) continue;
            RowPlan rp = InferRows(target,rows,score);
            if ( score > rowScore ) { rowScore = score; rowForm = form; rowPlan = std::move(rp); }
        }
    Vec_Wec_t * roots = Vec_WecAlloc(16);
    auto save = [&](const Row & outputs)
    {
        if ( outputs.size()!=(size_t)nIns ) return;
        Vec_Int_t * lits = Vec_WecPushLevel(roots);
        for ( Bit b : outputs ) Vec_IntPush(lits,b.Lit);
    };
    if ( plans.Packed.Rate > 0.55 )
    {
        Row out = Packed({p},target,ins,plans.Packed);
        if ( !out.empty() ) save(out);
    }
    if ( !plans.Population.Stages.empty() ) save(MakePop({p},target,ins,plans.Population));
    if ( !plans.Quads.Ops.empty() ) save(MakeWide({p},target,ins,plans.Quads,plans.QuadMode));
    if ( !plans.Pairs.Ops.empty() ) save(MakeWide({p},target,ins,plans.Pairs));
    if ( !plans.Wide.Ops.empty() ) save(MakeWide({p},target,ins,plans.Wide));
    if ( !plans.Words.Ops.empty() ) save(MakeWords({p},target,ins,plans.Words));
    if ( !plans.Linked.Steps.empty() ) save(MakeLinked({p},target,ins,plans.Linked));
    Counts stats;
    auto local = [&](Heap heap, Counts & cnt)
    {
        heap.resize(nIns+1);
        Row outs;
        int score = 0;
        for ( int i = 0; i < nIns; i++ ) outs.push_back(Reduce({p},target,heap[i],heap[i+1],cnt,score));
        save(outs);
    };
    int dummy = 0;
    Heap h = Products({p},ins,enc,{0,0,3});
    local(std::move(h),stats);
    for ( int kind = 0; kind < 5; kind++ )
    {
        const Fit & fit = fits[kind];
        if ( fit.Score < 0 ) continue;
        Stage stage(nIns);
        stage.Parts[0] = Products({p},ins,enc,fit.Form);
        for ( size_t i = 0; i < fit.Rules.size(); i++ )
        {
            stage = Advance({p},target,stage,fit.Rules[i]);
            // A hidden counter can invalidate the proposed ordering for later
            // stages. Recover from the observed intermediate boundary as well.
            if ( (i == 0 || i == 2) && (kind == 3 || kind == 4) && Width(stage) > 2 )
            {
                Heap columns;
                for ( int k = 0; k < nIns; k++ ) columns.push_back(Gather(stage,k,0,false));
                Counts tmp;
                local(std::move(columns),tmp);
            }
        }
        if ( Width(stage) <= 2 ) save(Finish({p},target,stage,dummy));
    }
    Heap rows;
    Products({p},ins,enc,rowForm,&rows);
    for ( RowRule rule : rowPlan ) rows = RowStage({p},target,rows,rule,dummy);
    if ( rows.size()<=2 ) save(FinishRows({p},target,rows,dummy));
    int arrayScore = -1, queueScore = -1;
    Layout arrayForm, queueForm;
    bool transpose = false, backwards = false, queueSwap = enc.Swap;
    int arrayMode = 0;
    QueueRule queueRule = {};
    for ( int f = 0; f < (enc.Step ? 3 : 2); f++ )
    {
        Encoding encoding = enc;
        if ( !enc.Step && f == 1 ) encoding.Swap = !encoding.Swap;
        Layout form = f == 0 ? rowForm : f == 1 ? Layout{0,0,3} : fits[0].Form;
        Heap inRows;
        Heap hh = Products({NULL},target.Inputs,encoding,form,&inRows);
        for ( int code = 0; code < 6; code++ )
        {
            int sc = 0;
            Accumulate({NULL},target,inRows,code & 1,code/2,sc);
            if ( sc > arrayScore )
            {
                arrayScore = sc; arrayForm = form; transpose = encoding.Swap; backwards = code & 1; arrayMode = code/2;
            }
        }
        for ( int size : {3,7} )
            for ( int flags = 0; flags < (size == 3 ? 8 : 16); flags++ )
            {
                QueueRule rule = {size,flags&1,flags&2,flags&4,flags&8};
                int sc = 0;
                CompressColumns({NULL},target,hh,rule,sc);
                if ( sc > queueScore ) { queueScore = sc; queueForm = form; queueRule = rule; queueSwap = encoding.Swap; }
            }
    }
    Encoding arrayEnc = enc;
    arrayEnc.Swap = transpose;
    rows.clear();
    Products({p},ins,arrayEnc,arrayForm,&rows);
    save(Accumulate({p},target,rows,backwards,arrayMode,dummy));
    Encoding queueEnc = enc;
    queueEnc.Swap = queueSwap;
    save(CompressColumns({p},target,Products({p},ins,queueEnc,queueForm),queueRule,dummy));
    Layout lookForm;
    Plan lookPath;
    int bestLook = -1;
    for ( int v = 0; v < (enc.Step ? 4 : 1); v++ )
    {
        Layout form = v < 2 ? Layout{0,v,4} : v == 2 ? fits[0].Form : Layout{2,0,4};
        int q;
        Plan path = LookAhead(target,Products({NULL},target.Inputs,enc,form),q);
        if ( q > bestLook ) { bestLook = q; lookForm = form; lookPath = std::move(path); }
    }
    if ( !lookPath.empty() )
    {
        Stage stage(nIns);
        stage.Parts[0] = Products({p},ins,enc,lookForm);
        for ( Rule rule : lookPath ) stage = Advance({p},target,stage,rule);
        if ( Width(stage) <= 2 ) save(Finish({p},target,stage,dummy));
        else
        {
            Heap columns;
            for ( int k = 0; k < nIns; k++ ) columns.push_back(Gather(stage,k,0,false));
            Counts tmp;
            local(std::move(columns),tmp);
        }
    }
    save(AlgebraicTree({p},target,Products({p},ins,enc,fits[0].Form)));
    for ( int alt = 0; alt < (enc.Step ? 2 : 1); alt++ )
    {
        Heap live = Products({p},ins,enc,alt ? Layout{0,0,4} : fits[0].Form);
        live.resize(nIns+1);
        Counts globalStats;
        // A guessed carry in a low column must not steal tokens from a
        // fully observed compressor elsewhere. Exhaust strong matches first.
        for ( unsigned mask : {128u,144u,240u} )
            for ( int k = 0; k < nIns; k++ )
                Reduce({p},target,live[k],live[k+1],globalStats,dummy,mask);
        local(std::move(live),globalStats);
    }
    for ( const Fit & fit : plans.Standard )
        if ( fit.Score >= 0 )
        {
            Row out = Replay({p},target,ins,enc,fit);
            if ( !out.empty() ) save(out);
        }
    for ( const Fit & fit : plans.Regular )
        if ( fit.Score >= 0 )
        {
            Row out = Replay({p},target,ins,enc,fit);
            if ( !out.empty() ) save(out);
        }
    if ( fVerbose ) Abc_Print(1,"&mulmatch: best regular arithmetic vote coverage %.2f%%.\n",100*plans.RegularFraction);
    for ( int k : {0,1,2} )
    {
        const Fit & base = plans.Rates[k] > 0.8 ? plans.Standard[k] : plans.Regular[k].Score >= 0 ? plans.Regular[k] : fits[k];
        if ( base.Score < 0 ) continue;
        for ( int adapt = 1; adapt <= (k==0 ? 2 : 1); adapt++ )
        {
            Stage stage(nIns);
            stage.Parts[0] = Products({p},ins,enc,base.Form);
            for ( Rule rule : base.Rules )
            {
                rule.Adapt = adapt;
                stage = Advance({p},target,stage,rule);
            }
            if ( Width(stage) <= 2 ) save(Finish({p},target,stage,dummy));
            else
            {
                Heap columns;
                for ( int j = 0; j < nIns; j++ ) columns.push_back(Gather(stage,j,0,false));
                Counts tmp;
                local(std::move(columns),tmp);
            }
        }
    }
    Vec_Wec_t * alternatives = Vec_WecAlloc(3);
    int chosen = Acec_MulSelect(pGia,p,roots,alternatives,fVerbose);
    if ( chosen < 0 )
    {
        Vec_WecFree(alternatives);
        Vec_WecFree(roots);
        Gia_ManStop(p);
        return NULL;
    }
    Vec_Int_t * selected = Vec_WecEntry(roots,chosen);
    int i, lit;
    Vec_IntForEachEntry(selected,lit,i) Gia_ManAppendCo(p,lit);
    int k;
    Vec_WecForEachLevel(alternatives,selected,k)
        Vec_IntForEachEntry(selected,lit,i) Gia_ManAppendCo(p,lit);
    Vec_WecFree(alternatives);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: selected construction %d of %d.\n",chosen+1,Vec_WecSize(roots));
    Vec_WecFree(roots);
    if ( fVerbose )
        Abc_Print(1, "&mulmatch: matched %d FA, %d HA, fallback %d in the column reduction.\n",
            stats.Full, stats.Half, stats.Other);
    return Complete(pGia,p,fVerbose,false,fSimple!=0);
}

/**Function*************************************************************

  Synopsis    [Fits arithmetic constructions to the target and selects their output cones.]

***********************************************************************/
Gia_Man_t * DeriveMultiplier( Gia_Man_t * pGia, int fSimple, int fVerbose )
{
    int nIns = Gia_ManPiNum(pGia), n = nIns/2;
    // Long expanded carries can hide shared cuts from CEC. The compact
    // reference tries the conventional prefix topologies at these widths.
    SignatureIndex target(pGia,fSimple && n>=64);
    Encoding enc = ChooseEncoding(target);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: %d x %d, digit step %d, swap %d, negative zero %d.\n",
        n,n,enc.Step,(int)enc.Swap,(int)enc.NegZero);
    ReductionPlans plans;
    plans.Packed = FitPacked(target,enc);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: column schedule %d matched %.2f%% of counter votes.\n",plans.Packed.Kind,100*plans.Packed.Rate);
    Acec_MulAttempt_t digitTree=MatchDigitTrees(pGia,target,enc,plans.Packed,fSimple,fVerbose);
    if ( digitTree.fFailed || digitTree.pRef ) return digitTree.pRef;
    Gia_Man_t * p = Gia_ManStart(Abc_MaxInt(nIns+1, Gia_ManObjNum(pGia)));
    char name[] = "mulmatch";
    p->pName = Abc_UtilStrsav(name);
    Gia_ManHashStart(p);
    Row ins = target.Inputs;
    for ( Bit & b : ins ) b.Lit = Gia_ManAppendCi(p);
    if ( plans.Packed.Rate >= 0.93 )
    {
        Heap operands;
        Row out = Packed({p},target,ins,plans.Packed,&operands);
        if ( !out.empty() )
        {
            for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
            for ( const Row & row : operands )
                for ( Bit b : row ) Gia_ManAppendCo(p,b.Lit);
            return Complete(pGia,p,fVerbose,true,fSimple!=0);
        }
    }
    ArrayPlan array = FitArray(target,enc,fVerbose);
    Row fast;
    if ( array.Mode >= 0 )
    {
        auto buildArray = [&](const Logic & g, const Row & inputs, CounterMatches * matches)
        {
            Heap rows;
            int score = 0;
            Products(g,inputs,array.Enc,array.Form,&rows);
            return Accumulate(g,target,rows,array.Reverse,array.Mode,score,matches);
        };
        if ( n>=64 && !fSimple )
        {
            Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,false,buildArray);
            if ( result.fFailed || result.pRef ) { Gia_ManStop(p); return result.pRef; }
        }
        fast=buildArray({p},ins,NULL);
    }
    else fast=FastStages({p},target,ins,enc,fVerbose);
    if ( !fast.empty() )
    {
        for ( Bit b : fast ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
    {
        Encoding e = enc;
        if ( axis ) e.Swap = !e.Swap;
        WordPlan w = FitWords(target,e,{});
        if ( e.Step && e.NegZero && w.Rate < .995 )
            for ( int first : {0,2} )
            {
                Layout f;
                f.First = first;
                f.BiasNear = 1;
                WordPlan trial = FitWords(target,e,f,true);
                if ( trial.Rate > w.Rate ) w = std::move(trial);
            }
        if ( w.Rate > plans.Words.Rate ) plans.Words = std::move(w);
    }
    if ( fVerbose && plans.Words.Rate ) Abc_Print(1,"&mulmatch: word compressor coverage %.2f%% (%d triples).\n",100*plans.Words.Rate,(int)plans.Words.Ops.size());
    if ( n>=64 && plans.Words.Rate>=.91 && (!enc.Step || enc.NegZero) )
    {
        Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,fSimple!=0,[&](const Logic & g,const Row & in,CounterMatches * m) {
            return MakeWords(g,target,in,plans.Words,m); });
        if ( result.fFailed || result.pRef ) { Gia_ManStop(p); return result.pRef; }
    }
    if ( plans.Words.Rate >= 0.95 )
    {
        Row out = MakeWords({p},target,ins,plans.Words);
        for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    if ( plans.Packed.Rate >= (enc.Step && !enc.NegZero ? 0.69 : 0.76) )
    {
        Heap operands;
        Row out = Packed({p},target,ins,plans.Packed,&operands);
        if ( !out.empty() )
        {
            for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
            for ( const Row & row : operands )
                for ( Bit b : row ) Gia_ManAppendCo(p,b.Lit);
            return Complete(pGia,p,fVerbose,true,fSimple!=0);
        }
    }
    if ( !enc.Step || (enc.Step==2 && enc.NegZero) )
    {
        Acec_MulAttempt_t weighted = Acec_MulWeighted(pGia,enc.Step ? 2 : 1,enc.Swap,fVerbose);
        if ( weighted.fFailed || weighted.pRef ) { Gia_ManStop(p); return weighted.pRef; }
    }
    for ( int axis=0; axis<(enc.Step ? 1:2); axis++ )
    {
        Encoding e=enc;
        if ( axis ) e.Swap=!e.Swap;
        for ( int holes=0;holes<2;holes++ )
            for ( int adapt=0;adapt<2;adapt++ )
                for ( int rev=0;rev<2;rev++ )
                {
                    WidePlan w=FitQuads(target,e,{},adapt!=0,holes!=0,rev!=0);
                    if ( w.Rate > plans.Quads.Rate ) { plans.Quads=std::move(w);plans.QuadMode=adapt; }
                }
    }
    if ( fVerbose && plans.Quads.Rate ) Abc_Print(1,"&mulmatch: adjacent word compressors matched %.2f%% (%d groups).\n",100*plans.Quads.Rate,(int)plans.Quads.Ops.size());
    if ( n>=64 && plans.Quads.Rate>=.85 )
    {
        Acec_MulAttempt_t result=MatchedTree(pGia,target,fVerbose,fSimple!=0,[&](const Logic & g,const Row & in,CounterMatches * m) {
            return MakeWide(g,target,in,plans.Quads,plans.QuadMode,m); });
        if ( result.fFailed || result.pRef ) { Gia_ManStop(p); return result.pRef; }
    }
    if ( plans.Quads.Rate>=.85 )
    {
        Row out=MakeWide({p},target,ins,plans.Quads,plans.QuadMode);
        for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    if ( plans.Quads.Rate > .15 )
        for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
        {
            Encoding e = enc;
            if ( axis ) e.Swap = !e.Swap;
            for ( int odd = 0; odd < (enc.Step ? 2 : 1); odd++ )
            {
                WidePlan w = FitPairs(target,e,{},odd != 0);
                if ( w.Rate > plans.Pairs.Rate ) plans.Pairs = std::move(w);
            }
        }
    if ( fVerbose && plans.Pairs.Rate ) Abc_Print(1,"&mulmatch: paired word compressors matched %.2f%% (%d groups).\n",100*plans.Pairs.Rate,(int)plans.Pairs.Ops.size());
    if ( plans.Pairs.Rate >= .90 )
    {
        Row out = MakeWide({p},target,ins,plans.Pairs);
        for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    for ( int axis = 0; axis < (enc.Step ? 1 : 2); axis++ )
    {
        Encoding e = enc;
        if ( axis ) e.Swap = !e.Swap;
        WidePlan trial = FitWide(target,e,{});
        if ( trial.Rate > plans.Wide.Rate ) plans.Wide=std::move(trial);
    }
    if ( fVerbose && plans.Wide.Rate ) Abc_Print(1,"&mulmatch: wide word counters matched %.2f%% (%d groups).\n",100*plans.Wide.Rate,(int)plans.Wide.Ops.size());
    if ( plans.Wide.Rate >= .94 )
    {
        Row out = MakeWide({p},target,ins,plans.Wide);
        for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    plans.Population=FitPop(target,enc);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: detected counters account for %.2f%% of heap reduction.\n",100*plans.Population.Fraction);
    FullRules(target,enc,plans.Standard,plans.Rates);
    int likely = (int)(std::max_element(plans.Rates,plans.Rates+6)-plans.Rates);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: complete regular rule coverage %.2f%%.\n",100*plans.Rates[likely]);
    if ( plans.Rates[likely] >= 0.982 )
    {
        Row out = Replay({p},target,ins,enc,plans.Standard[likely]);
        if ( !out.empty() )
        {
            for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
            return Complete(pGia,p,fVerbose,false,fSimple!=0);
        }
    }
    plans.Linked = FitLinked(target,enc);
    if ( fVerbose && plans.Linked.Rate ) Abc_Print(1,"&mulmatch: linked compressor coverage %.2f%%.\n",100*plans.Linked.Rate);
    if ( plans.Linked.Rate >= 0.965 )
    {
        Row out = MakeLinked({p},target,ins,plans.Linked);
        for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
        return Complete(pGia,p,fVerbose,false,fSimple!=0);
    }
    int topKind;
    FitRegular(target,enc,plans.Regular,plans.RegularFraction,topKind);
    if ( plans.RegularFraction > 0.982 )
    {
        Row out = Replay({p},target,ins,enc,plans.Regular[topKind]);
        if ( !out.empty() )
        {
            for ( Bit b : out ) Gia_ManAppendCo(p,b.Lit);
            if ( fVerbose ) Abc_Print(1,"&mulmatch: %d x %d, digit step %d, %.2f%% of regular counter votes matched.\n",n,n,enc.Step,100*plans.RegularFraction);
            return Complete(pGia,p,fVerbose,false,fSimple!=0);
        }
    }
    return SelectMultiplierCones(pGia,p,target,ins,enc,plans,fSimple,fVerbose);
}

/**Function*************************************************************

  Synopsis    [Builds a complete unsigned reference from the operand width.]

  Description [Masahiro Fujita's selector uses the same generators as
  %blast. No nodes from the target circuit are imported.]

***********************************************************************/
static Gia_Man_t * MakeBlastProduct( int n, int iGen, int fast, bool swap, bool simple )
{
    Gia_Man_t * p = Gia_ManStart( 2*n+32 );
    char name[] = "blast_ref";
    p->pName = Abc_UtilStrsav(name);
    p->fGiaSimple = simple;
    if ( !simple ) Gia_ManHashStart(p);
    std::vector<int> ci(2*n);
    for ( int & bit : ci ) bit = Gia_ManAppendCi(p);
    int * a = ci.data() + (swap ? n : 0);
    int * b = ci.data() + (swap ? 0 : n);
    Vec_Int_t * out = Vec_IntAlloc(2*n+4);
    Vec_Int_t tmp = {};
    Wlc_BlastMul( p, NULL, a, b, n, n, &tmp, out, 0, iGen, fast, 0 );
    Vec_IntErase( &tmp );
    Vec_IntFillExtra(out,2*n,0);
    for ( int i = 0; i < 2*n; ++i ) Gia_ManAppendCo(p,Vec_IntEntry(out,i));
    Vec_IntFree(out);
    if ( !simple )
    {
        Gia_ManHashStop(p);
        Gia_Man_t * q = Gia_ManCleanup(p);
        Gia_ManStop(p);
        p = q;
    }
    return p;
}

/**Function*************************************************************

  Synopsis    [Selects a %blast reference using signature overlap.]

  Description [Contributed by Masahiro Fujita. Even a perfect match
  requires a separate equivalence check on all outputs.]

***********************************************************************/
static Gia_Man_t * BlastMatch( Gia_Man_t * dut, int n, int verbose )
{
    SignatureIndex target(dut);
    Gia_Man_t * best = NULL;
    const char * bestName = NULL;
    double bestScore = -1.0;
    int bestDelta = 0, bestSwap = 0, bestSimple = 0, tested = 0;
    auto consider = [&]( int iGen, int fast, int swap, int simple )
    {
        Gia_Man_t * raw = MakeBlastProduct(n,iGen,fast,swap,simple);
        SignatureIndex cand(raw);
        int hits = 0;
        for ( const Sig & x : cand.All ) hits += target.Has(x);
        // Both signature sets include the primary inputs.
        double score = (2.0*hits) / (target.All.size()+cand.All.size());
        int delta = std::abs(Gia_ManAndNum(raw)-Gia_ManAndNum(dut));
        ++tested;
        if ( score > bestScore || (score == bestScore && delta < bestDelta) )
        {
            if ( best ) Gia_ManStop(best);
            best = raw;
            bestScore = score;
            bestDelta = delta;
            bestName = Wlc_BlastMulName( iGen, fast );
            bestSwap = swap;
            bestSimple = simple;
        }
        else Gia_ManStop(raw);
        return bestScore == 1.0 && bestDelta == 0;
    };
    // Preserve the original search order for candidates with equal scores and sizes.
    for ( int simple : {0,1} )
        for ( int swap : {0,1} )
            for ( int iGen = 0; Wlc_BlastMulName(iGen, 0); ++iGen )
                for ( int fast : {0,1} )
                    if ( consider(iGen, fast, swap, simple) )
                        goto done;
done:
    if ( verbose )
        Abc_Print(1,"&mulmatch: blast=%s swap=%d simple=%d tested=%d score=%.9f. Run &cec for proof.\n",
            bestName,bestSwap,bestSimple,tested,bestScore);
    // Low overlap is only an interface hint. Always leave the verdict to CEC.
    if ( bestScore < 0.10 )
        Abc_Print(ABC_WARNING, "&mulmatch: low signature overlap (%.3f). Check that inputs are unsigned A then B "
            "(%%blast -r interleaves inputs).\n", bestScore);
    return best;
}

} // namespace

/**Function*************************************************************

  Synopsis    [Derives and checks a full-width unsigned multiplication reference.]

  Description [The %blast path selects an independent reference. In the
  original path arithmetic identities define the product. Internal proofs
  allow target signals to replace arithmetic bits, and signed corrections
  preserve unresolved differences. All output cones can be shared when
  internally certified. Subsequent CEC checks the remaining differences.
  A separate integer simulation screens every returned reference.]

***********************************************************************/
static Gia_Man_t * Acec_ManMulMatchInt( Gia_Man_t * pGia, int fSimple, int fVerbose, int fBlast )
{
    int nIns = pGia ? Gia_ManPiNum(pGia) : 0;
    if ( !nIns || (nIns & 1) || Gia_ManRegNum(pGia) || Gia_ManPoNum(pGia)!=nIns )
    {
        Abc_Print(-1,"&mulmatch: expected a combinational AIG with 2N inputs and 2N outputs (N >= 1).\n");
        return NULL;
    }
    Gia_Man_t * ref = fBlast ? BlastMatch(pGia,nIns/2,fVerbose) : DeriveMultiplier(pGia,fSimple,fVerbose);
    if ( ref && !Acec_MulCheckProduct(ref,nIns/2) )
    {
        Gia_ManStop(ref);
        return NULL;
    }
    return ref;
}

/**Function*************************************************************

  Synopsis    [Derives a reference by reconstructing the arithmetic.]

***********************************************************************/
Gia_Man_t * Acec_ManMulMatch( Gia_Man_t * pGia, int fSimple, int fVerbose )
{
    return Acec_ManMulMatchInt( pGia, fSimple, fVerbose, 0 );
}

/**Function*************************************************************

  Synopsis    [Derives an independent product with Masahiro Fujita's %blast selector.]

***********************************************************************/
Gia_Man_t * Acec_ManMulMatchBlast( Gia_Man_t * pGia, int fVerbose )
{
    return Acec_ManMulMatchInt( pGia, 0, fVerbose, 1 );
}

ABC_NAMESPACE_IMPL_END
