/**CFile****************************************************************

  FileName    [acecMulWeight.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [CEC for arithmetic circuits.]

  Synopsis    [Reconstructs redundant arithmetic at operand boundaries.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: acecMulWeight.cpp,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include <algorithm>
#include <functional>
#include <map>
#include <queue>
#include <set>
#include <unordered_map>
#include <vector>
#include "acecInt.h"
#include "misc/util/utilTruth.h"
#include "sat/bsat/satSolver.h"

ABC_NAMESPACE_IMPL_START

namespace {

// Unsigned arithmetic modulo 2^128, including on 64-bit Windows.
struct Wide
{
    word Lo = 0, Hi = 0;
    Wide operator+( Wide b ) const
    {
        word lo = Lo+b.Lo;
        return {lo,Hi+b.Hi+word(lo<Lo)};
    }
    Wide operator-() const { return {word(0)-Lo,~Hi+word(Lo==0)}; }
    bool Bit( int k ) const { return k < 64 ? (Lo>>k)&1 : (Hi>>(k-64))&1; }
    word Shift( int k ) const
    {
        return k == 0 ? Lo : k < 64 ? (Lo>>k)|(Hi<<(64-k)) : Hi>>(k-64);
    }
    static Wide Place( word x, int k )
    {
        if ( !k ) return {x,0};
        return k < 64 ? Wide{x<<k,x>>(64-k)} : Wide{0,x<<(k-64)};
    }
    static Wide Product( word x, word y )
    {
        word a = (unsigned)x, b = x>>32, c = (unsigned)y, d = y>>32;
        return Wide{a*c,b*d}+Place(a*d,32)+Place(b*c,32);
    }
};

typedef std::vector<int> Ints;
typedef std::vector<word> Words;
typedef std::vector<Ints> Columns;

struct Signal { int Id; Wide Weight; };
typedef std::vector<Signal> Boundary;

/**Function*************************************************************

  Synopsis    [Returns a mask for the low bits of a simulation word.]

***********************************************************************/
word LowBits( int n ) { return n == 64 ? ~(word)0 : (word(1)<<n)-1; }
/**Function*************************************************************

  Synopsis    [Finds the lowest set bit of a word.]

***********************************************************************/
int FirstBit( word w ) { return Abc_TtFindFirstBit(&w,6); }

/**Function*************************************************************

  Synopsis    [Solves linear congruences for the weights of boundary bits.]

  Description [Pivot on odd entries, which are invertible modulo a power
  of two. If all remaining coefficients are even, divide the equations
  by two. A failed fit only rejects a proposed arithmetic decomposition.]

***********************************************************************/
bool Weights( std::vector<Words> & a, int bits, Words & solution )
{
    int rows = (int)a.size(), cols = (int)a[0].size()-1;
    Ints order(cols), precision;
    for ( int j = 0; j < cols; j++ ) order[j] = j;
    int i = 0, power = bits;
    word mask = LowBits(power);
    while ( i < cols && i < rows && power )
    {
        int r = i, c = i;
        for ( ; r < rows; r++ )
        {
            for ( c = i; c < cols && !(a[r][c]&1); c++ ) {}
            if ( c < cols ) break;
        }
        if ( r == rows )
        {
            for ( r = i; r < rows; r++ )
            {
                if ( a[r][cols]&1 ) return false;
                for ( c = i; c <= cols; c++ ) a[r][c] = (a[r][c]&mask)>>1;
            }
            power--; mask >>= 1;
            continue;
        }
        if ( r != i ) a[i].swap(a[r]);
        if ( c != i )
        {
            for ( auto & row : a ) std::swap(row[c],row[i]);
            std::swap(order[i],order[c]);
        }
        word x = a[i][i], inv = 1;
        for ( int k = 1; k < power; k *= 2 ) inv *= 2-x*inv;
        for ( int j = i; j <= cols; j++ ) a[i][j] = (a[i][j]*inv)&mask;
        for ( r = i+1; r < rows; r++ )
        {
            word q = a[r][i];
            if ( !q ) continue;
            for ( int j = i+1; j <= cols; j++ ) a[r][j] -= q*a[i][j];
        }
        precision.push_back(power);
        i++;
    }
    for ( int r = i; r < rows; r++ ) if ( a[r][cols]&mask ) return false;
    solution.assign(cols,0);
    while ( i-- )
    {
        word x = a[i][cols];
        for ( int j = i+1; j < cols; j++ ) x -= a[i][j]*solution[order[j]];
        solution[order[i]] = x&LowBits(precision[i]);
    }
    return true;
}

struct Block
{
    int Lo, Hi;
    Boundary Terms;
};

struct Key
{
    word A, B;
    bool operator==( Key other ) const { return A==other.A && B==other.B; }
};
struct KeyHash
{
    size_t operator()( Key k ) const
    {
        return (size_t)(k.A*ABC_CONST(0x9e3779b97f4a7c15) ^ (k.B>>19) ^ (k.B<<31));
    }
};
struct Anchor { int At, Bias; Ints Lits; };

/**Function*************************************************************

  Synopsis    [Checks a small weighted identity on the original gate cones.]

  Description [Multilinear monomials have idempotent Boolean variables.
  Eliminating one gate uses its exact integer truth polynomial. Congruence
  modulo 2^K suffices for a K-bit residual. A resource limit retains the
  residual in the trusted circuit.]

***********************************************************************/
class Polynomial
{
    struct Gate { int Id[3]={}, Coeff[8]={}, Count=0, Level=0; };
    std::vector<Gate> Gates;
    struct Rule { int Id[4]={}, Coeff[4]={}, Constant=0, Count=0; bool Half=false; };
    std::vector<Rule> Rules;
    Ints RuleLevel;
    void UpdateLevels( int first )
    {
        for ( int i=std::max(1,first); i<(int)Gates.size(); i++ )
        {
            for ( int j=0; j<Gates[i].Count; j++ )
                RuleLevel[i]=std::max(RuleLevel[i],1+RuleLevel[Gates[i].Id[j]]);
            for ( int j=0; j<Rules[i].Count; j++ )
                RuleLevel[i]=std::max(RuleLevel[i],1+RuleLevel[Rules[i].Id[j]]);
        }
    }
    struct Hash
    {
        size_t operator()( const Ints & mon ) const
        {
            size_t h=0;
            for ( int v : mon ) h=h*1000003u+(unsigned)v;
            return h;
        }
    };
public:
    void Start( Gia_Man_t * p )
    {
        int first=(int)Gates.size();
        Gates.resize(Gia_ManObjNum(p)); Rules.resize(Gates.size()); RuleLevel.resize(Gates.size());
        for ( int id=std::max(1,first); id<(int)Gates.size(); id++ )
        {
            Gia_Obj_t * obj=Gia_ManObj(p,id);
            if ( !Gia_ObjIsAnd(obj) ) continue;
            Gate & gate=Gates[id];
            int lit[3]={Gia_ObjFaninLit0(obj,id),Gia_ObjFaninLit1(obj,id),0};
            bool mux=Gia_ObjIsMuxType(obj);
            if ( mux )
            {
                // The two product terms of a recognized AIG multiplexer are
                // mutually exclusive. Its root equals one minus their sum.
                Rule & r=Rules[id];
                r.Count=2; r.Id[0]=lit[0]>>1; r.Id[1]=lit[1]>>1;
                r.Constant=1; r.Coeff[0]=r.Coeff[1]=-1;
                lit[2]=Gia_ObjRecognizeMuxLits(p,obj,&lit[0],&lit[1]);
            }
            gate.Count=mux ? 3 : 2;
            int top=1<<gate.Count;
            for ( int j=0; j<gate.Count; j++ )
            {
                gate.Id[j]=lit[j]>>1;
                gate.Level=std::max(gate.Level,1+Gates[gate.Id[j]].Level);
            }
            for ( int k=0; k<top; k++ )
            {
                int a=(k^lit[0])&1, b=((k>>1)^lit[1])&1;
                gate.Coeff[k]=mux ? ((((k>>2)^lit[2])&1) ? a : b) : a&b;
            }
            for ( int j=0; j<gate.Count; j++ )
                for ( int k=0; k<top; k++ )
                    if ( k&(1<<j) ) gate.Coeff[k]-=gate.Coeff[k^(1<<j)];
        }
        UpdateLevels(first);
    }
    void Cells( Gia_Man_t * graph )
    {
        Vec_Int_t * cells=Ree_ManComputeCuts(graph,NULL,0);
        ABC_FREE(graph->pRefs);
        for ( int i=0; i<Vec_IntSize(cells); i+=6 )
        {
            int * c=Vec_IntEntryP(cells,i);
            int n=c[2] ? 3 : 2, table[]={0xaa,0xcc,0xf0};
            std::map<int,int> values;
            for ( int j=0; j<n; j++ ) values[c[j]]=table[j];
            int work=0;
            std::function<int(int)> truth=[&](int id)
            {
                auto it=values.find(id);
                if ( it!=values.end() ) return it->second;
                if ( !id ) return 0;
                Gia_Obj_t * o=Gia_ManObj(graph,id);
                if ( ++work>100 || !Gia_ObjIsAnd(o) ) return -1;
                int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
                int x=truth(a>>1), y=truth(b>>1);
                if ( x<0 || y<0 ) return -1;
                int v=(x^(-(a&1)&255)) & (y^(-(b&1)&255));
                values[id]=v;
                return v;
            };
            int sum=truth(c[3]), carry=truth(c[4]);
            if ( sum<0 || carry<0 ) continue;
            for ( int signs=0; signs<(1<<(n+2)); signs++ )
            {
                int j=0;
                for ( ; j<(1<<n); j++ )
                {
                    int value=0;
                    for ( int k=0; k<n; k++ ) value+=((j^signs)>>k)&1;
                    int s=((sum>>j)^(signs>>n))&1, h=((carry>>j)^(signs>>(n+1)))&1;
                    if ( value!=s+2*h ) break;
                }
                if ( j<(1<<n) ) continue;
                // Orient the integer identity towards the earlier sibling
                // in the AIG. For the carry form the eliminated coefficient
                // must be even before it is divided by two.
                bool divide=c[4]>c[3];
                int root=divide ? c[4] : c[3], other=divide ? c[3] : c[4];
                if ( other==root || root<=c[n-1] ) break;
                Rule rule;
                rule.Count=n+1; rule.Half=divide;
                int targetPhase=(signs>>(n+int(divide)))&1;
                int flip=targetPhase ? -1 : 1;
                rule.Constant=targetPhase ? (divide ? 2 : 1) : 0;
                for ( int k=0; k<=n; k++ )
                {
                    int coeff=k<n ? 1 : (divide ? -1 : -2);
                    int phase=k<n ? ((signs>>k)&1) : ((signs>>(n+int(!divide)))&1);
                    rule.Id[k]=k<n ? c[k] : other;
                    rule.Coeff[k]=flip*coeff*(phase ? -1 : 1);
                    rule.Constant+=flip*coeff*phase;
                }
                Rules[root]=rule;
                break;
            }
        }
        Vec_IntFree(cells);
        UpdateLevels(0);
    }
    bool Zero( const std::vector<std::pair<int,word>> & linear, int bits, int scale, bool cells=false,
               const std::vector<char> * boundary=NULL ) const
    {
        typedef std::unordered_map<Ints,word,Hash> Terms;
        std::unordered_map<int,Terms> buckets;
        std::priority_queue<std::pair<int,int>> queue;
        word mask=LowBits(bits);
        int count=0, work=0;
        auto terminal=[&](int id) { return boundary && id<(int)boundary->size() && (*boundary)[id]; };
        auto level=[&](int id) { return terminal(id) ? 0 : cells ? RuleLevel[id] : Gates[id].Level; };
        auto add=[&](const Ints & mon, word z)
        {
            z&=mask;
            if ( !z ) return;
            int root=0;
            for ( int j : mon )
                if ( level(j)>level(root) || (level(j)==level(root) && j>root) ) root=j;
            auto it=buckets.find(root);
            if ( it==buckets.end() )
            {
                it=buckets.emplace(root,Terms()).first;
                if ( Gates[root].Count && !terminal(root) ) queue.emplace(level(root),root);
            }
            Terms & terms=it->second;
            auto entry=terms.emplace(mon,z);
            if ( entry.second ) count++;
            else
            {
                word & old=entry.first->second;
                old=(old+z)&mask;
                if ( !old ) { terms.erase(entry.first); count--; }
            }
            work++;
        };
        for ( auto t : linear )
        {
            if ( t.first&1 ) { add({},t.second); t.second=word(0)-t.second; }
            if ( t.first>>1 ) add(Ints(1,t.first>>1),t.second);
        }
        while ( !queue.empty() )
        {
            int id=queue.top().second; queue.pop();
            Terms terms=std::move(buckets[id]);
            buckets.erase(id); count-=(int)terms.size();
            const Gate & g=Gates[id];
            for ( const auto & t : terms )
            {
                Ints rest=t.first;
                rest.erase(std::lower_bound(rest.begin(),rest.end(),id));
                const Rule & rule=Rules[id];
                if ( cells && rule.Count && (!rule.Half || !(t.second&1)) )
                {
                    word coeff=rule.Half ? t.second/2 : t.second;
                    add(rest,coeff*word(rule.Constant));
                    for ( int j=0; j<rule.Count; j++ )
                    {
                        Ints mon=rest;
                        int v=rule.Id[j];
                        auto it=std::lower_bound(mon.begin(),mon.end(),v);
                        if ( it==mon.end() || *it!=v ) mon.insert(it,v);
                        add(mon,coeff*word(rule.Coeff[j]));
                    }
                    continue;
                }
                for ( int k=0; k<(1<<g.Count); k++ )
                {
                    if ( !g.Coeff[k] ) continue;
                    Ints mon=rest;
                    for ( int j=0; j<g.Count; j++ )
                        if ( k&(1<<j) )
                        {
                            int v=g.Id[j];
                            if ( !v ) { mon.clear(); break; }
                            auto it=std::lower_bound(mon.begin(),mon.end(),v);
                            if ( it==mon.end() || *it!=v ) mon.insert(it,v);
                        }
                    if ( k && mon.empty() ) continue;
                    if ( mon.size()>(size_t)(scale>1 ? 18 : 14) ) return false;
                    add(mon,t.second*(word)g.Coeff[k]);
                }
            }
            if ( count>1200*scale || work>24000*scale ) return false;
        }
        return count==0;
    }
};

/**Function*************************************************************

  Synopsis    [Checks a weighted row identity by eliminating operand bits.]

  Description [Fix the few digit bits of a row group. A term whose lowest
  multiplicand input is i depends on a short interval starting at i.
  Accumulate these terms in a truth table. Before advancing to i+1 the
  two cofactors at i must agree, since every remaining term is independent
  of i. The final constant must be zero for every digit assignment.]

***********************************************************************/
class RowProof
{
    struct Gate { int A, B, Input; };
    struct Factor
    {
        int Span=0;
        std::vector<Gate> Gates;
        Boundary Terms;
    };
    Gia_Man_t * Graph = NULL;
    Ints Inputs;
    Words ADeps, BDeps;
    int N = 0;

    static word Variable( int bit, int chunk )
    {
        static const word truth[]={
            ABC_CONST(0xaaaaaaaaaaaaaaaa),ABC_CONST(0xcccccccccccccccc),
            ABC_CONST(0xf0f0f0f0f0f0f0f0),ABC_CONST(0xff00ff00ff00ff00),
            ABC_CONST(0xffff0000ffff0000),ABC_CONST(0xffffffff00000000)
        };
        return bit<6 ? truth[bit] : 0-word((chunk>>(bit-6))&1);
    }
public:
    void Start( Gia_Man_t * graph, int n, int axis )
    {
        Graph=graph; N=n;
        int size=Gia_ManObjNum(Graph), id;
        ADeps.resize(size); BDeps.resize(size); Inputs.assign(size,-1);
        Gia_Obj_t * obj;
        Gia_ManForEachCi(Graph,obj,id)
        {
            int pi=Gia_ObjId(Graph,obj), k=id%N;
            bool digit=id/N!=axis;
            (digit ? BDeps : ADeps)[pi]=word(1)<<k;
            Inputs[pi]=(digit ? N : 0)+k;
        }
        Gia_ManForEachAnd(Graph,obj,id)
        {
            int a=Gia_ObjFaninId0(obj,id), b=Gia_ObjFaninId1(obj,id);
            ADeps[id]=ADeps[a]|ADeps[b]; BDeps[id]=BDeps[a]|BDeps[b];
        }
    }
    bool Prove( const Boundary & from, const Boundary & to )
    {
        std::map<int,Wide> weights;
        Wide bias;
        auto collect=[&](const Boundary & terms, bool negative)
        {
            for ( const Signal & s : terms )
            {
                Wide w=negative ? -s.Weight : s.Weight;
                if ( s.Id&1 ) { bias=bias+w; w=-w; }
                if ( s.Id>>1 ) weights[s.Id>>1]=weights[s.Id>>1]+w;
            }
        };
        collect(from,false); collect(to,true);
        std::vector<Factor> factors(N+1);
        word digits=0;
        for ( const auto & term : weights )
        {
            Wide w=term.second;
            if ( !w.Lo && !w.Hi ) continue;
            int id=term.first;
            word a=ADeps[id];
            int first=a ? FirstBit(a) : N;
            int span=a ? Abc_TtFindLastBit(&a,6)-first+1 : 0;
            if ( span>12 ) return false;
            auto & f=factors[first];
            f.Span=std::max(f.Span,span); f.Terms.push_back({id,w});
            digits|=BDeps[id];
        }
        if ( Abc_TtCountOnes(digits)>9 ) return false;
        Ints which(N), local(ADeps.size(),-1);
        int nDigits=0, maxSpan=0, maxGates=0;
        for ( int k=0; k<N; k++ ) if ( (digits>>k)&1 ) which[k]=nDigits++;
        for ( int i=0; i<=N; i++ )
        {
            Factor & f=factors[i];
            Ints visited;
            std::function<int(int)> copy=[&](int id)
            {
                if ( local[id]>=0 ) return local[id];
                Gate g={0,0,-1};
                if ( id && Inputs[id]>=0 )
                {
                    int pi=Inputs[id];
                    g.Input=pi<N ? pi-i : N+which[pi-N];
                }
                else if ( id )
                {
                    Gia_Obj_t * o=Gia_ManObj(Graph,id);
                    int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
                    g.A=2*copy(a>>1)+(a&1); g.B=2*copy(b>>1)+(b&1);
                    g.Input=-2;
                }
                local[id]=(int)f.Gates.size();
                f.Gates.push_back(g); visited.push_back(id);
                return local[id];
            };
            for ( Signal & t : f.Terms ) t.Id=copy(t.Id);
            for ( int id : visited ) local[id]=-1;
            maxSpan=std::max(maxSpan,f.Span); maxGates=std::max(maxGates,(int)f.Gates.size());
        }
        std::vector<Wide> prev(1<<maxSpan), table(prev.size());
        Words sim(maxGates);
        Wide mask={LowBits(std::min(64,2*N)),2*N>64 ? LowBits(2*N-64) : 0};
        auto same=[&](Wide x,Wide y) { return !(((x.Lo^y.Lo)&mask.Lo)|((x.Hi^y.Hi)&mask.Hi)); };
        for ( int b=0; b<(1<<nDigits); b++ )
        {
            int size=1;
            prev[0]=bias;
            for ( int i=0; i<=N; i++ )
            {
                Factor & f=factors[i];
                int limit=std::max(size,1<<f.Span);
                for ( int z=0; z<limit; z++ ) table[z]=prev[z&(size-1)];
                for ( int off=0; off<limit; off+=64 )
                {
                    for ( int k=0; k<(int)f.Gates.size(); k++ )
                    {
                        Gate g=f.Gates[k];
                        if ( g.Input>=N ) sim[k]=0-word((b>>(g.Input-N))&1);
                        else if ( g.Input>=0 ) sim[k]=Variable(g.Input,off/64);
                        else if ( g.Input==-1 ) sim[k]=0;
                        else sim[k]=(sim[g.A>>1]^(0-word(g.A&1))) & (sim[g.B>>1]^(0-word(g.B&1)));
                    }
                    for ( const Signal & term : f.Terms )
                    {
                        word hits=sim[term.Id]&LowBits(std::min(64,limit-off));
                        while ( hits )
                        {
                            int j=off+FirstBit(hits);
                            table[j]=table[j]+term.Weight;
                            hits &= hits-1;
                        }
                    }
                }
                if ( limit==1 ) { prev[0]=table[0]; continue; }
                size=limit/2;
                for ( int z=0; z<size; z++ )
                {
                    if ( !same(table[2*z],table[2*z+1]) ) return false;
                    prev[z]=table[2*z];
                }
            }
            if ( !same(prev[0],Wide()) ) return false;
        }
        return true;
    }
};

/**Function*************************************************************

  Synopsis    [Fits and certifies weighted row boundaries and retains their exact residuals.]

***********************************************************************/
class Matcher
{
    Gia_Man_t * Target;
    int N, W, Axis, Step, Rows, Patterns, Packs;
    Words Supports, Escapes, Values, A, B;
    Ints Outputs, Copied;
    std::vector<Ints> Split, Evidence;
    std::vector<Ints> Forward;
    Columns Raw;
    std::vector<Boundary> Booth;
    Words GraphValues;
    enum { VoteWords = 16 };
    Gia_Man_t * Graph = NULL;
    std::map<int,Wide> Residuals;
    std::map<int,Wide> BitResiduals;
    Ints Changed;
    Wide Constant, BitConstant;
    int Windows = 0, Checks = 0;
    Polynomial Poly;
    RowProof RowCheck;
    std::vector<char> ChildCut;
    abctime CheckTime=0;
    int VerifiedGroups=0, MatchedGroups=0, MissingGroups=0, AdderBits=0, SynthCarries=0;
    abctime SynthesisTime=0;
    typedef std::pair<word,word> Pattern;
    const std::vector<Pattern> & Training;
    std::vector<Pattern> Found;
    Boundary RootTerms;
    word Seed = ABC_CONST(0x5be0cd19137e2179);

    word Random()
    {
        Seed ^= Seed>>12; Seed ^= Seed<<25; Seed ^= Seed>>27;
        return Seed*ABC_CONST(0x2545f4914f6cdd1d);
    }
    word BitRange( int l, int h ) const { return LowBits(h-l+1)<<l; }
    word Scope( int l, int h ) const
    {
        return BitRange(Step==2 ? std::max(0,2*l-1) : l,Step*(h+1)-1);
    }
    Wide Contribution( word a, word b, int l, int h ) const
    {
        int low=Step*l, high=Step*(h+1)-1;
        word x=(b>>low)&LowBits(high-low+1);
        if ( Step==2 && low ) x+=(b>>(low-1))&1;
        Wide value=Wide::Product(a,x);
        if ( Step==2 && high+1<N && (b>>high&1) )
            value=value+(-Wide::Place(a,high-low+1));
        return value;
    }
    word & Sim( int id, int w ) { return Values[(size_t)id*Packs+w]; }
    word Sim( int id, int w ) const { return Values[(size_t)id*Packs+w]; }
    word SimLit( int lit, int w ) const { return Sim(lit>>1,w)^(lit&1 ? ~(word)0 : 0); }
    int CopyLit( int lit ) const { return Copied[lit>>1]^(lit&1); }

    void Fanins( int id, int * args, int & count, int & type ) const
    {
        Gia_Obj_t * obj = Gia_ManObj(Target,id);
        args[0] = Gia_ObjFaninLit0(obj,id); args[1] = Gia_ObjFaninLit1(obj,id); args[2] = 0;
        count = 2; type = Gia_ObjIsXor(obj) ? 1 : 0;
        if ( Gia_ObjIsMux(Target,obj) ) { args[2] = Gia_ObjFaninLit2(Target,id); count = 3; type = 2; }
    }
    bool Tree()
    {
        int size = Gia_ManObjNum(Target), base = Axis ? 0 : N;
        Supports.assign(size,0); Escapes.assign(size,0);
        for ( int j = 0; j < N; j++ ) Supports[Gia_ManCiIdToId(Target,base+j)] = word(1)<<j;
        Gia_Obj_t * obj; int i;
        Gia_ManForEachAnd(Target,obj,i)
        {
            int args[3], count, type;
            Fanins(i,args,count,type);
            for ( int j = 0; j < count; j++ ) Supports[i] |= Supports[args[j]>>1];
            for ( int j = 0; j < count; j++ ) Escapes[args[j]>>1] |= Supports[i];
        }
        Outputs.clear();
        Gia_ManForEachCo(Target,obj,i) Outputs.push_back(Gia_ObjFaninLit0p(Target,obj));
        Evidence.assign(Rows,Ints(Rows)); Split.assign(Rows,Ints(Rows));
        for ( int id = 1; id < size; id++ )
        {
            word s = Supports[id];
            if ( !s || !(Escapes[id]&~s) ) continue;
            int l = FirstBit(s), h = Abc_TtFindLastBit(&s,6);
            if ( Step==2 && ((l && !(l&1)) || !(h&1)) ) continue;
            int a=Step==2 ? (l+1)/2 : l, b=h/Step;
            if ( a<=b && s==Scope(a,b) ) Evidence[a][b]+=2;
        }
        std::vector<Ints> score(Rows,Ints(Rows));
        for ( int len = 2; len <= Rows; len++ )
            for ( int l = 0, h = len-1; h < Rows; l++,h++ )
            {
                int v = -1, pick = l;
                for ( int j = l; j < h; j++ )
                {
                    int s = score[l][j]+score[j+1][h];
                    if ( s > v || (s==v && Abc_AbsInt(2*j+1-l-h)<Abc_AbsInt(2*pick+1-l-h)) )
                        v=s,pick=j;
                }
                Split[l][h] = pick;
                score[l][h] = v+(Evidence[l][h]>N/2 ? std::min(Evidence[l][h],4*N) : 0);
            }
        int cut = Split[0][Rows-1];
        return cut>=Rows/5 && Rows-1-cut>=Rows/5 && Evidence[0][cut]>N &&
               Evidence[cut+1][Rows-1]>(Step==2 ? N/8 : N);
    }
    void Simulate()
    {
        Values.assign((size_t)Gia_ManObjNum(Target)*Packs,0);
        word mask = LowBits(N);
        for ( int j = 0; j < 64*Packs; j++ )
        {
            word x = Random(), y = Random(), z = Random();
            if ( j < Patterns/2 )
            {
                switch ( j&7 )
                {
                case 0: x = ~(word(1)<<((j/8)%N)); y = ~(word)0; break;
                case 1: x = ~(word)0; y |= z; break;
                case 2: x |= z; y |= Random(); break;
                case 3: x = LowBits(1+(j/8)%N); break;
                case 4: x |= z|Random(); y |= Random(); break;
                case 5: x &= z; y = ~z; break;
                case 6: x = ~(word(1)<<((j/8)%N)); break;
                default: break;
                }
            }
            if ( j<256 )
            {
                int k=(j/4)%N;
                word single=word(1)<<k;
                word typical[]={0,1,3,mask,mask-1,mask/3,2*(mask/3),word(1)<<(N-1)};
                if ( j<64 ) { x=typical[j%8]; y=typical[j/8]; }
                else
                {
                    word v=(j&2) ? mask^single : LowBits(k+1);
                    if ( j&1 ) { x=v; y=typical[(j/8)%8]; }
                    else { y=v; x=typical[(j/8)%8]; }
                }
            }
            if ( j>=Patterns && j<Patterns+64*N )
            {
                int t=j-Patterns, k=t/64;
                word single=word(1)<<k;
                word v[]={single,mask^single,single-1,mask^(single-1)};
                word mix[]={0,1,2,3,mask,mask-1,mask/3,2*(mask/3)};
                x=v[(t/8)%4]; y=mix[t%8];
                if ( (t/32)&1 ) std::swap(x,y);
            }
            else if ( j>=Patterns+64*N )
            {
                for ( int k=0; k<(j%6); k++ ) { x&=Random(); y&=Random(); }
                if ( j&8 ) x=~x;
                if ( j&16 ) y=~y;
            }
            if ( !Training.empty() && j>=512 && j<896 )
            {
                int slot=j-512;
                const Pattern & pat=Training[slot%Training.size()];
                x=pat.first; y=pat.second;
                if ( slot>=int(Training.size()) )
                {
                    if ( (slot/Training.size())&1 ) x^=word(1)<<(Random()%N);
                    else y^=word(1)<<(Random()%N);
                }
            }
            x &= mask; y &= mask; A.push_back(x); B.push_back(y);
            for ( int k = 0; k < W; k++ )
            {
                word val = ((k<N)^Axis) ? x : y;
                if ( (val>>(k%N))&1 ) Sim(Gia_ManCiIdToId(Target,k),j/64) |= word(1)<<(j%64);
            }
        }
        Gia_Obj_t * obj; int id;
        Gia_ManForEachAnd(Target,obj,id)
        {
            int args[3], cnt, type;
            Fanins(id,args,cnt,type);
            for ( int w = 0; w < Packs; w++ )
            {
                word a = SimLit(args[0],w), b = SimLit(args[1],w);
                if ( type==2 ) { word c=SimLit(args[2],w); Sim(id,w)=(c&b)|(~c&a); }
                else Sim(id,w) = type ? a^b : a&b;
            }
        }
    }
    bool Fit( Block & b, bool expand )
    {
        word scope = Scope(b.Lo,b.Hi);
        Ints ids(1,0);
        for ( int j = 1; j < Gia_ManObjNum(Target); j++ )
            if ( Supports[j] && !(Supports[j]&~scope) && (Escapes[j]&~scope) ) ids.push_back(j);
        for ( int lit : Outputs )
        {
            int j = lit>>1;
            if ( Supports[j] && !(Supports[j]&~scope) && !(Escapes[j]&~scope) &&
                 std::find(ids.begin(),ids.end(),j)==ids.end() ) ids.push_back(j);
        }
        if ( Step==2 )
            for ( int j=std::max(0,2*b.Lo-1); j<=2*b.Hi+1; j++ )
            {
                int id=Gia_ManCiIdToId(Target,(Axis?0:N)+j);
                if ( std::find(ids.begin(),ids.end(),id)==ids.end() ) ids.push_back(id);
            }
        if ( expand )
        {
            Ints extra;
            for ( int id : ids )
            {
                if ( !Gia_ObjIsAnd(Gia_ManObj(Target,id)) ) continue;
                int args[3], count, type;
                Fanins(id,args,count,type);
                for ( int j=0; j<count; j++ )
                    if ( Supports[args[j]>>1] ) extra.push_back(args[j]>>1);
            }
            std::sort(extra.begin(),extra.end());
            extra.erase(std::unique(extra.begin(),extra.end()),extra.end());
            for ( int id : extra )
                if ( std::find(ids.begin(),ids.end(),id)==ids.end() ) ids.push_back(id);
        }
        int cols=(int)ids.size();
        if ( cols<2 || Patterns<cols+16 ) return false;
        int offset=Step*b.Lo, precision=W-offset;
        std::vector<Wide> weights(cols);
        Ints samples(Patterns);
        for ( int i=0; i<Patterns; i++ ) samples[i]=i;
        for ( int round=0; ; round++ )
        {
            int rows=(int)samples.size();
            std::vector<Wide> residual(rows);
            std::vector<Words> original(rows,Words(cols+1));
            for ( int i=0; i<rows; i++ )
            {
                int s=samples[i];
                residual[i]=Contribution(A[s],B[s],b.Lo,b.Hi);
                original[i][0]=1;
                for ( int j=1; j<cols; j++ ) original[i][j]=(Sim(ids[j],s/64)>>(s%64))&1;
            }
            std::fill(weights.begin(),weights.end(),Wide());
            for ( int part=0; part<precision; part+=32 )
            {
                int bits=std::min(32,precision-part), look=std::min(64,precision-part);
                auto matrix=original;
                for ( int i=0; i<rows; i++ ) matrix[i][cols]=residual[i].Shift(part)&LowBits(look);
                Words answer;
                if ( !Weights(matrix,look,answer) ) return false;
                for ( int j=0; j<cols; j++ )
                {
                    answer[j]&=LowBits(bits);
                    if ( !answer[j] ) continue;
                    Wide v=Wide::Place(answer[j],part);
                    weights[j]=weights[j]+v;
                    for ( int i=0; i<rows; i++ ) if ( original[i][j] ) residual[i]=residual[i]+(-v);
                }
                for ( const Wide & x : residual ) if ( x.Shift(part)&LowBits(bits) ) return false;
            }
            // Rare sign and compensation bits can be indistinguishable on a
            // full-rank training sample. Add distinguishing operand pairs.
            for ( int s=Patterns; s<64*Packs && (int)samples.size()<rows+40; s++ )
            {
                Wide sum=weights[0];
                for ( int j=1; j<cols; j++ )
                    if ( (Sim(ids[j],s/64)>>(s%64))&1 ) sum=sum+weights[j];
                Wide diff=sum+(-Contribution(A[s],B[s],b.Lo,b.Hi));
                if ( (diff.Lo&LowBits(std::min(64,precision))) ||
                     (precision>64 && (diff.Hi&LowBits(precision-64))) ) samples.push_back(s);
            }
            if ( (int)samples.size()==rows ) break;
            if ( round==2 ) return false;
        }
        for ( int j=0; j<cols; j++ )
        {
            Wide v=weights[j];
            if ( !v.Lo && !v.Hi ) continue;
            Wide w=Wide::Place(v.Lo,offset);
            w.Hi |= v.Hi<<offset;
            b.Terms.push_back({ids[j],w});
        }
        return true;
    }
    void CreateGraph()
    {
        char name[]="mulmatch";
        Graph=Gia_ManStart(Gia_ManObjNum(Target));
        Graph->pName=Abc_UtilStrsav(name);
        Gia_ManHashStart(Graph);
        Copied.resize(Gia_ManObjNum(Target));
        Gia_Obj_t * obj; int i;
        Gia_ManForEachCi(Target,obj,i) Copied[Gia_ObjId(Target,obj)]=Gia_ManAppendCi(Graph);
        Gia_ManForEachAnd(Target,obj,i)
        {
            int a[3], count, type;
            Fanins(i,a,count,type);
            int x=CopyLit(a[0]), y=CopyLit(a[1]);
            Copied[i]=type==2 ? Gia_ManHashMux(Graph,CopyLit(a[2]),y,x) :
                      type ? Gia_ManHashXor(Graph,x,y) : Gia_ManHashAnd(Graph,x,y);
        }
        Forward.resize(Gia_ManObjNum(Graph));
        Gia_ManForEachAnd(Graph,obj,i)
        {
            Forward[Gia_ObjFaninId0(obj,i)].push_back(i);
            Forward[Gia_ObjFaninId1(obj,i)].push_back(i);
        }
        Raw.resize(N,Ints(N));
        for ( int i=0; i<N; i++ )
            for ( int j=0; j<N; j++ )
                Raw[j][i]=Gia_ManHashAnd(Graph,Copied[Gia_ManCiIdToId(Target,(Axis?N:0)+i)],
                                              Copied[Gia_ManCiIdToId(Target,(Axis?0:N)+j)]);
        if ( Step==2 )
        {
            Booth.resize(Rows);
            auto pi=[&](int group,int k)
            {
                return k<0 || k>=N ? 0 : Copied[Gia_ManCiIdToId(Target,group*N+k)];
            };
            for ( int j=0; j<Rows; j++ )
            {
                int k=2*j, prev=pi(1-Axis,k-1), low=pi(1-Axis,k), neg=pi(1-Axis,k+1);
                int one=Gia_ManHashXor(Graph,prev,low);
                int two=Gia_ManHashAnd(Graph,one^1,Gia_ManHashXor(Graph,low,neg));
                for ( int i=0; i<=N && k+i<W; i++ )
                {
                    int a=Gia_ManHashAnd(Graph,one,pi(Axis,i));
                    int b=Gia_ManHashAnd(Graph,two,pi(Axis,i-1));
                    int bit=Gia_ManHashXor(Graph,Gia_ManHashOr(Graph,a,b),neg);
                    Booth[j].push_back({bit,Wide::Place(1,k+i)});
                }
                Booth[j].push_back({neg,Wide::Place(1,k)});
                if ( k+N+1<W ) Booth[j].push_back({neg,-Wide::Place(1,k+N+1)});
                if ( j+1==Rows )
                    for ( int i=0; i<N; i++ ) Booth[j].push_back({Raw[N-1][i],Wide::Place(1,N+i)});
            }
        }
        GraphValues.resize((size_t)Gia_ManObjNum(Graph)*Packs);
        Gia_ManForEachCi(Target,obj,i)
        {
            int id=Gia_ObjId(Target,obj), g=Copied[id]>>1;
            static const int packs[VoteWords]={9,13,0,1,2,3,5,7,4,6,8,10,11,12,14,15};
            for ( int w=0; w<Packs; w++ ) GraphValues[(size_t)g*Packs+w]=Sim(id,w<VoteWords ? packs[w] : w);
        }
        Gia_ManForEachAnd(Graph,obj,i)
            for ( int w=0; w<Packs; w++ )
                GraphValues[(size_t)i*Packs+w]=Vote(Gia_ObjFaninLit0(obj,i),w)&Vote(Gia_ObjFaninLit1(obj,i),w);
    }
    word Vote( int lit, int w ) const
    {
        return GraphValues[(size_t)(lit>>1)*Packs+w]^(lit&1 ? ~(word)0 : 0);
    }
    struct Local
    {
        Ints Lits;
        std::unordered_map<Key,Ints,KeyHash> Index;
    };
    Local Candidates( word scope ) const
    {
        Local loc;
        auto put=[&](int lit)
        {
            Key k={Vote(lit,0),Vote(lit,1)};
            Ints & bucket=loc.Index[k];
            for ( int old : bucket )
            {
                int w=2;
                while ( w<VoteWords && Vote(old,w)==Vote(lit,w) ) w++;
                if ( w==VoteWords ) return;
            }
            bucket.push_back(lit);
            loc.Lits.push_back(lit);
        };
        put(0); put(1);
        for ( int i=1; i<Gia_ManObjNum(Target); i++ )
            if ( !(Supports[i]&~scope) && !Gia_ObjIsCo(Gia_ManObj(Target,i)) )
            {
                put(Copied[i]); put(Copied[i]^1);
            }
        return loc;
    }
    bool Carry( const Local & loc, const Ints & values, Anchor & result, int & budget ) const
    {
        auto range=std::minmax_element(values.begin(),values.end());
        int lo=*range.first, span=*range.second-lo;
        if ( span>8 || --budget<0 ) return false;
        result.Bias=lo;
        if ( !span ) return true;
        word classes[9][VoteWords]={};
        for ( int i=0; i<(int)values.size(); i++ ) classes[values[i]-lo][i/64]|=word(1)<<(i%64);
        auto lookup=[&](const word * bits)
        {
            auto it=loc.Index.find({bits[0],bits[1]});
            if ( it==loc.Index.end() ) return -1;
            for ( int lit : it->second )
            {
                int w=2;
                while ( w<VoteWords && bits[w]==Vote(lit,w) ) w++;
                if ( w==VoteWords ) return lit;
            }
            return -1;
        };
        if ( span==1 )
        {
            int v=lookup(classes[1]); if ( v<0 ) return false;
            result.Lits.push_back(v); return true;
        }
        Ints choices;
        for ( int lit : loc.Lits )
        {
            int w=0;
            for ( ; w<VoteWords; w++ )
                if ( (Vote(lit,w)&classes[0][w]) || (~Vote(lit,w)&classes[span][w]) ) break;
            if ( w==VoteWords ) choices.push_back(lit);
        }
        if ( span>3 )
        {
            // A signed-digit boundary can carry several Boolean flags at the
            // same weight. Peel a correlated flag and solve the smaller sum.
            // The residual arithmetic protects every choice made by this fit.
            std::vector<std::pair<int,int>> rank;
            for ( int lit : choices )
            {
                int grade=0;
                for ( int w=0; w<VoteWords; w++ )
                    for ( int k=0; k<=span; k++ )
                        grade+=(2*k-span)*Abc_TtCountOnes(Vote(lit,w)&classes[k][w]);
                rank.emplace_back(grade,lit);
            }
            size_t keep=std::min((size_t)12,rank.size());
            std::partial_sort(rank.begin(),rank.begin()+keep,rank.end(),std::greater<std::pair<int,int>>());
            for ( size_t j=0; j<keep && budget>0; j++ )
            {
                int lit=rank[j].second;
                Ints rest=values;
                for ( int i=0; i<(int)rest.size(); i++ ) rest[i]-=(int)((Vote(lit,i/64)>>(i%64))&1);
                Anchor sub={result.At,0,{}};
                if ( !Carry(loc,rest,sub,budget) ) continue;
                result=std::move(sub); result.Lits.push_back(lit);
                return true;
            }
            return false;
        }
        for ( int a : choices )
        {
            word ones[VoteWords], twos[VoteWords];
            for ( int w=0; w<VoteWords; w++ )
            {
                word q=Vote(a,w);
                ones[w]=span==2 ? classes[1][w] : (classes[1][w]&~q)|(classes[2][w]&q);
                twos[w]=span==2 ? classes[2][w] : (classes[2][w]&~q)|classes[3][w];
            }
            auto pair=[&](int u)
            {
                word req[VoteWords];
                for ( int w=0; w<VoteWords; w++ )
                {
                    req[w]=Vote(u,w)^ones[w];
                    if ( (req[w]&Vote(u,w))!=twos[w] ) return -1;
                }
                return lookup(req);
            };
            if ( span==2 )
            {
                int v=pair(a);
                if ( v>=0 ) { result.Lits={a,v}; return true; }
            }
            else
                for ( int u : choices )
                {
                    int v=pair(u);
                    if ( v>=0 ) { result.Lits={a,u,v}; return true; }
                }
        }
        if ( span==3 )
        {
            word p[VoteWords],q[VoteWords];
            for ( int w=0; w<VoteWords; w++ ) p[w]=classes[1][w]|classes[3][w],q[w]=classes[2][w]|classes[3][w];
            int a=lookup(p),b=lookup(q);
            if ( a>=0 && b>=0 ) { result.Lits={a,b,b}; return true; }
        }
        return false;
    }
    void AddLiteral( Columns & h, Wide & bias, int k, int lit )
    {
        if ( k>=(int)h.size() || !lit ) return;
        if ( lit==1 ) bias=bias+Wide::Place(1,k);
        else h[k].push_back(lit);
    }
    void AddSmall( Columns & h, Wide & bias, int k, int v )
    {
        if ( !v || k>=(int)h.size() ) return;
        Wide x=Wide::Place((word)Abc_AbsInt(v),k);
        bias=bias+(v<0 ? -x : x);
    }
    Ints Add( Columns & columns, Wide bias )
    {
        Ints out;
        auto fa=[&](int a,int b,int c,int & sum,int & carry)
        {
            int p=Gia_ManHashXor(Graph,a,b);
            sum=Gia_ManHashXor(Graph,p,c);
            carry=Gia_ManHashOr(Graph,Gia_ManHashAnd(Graph,a,b),Gia_ManHashAnd(Graph,p,c));
        };
        for ( int k=0; k<(int)columns.size(); k++ )
        {
            Ints & a=columns[k];
            if ( bias.Bit(k) ) a.push_back(1);
            while ( a.size()>=2 )
            {
                int z=a.back(); a.pop_back();
                int y=a.back(); a.pop_back();
                int x=0, s, c;
                if ( !a.empty() ) { x=a.back(); a.pop_back(); }
                fa(x,y,z,s,c);
                a.push_back(s);
                if ( c && k+1<(int)columns.size() ) columns[k+1].push_back(c);
            }
            out.push_back(a.empty()?0:a[0]);
        }
        return out;
    }
    // A cut assignment over-approximates all reachable assignments. Only
    // an UNSAT result permits dropping a residual from the arithmetic sum.
    bool ZeroOnCut( int root, int levels )
    {
        if ( root<2 ) return !root;
        std::map<int,int> depth,vars;
        Ints active={root>>1};
        for ( int d=0; d<levels && !active.empty(); d++ )
        {
            Ints next;
            for ( int i : active )
            {
                if ( (depth.count(i) && depth[i]>=levels-d) || !Gia_ObjIsAnd(Gia_ManObj(Graph,i)) ) continue;
                depth[i]=levels-d;
                if ( depth.size()>450 ) return false;
                Gia_Obj_t * o=Gia_ManObj(Graph,i);
                next.push_back(Gia_ObjFaninId0(o,i)); next.push_back(Gia_ObjFaninId1(o,i));
            }
            active.swap(next);
        }
        sat_solver * sat=sat_solver_new();
        auto var=[&](int id)
        {
            auto it=vars.find(id);
            if ( it!=vars.end() ) return it->second;
            int v=sat_solver_addvar(sat); vars[id]=v;
            if ( !id ) sat_solver_add_const(sat,v,1);
            return v;
        };
        for ( const auto & it : depth )
        {
            int id=it.first; Gia_Obj_t * obj=Gia_ManObj(Graph,id);
            int x=Gia_ObjFaninLit0(obj,id), y=Gia_ObjFaninLit1(obj,id);
            int v=var(id), a=var(x>>1), b=var(y>>1);
            sat_solver_add_and(sat,v,a,b,x&1,y&1,0);
        }
        lit assumption=Abc_Var2Lit(var(root>>1),root&1);
        bool proved=sat_solver_solve(sat,&assumption,&assumption+1,70,12000,0,0)==l_False;
        sat_solver_delete(sat);
        return proved;
    }
    sat_solver * Reach=NULL;
    Ints ReachVars;
    std::set<int> ReachableErrors;
    void SaveModel()
    {
        if ( Found.size()>=96 ) return;
        word inputs[2]={};
        for ( int i=0; i<W; i++ )
        {
            int id=Gia_ManCiIdToId(Graph,i);
            int v=id<(int)ReachVars.size() ? ReachVars[id] : -1;
            bool value=v>=0 ? sat_solver_var_value(Reach,v)!=0 : (Random()&1)!=0;
            if ( value ) inputs[(i/N)^Axis]|=word(1)<<(i%N);
        }
        Pattern p(inputs[0],inputs[1]);
        if ( std::find(Found.begin(),Found.end(),p)==Found.end() &&
             std::find(Training.begin(),Training.end(),p)==Training.end() ) Found.push_back(p);
    }
    int ReachVariable( int target )
    {
        if ( !Reach ) Reach=sat_solver_new();
        ReachVars.resize(Gia_ManObjNum(Graph),-1);
        Ints stack={target};
        while ( !stack.empty() )
        {
            int id=stack.back();
            if ( ReachVars[id]>=0 ) { stack.pop_back(); continue; }
            Gia_Obj_t * o=Gia_ManObj(Graph,id);
            if ( Gia_ObjIsAnd(o) )
            {
                int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
                if ( ReachVars[a>>1]<0 ) { stack.push_back(a>>1); continue; }
                if ( ReachVars[b>>1]<0 ) { stack.push_back(b>>1); continue; }
                ReachVars[id]=sat_solver_addvar(Reach);
                sat_solver_add_and(Reach,ReachVars[id],ReachVars[a>>1],ReachVars[b>>1],a&1,b&1,0);
            }
            else
            {
                ReachVars[id]=sat_solver_addvar(Reach);
                if ( !id ) sat_solver_add_const(Reach,ReachVars[id],1);
            }
            stack.pop_back();
        }
        return ReachVars[target];
    }
    // Refine an abstract counterexample by asking whether its boundary
    // values coexist on the original primary inputs. An UNSAT core yields
    // a blocking clause whose literals all refer to that same boundary.
    bool ReachProof( int root, sat_solver * cut, int query, const Ints & leaves, const Ints & vars )
    {
        std::map<int,int> leafIndex;
        for ( int i=0; i<(int)leaves.size(); i++ ) leafIndex[leaves[i]]=i;
        for ( const Ints & saved : CareCubes )
        {
            Ints clause;
            for ( int l : saved )
            {
                if ( (l>>1)>=(int)vars.size() || vars[l>>1]<0 ) break;
                clause.push_back(Abc_Var2Lit(vars[l>>1],!(l&1)));
            }
            if ( clause.size()==saved.size() &&
                 (clause.empty() || !sat_solver_addclause(cut,clause.data(),clause.data()+clause.size())) ) return false;
        }
        abctime stop=Abc_Clock()+CLOCKS_PER_SEC;
        for ( int round=0; round<64 && Abc_Clock()<stop; round++ )
        {
            int result=sat_solver_solve(cut,&query,&query+1,800,160000,0,0);
            if ( result==l_False ) return true;
            if ( result!=l_True || leaves.empty() ) break;
            Ints stack={root>>1}, cube, assumptions, indices, trial;
            std::map<int,int> positions;
            std::set<int> used;
            while ( !stack.empty() )
            {
                int id=stack.back(); stack.pop_back();
                if ( !id || !used.insert(id).second ) continue;
                bool value=sat_solver_var_value(cut,vars[id])!=0;
                if ( leafIndex.count(id) )
                {
                    int concrete=ReachVariable(id);
                    positions[concrete]=(int)cube.size();
                    cube.push_back(2*id+!value);
                    assumptions.push_back(Abc_Var2Lit(concrete,!value));
                    continue;
                }
                Gia_Obj_t * o=Gia_ManObj(Graph,id);
                int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
                if ( value ) { stack.push_back(a>>1); stack.push_back(b>>1); }
                else
                {
                    bool x=sat_solver_var_value(cut,vars[a>>1])!=(a&1);
                    bool y=sat_solver_var_value(cut,vars[b>>1])!=(b&1);
                    stack.push_back((x || (!y && b<a) ? b : a)>>1);
                }
            }
            if ( cube.empty() ) break;
            result=sat_solver_solve(Reach,assumptions.data(),assumptions.data()+assumptions.size(),800,180000,0,0);
            if ( result==l_True ) { ReachableErrors.insert(root); SaveModel(); break; }
            if ( result!=l_False ) break;
            int * core=NULL, count=sat_solver_final(Reach,&core);
            for ( int i=0; i<count; i++ )
            {
                auto it=positions.find(Abc_Lit2Var(core[i]));
                if ( it!=positions.end() ) indices.push_back(it->second);
            }
            std::sort(indices.begin(),indices.end());
            indices.erase(std::unique(indices.begin(),indices.end()),indices.end());
            for ( int i : indices ) trial.push_back(assumptions[i]);
            if ( trial.empty() || (trial.size()<cube.size() &&
                 sat_solver_solve(Reach,trial.data(),trial.data()+trial.size(),220,50000,0,0)!=l_False) )
            {
                indices.resize(cube.size());
                for ( int i=0; i<(int)indices.size(); i++ ) indices[i]=i;
            }
            Ints clause, saved;
            for ( int i : indices )
            {
                int l=cube[i]; saved.push_back(l);
                clause.push_back(Abc_Var2Lit(vars[l>>1],!(l&1)));
            }
            if ( clause.empty() || !sat_solver_addclause(cut,clause.data(),clause.data()+clause.size()) ) return false;
            if ( CareCubes.size()<1024 ) CareCubes.push_back(std::move(saved));
        }
        return false;
    }
    std::map<std::pair<int,int>,bool> Forbidden;
    std::vector<Ints> CareCubes;
    // A cut through redundant digits can admit impossible code words.
    // Add a missing pair of values only after proving its impossibility
    // on the original circuit. UNSAT on this relaxed cut is sufficient.
    bool CareProof( int root, int depth=-1 )
    {
        Ints todo={root>>1}, levels={depth}, leaves, gates;
        std::vector<char> seen((root>>1)+1);
        while ( !todo.empty() )
        {
            int id=todo.back(),level=levels.back(); todo.pop_back(); levels.pop_back();
            if ( seen[id] ) continue;
            seen[id]=1;
            Gia_Obj_t * o=Gia_ManObj(Graph,id);
            if ( !level || (id<(int)ChildCut.size() && ChildCut[id]) || !Gia_ObjIsAnd(o) )
            {
                if ( id ) leaves.push_back(id);
                continue;
            }
            gates.push_back(id);
            if ( gates.size()>6000 ) return depth<0 && CareProof(root,8);
            todo.push_back(Gia_ObjFaninId0(o,id)); todo.push_back(Gia_ObjFaninId1(o,id));
            levels.push_back(level-1); levels.push_back(level-1);
        }
        if ( leaves.size()>140 ) return depth<0 && CareProof(root,8);
        sat_solver * solver=sat_solver_new();
        Ints vars(seen.size(),-1);
        auto variable=[&](int id)
        {
            if ( vars[id]<0 )
            {
                vars[id]=sat_solver_addvar(solver);
                if ( !id ) sat_solver_add_const(solver,vars[id],1);
            }
            return vars[id];
        };
        std::sort(gates.begin(),gates.end());
        for ( int id : gates )
        {
            Gia_Obj_t * o=Gia_ManObj(Graph,id);
            int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
            int g=variable(id), x=variable(a>>1), y=variable(b>>1);
            sat_solver_add_and(solver,g,x,y,a&1,b&1,0);
        }
        int proved=0, attempts=0;
        for ( size_t j=0; j<leaves.size(); j++ )
            for ( size_t i=0; i<j; i++ )
                for ( int phase=0; phase<4; phase++ )
                {
                    int a=2*leaves[i]+(phase&1), b=2*leaves[j]+(phase>>1);
                    if ( a>b ) std::swap(a,b);
                    auto old=Forbidden.find({a,b});
                    if ( old==Forbidden.end() )
                    {
                        if ( attempts>=140 ) continue;
                        int w=0;
                        for ( ; w<Packs; w++ ) if ( Vote(a,w)&Vote(b,w) ) break;
                        if ( w<Packs ) continue;
                        int joint=Gia_ManHashAnd(Graph,a,b);
                        bool excludes=!joint || ZeroOnCut(joint,12) || ZeroOnCut(joint,22);
                        old=Forbidden.emplace(std::make_pair(a,b),excludes).first;
                        attempts++;
                    }
                    if ( old->second )
                    {
                        lit clause[]={Abc_Var2Lit(variable(a>>1),!(a&1)),Abc_Var2Lit(variable(b>>1),!(b&1))};
                        if ( !sat_solver_addclause(solver,clause,clause+2) )
                        {
                            sat_solver_delete(solver);
                            return false;
                        }
                        proved++;
                    }
                }
        lit ask=Abc_Var2Lit(variable(root>>1),root&1);
        bool zero=proved && sat_solver_solve(solver,&ask,&ask+1,800,150000,0,0)==l_False;
        if ( !zero ) zero=ReachProof(root,solver,ask,leaves,vars);
        sat_solver_delete(solver);
        return zero;
    }
    // If the row relation holds, the low d bits of its carry at k are
    // determined by the next d columns modulo 2^d. Synthesizing these bits
    // supplies a nearby anchor when no carry is exposed in the circuit.
    // A wrong range or row relation still contributes its exact residual.
    Anchor LookAhead( const Columns & input, Wide bias, int k, int lo, int hi, bool root )
    {
        int d=std::min(5,Abc_Base2Log(std::max(2,hi-lo+1)));
        Columns future(d);
        Wide offset=-Wide::Place((word)Abc_AbsInt(lo),0);
        if ( lo<0 ) offset=-offset;
        for ( int j=0; j<d && k+j<W; j++ )
        {
            if ( bias.Bit(k+j) ) AddSmall(future,offset,j,-1);
            for ( int v : input[k+j] )
            {
                AddLiteral(future,offset,j,v^1);
                AddSmall(future,offset,j,-1);
            }
            if ( root ) AddLiteral(future,offset,j,CopyLit(Outputs[k+j]));
        }
        Ints bits=Add(future,offset);
        Anchor carry={k,lo,{}};
        for ( int j=0; j<d; j++ )
            for ( int q=0; q<(1<<j); q++ )
                if ( bits[j]==1 ) carry.Bias++;
                else if ( bits[j] ) carry.Lits.push_back(bits[j]);
        return carry;
    }
    bool CarryFits( const Anchor & anchor, const Ints & values ) const
    {
        for ( int s=64*VoteWords; s<(int)values.size(); s++ )
        {
            int v=anchor.Bias;
            for ( int lit : anchor.Lits ) v+=(int)((Vote(lit,s/64)>>(s%64))&1);
            if ( v!=values[s] ) return false;
        }
        return true;
    }
    // The least significant carry bit can be hidden inside a final XOR,
    // while the more significant carry flags are still explicit. Recover
    // the exposed flags separately and reconstruct only the missing low bits.
    // An optimized redundant digit need not expose its carry as a single
    // gate. Recover a small Boolean implementation on nearby weighted
    // signals. An arithmetic residual protects each synthesized carry.
    bool LogicCarry( const Local & loc, const Columns & input, const Ints & values, int k, bool root, Anchor & anchor )
    {
        auto range=std::minmax_element(values.begin(),values.end());
        int lo=*range.first, span=*range.second-lo;
        if ( !span || span>7 ) return false;
        Ints pool;
        std::set<int> visited;
        auto put=[&](int lit)
        {
            if ( lit>1 && visited.insert(lit>>1).second ) pool.push_back(lit&~1);
        };
        for ( int i=std::max(0,k-3); i<std::min(W,k+3); i++ )
        {
            for ( int lit : input[i] ) put(lit);
            if ( root ) put(CopyLit(Outputs[i]));
        }
        for ( size_t j=0; j<pool.size() && pool.size()<120; j++ )
        {
            int id=pool[j]>>1;
            Gia_Obj_t * o=Gia_ManObj(Graph,id);
            if ( Gia_ObjIsAnd(o) ) { put(Gia_ObjFaninLit0(o,id)); put(Gia_ObjFaninLit1(o,id)); }
            if ( id<(int)Forward.size() && Forward[id].size()<=10 )
                for ( int next : Forward[id] ) put(2*next);
        }
        if ( pool.empty() ) return false;
        SeenNonzero(*std::max_element(pool.begin(),pool.end()));
        // Redundant codes can have dependent rails. Their weighted sum
        // may need a bias outside the range seen for the resulting carry.
        // A local linear fit can recover such a representation directly.
        for ( int limit : {24,64,120} )
        {
            int n=std::min(limit,(int)pool.size()), samples=2*n+32;
            std::vector<Words> equations(samples,Words(n+2));
            for ( int i=0; i<samples; i++ )
            {
                int pat=(int)(((unsigned)i*1877)%(64*Packs));
                equations[i][0]=1; equations[i][n+1]=(word)values[pat]&255;
                for ( int j=0; j<n; j++ ) equations[i][j+1]=(Vote(pool[j],pat/64)>>(pat%64))&1;
            }
            Words weights;
            if ( Weights(equations,8,weights) )
            {
                auto coeff=[](word w) { return int((w+128)&255)-128; };
                Anchor trial={k,coeff(weights[0]),{}};
                for ( int j=0; j<n && trial.Lits.size()<=12; j++ )
                {
                    int c=coeff(weights[j+1]);
                    if ( c<0 ) trial.Bias+=c;
                    trial.Lits.insert(trial.Lits.end(),Abc_AbsInt(c),pool[j]^int(c<0));
                }
                if ( trial.Lits.size()<=12 && CarryFits(trial,values) )
                { anchor=std::move(trial); SynthCarries++; return true; }
            }
            if ( n==(int)pool.size() ) break;
        }
        Ints lits={0,1};
        for ( int v : pool ) { lits.push_back(v); lits.push_back(v^1); }
        auto obtain=[&](const Words & bits)
        {
            // For XOR the missing operand is determined by the other one.
            for ( int u : lits )
            {
                auto it=loc.Index.find({bits[0]^Vote(u,0),bits[1]^Vote(u,1)});
                if ( it==loc.Index.end() ) continue;
                for ( int v : it->second )
                {
                    int w=2;
                    while ( w<Packs && (Vote(u,w)^Vote(v,w))==bits[w] ) w++;
                    if ( w==Packs ) return Gia_ManHashXor(Graph,u,v);
                }
            }
            for ( int phase=0; phase<2; phase++ )
            {
                word flip=0-word(phase);
                Ints eligible;
                for ( int u : lits )
                {
                    int w=0;
                    while ( w<VoteWords && !((bits[w]^flip)&~Vote(u,w)) ) w++;
                    if ( w==VoteWords ) eligible.push_back(u);
                }
                for ( size_t j=0; j<eligible.size(); j++ )
                    for ( size_t i=0; i<j; i++ )
                    {
                        int u=eligible[i], v=eligible[j], w=0;
                        while ( w<Packs && (Vote(u,w)&Vote(v,w))==(bits[w]^flip) ) w++;
                        if ( w==Packs ) return Gia_ManHashAnd(Graph,u,v)^phase;
                    }
            }
            for ( int s : pool )
            {
                int arm[2]={-1,-1};
                for ( int d=0; d<2; d++ )
                    for ( int v : lits )
                    {
                        int w=0;
                        while ( w<Packs && !((bits[w]^Vote(v,w))&Vote(s^d,w)) ) w++;
                        if ( w==Packs ) { arm[d]=v; break; }
                    }
                if ( arm[0]>=0 && arm[1]>=0 ) return Gia_ManHashMux(Graph,s,arm[0],arm[1]);
            }
            return -1;
        };
        for ( int mode=0; mode<2; mode++ )
        {
            Anchor trial={k,lo,{}};
            int limit=mode ? span : Abc_Base2Log(span+1);
            bool all=true;
            for ( int j=0; j<limit; j++ )
            {
                Words truth(Packs);
                for ( int i=0; i<64*Packs; i++ )
                {
                    bool v=mode ? values[i]-lo>j : ((values[i]-lo)>>j)&1;
                    if ( v ) truth[i/64]|=word(1)<<(i%64);
                }
                int lit=obtain(truth);
                if ( lit<0 ) { all=false; break; }
                trial.Lits.insert(trial.Lits.end(),mode ? 1 : 1<<j,lit);
            }
            if ( all ) { anchor=std::move(trial); SynthCarries++; return true; }
        }
        return false;
    }
    bool SplitCarry( const Local & loc, const Columns & input, Wide bias, const Ints & values,
                     int k, bool root, Anchor & next )
    {
        int min=*std::min_element(values.begin(),values.end());
        for ( int shift=1; shift<=2; shift++ )
            for ( int lo=min; lo>=min-1; lo-- )
            {
                Ints high(values.size());
                for ( size_t j=0; j<values.size(); j++ ) high[j]=(values[j]-lo)>>shift;
                Ints fit(high.begin(),high.begin()+64*VoteWords);
                Anchor upper={k,0,{}};
                int effort=12;
                if ( !Carry(loc,fit,upper,effort) || !CarryFits(upper,high) ) continue;
                int scale=1<<shift;
                next=LookAhead(input,bias,k,lo,lo+scale-1,root);
                next.Bias+=scale*upper.Bias;
                for ( int lit : upper.Lits ) next.Lits.insert(next.Lits.end(),scale,lit);
                return true;
            }
        return false;
    }
    bool SeenNonzero( int lit )
    {
        size_t count=GraphValues.size()/Packs;
        if ( count<=(size_t)(lit>>1) )
        {
            GraphValues.resize(((size_t)(lit>>1)+1)*Packs);
            for ( int id=(int)count; id<=(lit>>1); id++ )
            {
                Gia_Obj_t * o=Gia_ManObj(Graph,id);
                int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
                for ( int w=0; w<Packs; w++ ) GraphValues[(size_t)id*Packs+w]=Vote(a,w)&Vote(b,w);
            }
        }
        for ( int w=0; w<Packs; w++ ) if ( Vote(lit,w) ) return true;
        return false;
    }
    bool CheckWindow( const Ints & pairs, bool cut )
    {
        if ( CheckTime>=24*CLOCKS_PER_SEC ) return false;
        abctime start=Abc_Clock();
        int result=Acec_MulCheckLocal(Graph,pairs.data(),(int)pairs.size(),
                    cut ? ChildCut.data() : NULL,cut ? (int)ChildCut.size() : 0,cut ? 350 : 1200);
        CheckTime+=Abc_Clock()-start;
        if ( !cut && !result && pairs.size()==2 && !pairs[1] ) ReachableErrors.insert(pairs[0]);
        return result==1;
    }
    void Record( std::map<int,Wide> & terms, Wide & constant, int lit, int col, int coefficient )
    {
        if ( !lit || !coefficient || col>=W ) return;
        Wide w=Wide::Place((word)Abc_AbsInt(coefficient),col);
        if ( coefficient<0 ) w=-w;
        if ( lit&1 ) { constant=constant+w; w=-w; }
        if ( lit>>1 ) terms[lit>>1]=terms[lit>>1]+w;
    }
    Ints Sum( const std::map<int,Wide> & terms, Wide bias )
    {
        Columns columns(W);
        for ( const auto & t : terms )
        {
            int lit=2*t.first;
            Wide w=t.second;
            if ( w.Bit(W-1) ) { bias=bias+w; w=-w; lit^=1; }
            for ( int j=0; j<W; j++ ) if ( w.Bit(j) ) columns[j].push_back(lit);
        }
        return Add(columns,bias);
    }
    // Terms are indexed by (bit position, positive literal). The constant
    // has literal 1. Storing signs explicitly permits cancellation across
    // adjoining windows before constructing their binary representation.
    typedef std::map<std::pair<int,int>,int> Terms;
    struct OpenWindow
    {
        Terms Form;
        Ints Bits;
        int First=0, Indicator=0;
        bool Seen=false;
    };
    std::vector<OpenWindow> Open;
    int MergedProofs=0;
    int Classify( int indicator )
    {
        if ( !indicator ) return l_False;
        int query=Abc_Var2Lit(ReachVariable(indicator>>1),indicator&1);
        int status=sat_solver_solve(Reach,&query,&query+1,1200,250000,0,0);
        if ( status==l_True ) { ReachableErrors.insert(indicator); SaveModel(); }
        return status;
    }
    void Note( Terms & form, int lit, int column, int value )
    {
        if ( !lit || !value || column>=W ) return;
        auto update=[&](int v,int count)
        {
            auto key=std::make_pair(column,v);
            int & sum=form[key];
            sum+=count;
            if ( !sum ) form.erase(key);
        };
        if ( lit&1 ) { update(1,value); value=-value; }
        if ( lit>>1 ) update(lit&~1,value);
    }
    bool Prepare( OpenWindow & g )
    {
        if ( g.Form.empty() ) return true;
        int start=g.Form.begin()->first.first, high=g.Form.rbegin()->first.first;
        int count=0;
        for ( const auto & t : g.Form ) count+=Abc_AbsInt(t.second);
        int bits=std::min(W-start,high-start+Abc_Base2Log(count+1)+2);
        Columns columns(bits);
        std::vector<std::pair<int,word>> linear;
        Wide bias;
        for ( const auto & t : g.Form )
        {
            int j=t.first.first-start, v=t.first.second, z=t.second;
            if ( bits<=64 ) linear.emplace_back(v,word(z)<<j);
            if ( v==1 ) { AddSmall(columns,bias,j,z); continue; }
            if ( z<0 ) { AddSmall(columns,bias,j,z); v^=1; z=-z; }
            for ( int k=0; z; k++,z>>=1 ) if ( z&1 ) AddLiteral(columns,bias,j+k,v);
        }
        if ( bits<=64 && (Poly.Zero(linear,bits,1) || Poly.Zero(linear,bits,3,true) || Poly.Zero(linear,bits,6)) ) return true;
        g.First=start; g.Bits=Add(columns,bias); g.Indicator=0;
        for ( int v : g.Bits ) g.Indicator=Gia_ManHashOr(Graph,g.Indicator,v);
        if ( !g.Indicator ) return true;
        g.Seen=SeenNonzero(g.Indicator);
        if ( !g.Seen )
        {
            int status=Classify(g.Indicator);
            if ( status==l_False ) return true;
            g.Seen=status==l_True;
        }
        return false;
    }
    // Canonical signed digits eliminate equal and opposite contributions
    // of a signal even if one window lists a different power-of-two scale.
    void Normalize( Terms & form )
    {
        std::map<int,Wide> numbers;
        for ( const auto & t : form )
        {
            Wide w=Wide::Place((word)Abc_AbsInt(t.second),t.first.first);
            numbers[t.first.second]=numbers[t.first.second]+(t.second<0 ? -w : w);
        }
        form.clear();
        for ( const auto & t : numbers )
        {
            Wide w=t.second;
            for ( int i=0; i<W; i++ ) if ( w.Bit(i) )
            {
                bool negative=i+1<W && w.Bit(i+1);
                Note(form,t.first,i,negative ? -1 : 1);
                Wide place=Wide::Place(1,i);
                w=w+(negative ? place : -place);
            }
        }
    }
    void FinishWindows( bool retry )
    {
        // Pairs containing the same hypothesized carry with opposite signs
        // are natural candidates for one larger identity. A difference
        // found in each window can disappear across their shared boundary.
        while ( Open.size()>1 )
        {
            int best=0, a=-1, b=-1;
            for ( int i=0; i<(int)Open.size(); i++ )
                for ( int j=0; j<i; j++ )
                {
                    int score=0;
                    for ( const auto & x : Open[i].Form )
                    {
                        if ( x.first.second==1 ) continue;
                        auto it=Open[j].Form.find(x.first);
                        if ( it!=Open[j].Form.end() && (it->second<0)!=(x.second<0) ) score++;
                    }
                    if ( !Open[i].Seen && !Open[j].Seen && score<2 ) continue;
                    if ( score>best ) { best=score; a=i; b=j; }
                }
            if ( a<0 ) break;
            OpenWindow merged;
            merged.Form=std::move(Open[b].Form);
            for ( const auto & t : Open[a].Form ) Note(merged.Form,t.first.second,t.first.first,t.second);
            Normalize(merged.Form);
            Open.erase(Open.begin()+a);
            Open.erase(Open.begin()+b);
            if ( Prepare(merged) ) MergedProofs++;
            else Open.push_back(std::move(merged));
        }
        // Simulate the learned counterexamples together. Nearby windows
        // can contain opposite representations of the same rare error.
        // An exact equality between their bits permits signed cancellation.
        if ( Open.empty() ) return;
        SeenNonzero(2*(Gia_ManObjNum(Graph)-1));
        Words witness(Gia_ManObjNum(Graph));
        for ( int i=0; i<W; i++ )
            for ( int j=0; j<(int)std::min(size_t(64),Found.size()); j++ )
            {
                word a=(i/N)^Axis ? Found[j].second : Found[j].first;
                witness[Gia_ManCiIdToId(Graph,i)]|=((a>>(i%N))&1)<<j;
            }
        Gia_Obj_t * obj; int id;
        Gia_ManForEachAnd(Graph,obj,id)
        {
            int a=Gia_ObjFaninLit0(obj,id), b=Gia_ObjFaninLit1(obj,id);
            witness[id]=(witness[a>>1]^(0-word(a&1)))&(witness[b>>1]^(0-word(b&1)));
        }
        std::unordered_map<Key,Ints,KeyHash> peers;
        peers[{0,0}].push_back(0);
        abctime bitTime=0,begin=Abc_Clock();
        auto simplified=[&](int lit)
        {
            if ( lit<2 ) return lit;
            word a=Vote(lit,0), b=witness[lit>>1]^(0-word(lit&1));
            int phase=(int)(a&1);
            Ints & options=peers[{a^(0-word(phase)),b^(0-word(phase))}];
            for ( int old : options )
            {
                int other=old^phase;
                if ( lit==other ) return other;
                if ( bitTime>22*CLOCKS_PER_SEC ) break;
                int w=1;
                while ( w<Packs && Vote(lit,w)==Vote(other,w) ) w++;
                if ( w<Packs ) continue;
                abctime t=Abc_Clock();
                int diff=Gia_ManHashXor(Graph,lit,other), pair[]={lit,other};
                bool equal=!diff || ZeroOnCut(diff,10) || ZeroOnCut(diff,18) ||
                           Acec_MulCheckLocal(Graph,pair,2,NULL,0,250)==1;
                bitTime+=Abc_Clock()-t;
                if ( equal ) return other;
            }
            if ( options.size()<12 ) options.push_back(lit^phase);
            return lit;
        };
        for ( OpenWindow & g : Open )
        {
            if ( !g.Seen && Abc_Clock()-begin<(retry ? 5 : 100)*CLOCKS_PER_SEC )
            {
                int pair[2]={g.Indicator,0};
                if ( Acec_MulCheckLocal(Graph,pair,2,NULL,0,5500)==1 ) { MergedProofs++; continue; }
            }
            for ( int j=0; j<(int)g.Bits.size(); j++ )
            {
                int v=simplified(g.Bits[j]);
                Changed[g.First+j]=Gia_ManHashOr(Graph,Changed[g.First+j],v);
                Record(BitResiduals,BitConstant,v,g.First+j,j+1==(int)g.Bits.size() ? -1 : 1);
            }
            for ( const auto & t : g.Form ) Record(Residuals,Constant,t.first.second,t.first.first,t.second);
        }
    }
    void Window( const Columns & input, Wide bias, const Anchor & a, const Anchor & b, bool root )
    {
        int start=a.At, len=b.At-start, count=2+a.Lits.size()+b.Lits.size()+Abc_AbsInt(a.Bias)+Abc_AbsInt(b.Bias);
        for ( int k=start; k<b.At; k++ ) count+=1+int(root)+(int)input[k].size();
        int size=std::min(W-start,len+Abc_Base2Log(count+1)+2);
        Columns h(size);
        Wide constant;
        AddSmall(h,constant,0,a.Bias);
        AddSmall(h,constant,len,-b.Bias);
        for ( int lit : a.Lits ) AddLiteral(h,constant,0,lit);
        for ( int lit : b.Lits )
        {
            AddLiteral(h,constant,len,lit^1);
            AddSmall(h,constant,len,-1);
        }
        for ( int k=0; k<len; k++ )
        {
            if ( bias.Bit(start+k) ) AddSmall(h,constant,k,1);
            for ( int lit : input[start+k] ) AddLiteral(h,constant,k,lit);
            if ( root )
            {
                AddLiteral(h,constant,k,CopyLit(Outputs[start+k])^1);
                AddSmall(h,constant,k,-1);
            }
        }
        // Check the linear balance before it is expanded into a binary adder.
        bool certified=false;
        if ( size<=64 )
        {
            std::vector<std::pair<int,word>> linear;
            linear.emplace_back(1,constant.Lo);
            for ( int k=0; k<size; k++ )
            {
                word w=word(1)<<k;
                for ( int lit : h[k] ) linear.emplace_back(lit,w);
            }
            certified=Poly.Zero(linear,size,1) || Poly.Zero(linear,size,3,true,&ChildCut) ||
                      Poly.Zero(linear,size,3,true) || Poly.Zero(linear,size,6);
        }
        Windows++;
        if ( certified ) { Checks++; return; }
        Ints out=Add(h,constant);
        int any=0;
        for ( int bit : out ) any=Gia_ManHashOr(Graph,any,bit);
        if ( !SeenNonzero(any) && (!any || ZeroOnCut(any,10) || ZeroOnCut(any,18) ||
                                   CareProof(any) || CheckWindow({any,0},true) || CheckWindow({any,0},false)) )
        {
            Checks++;
            return;
        }
        OpenWindow g;
        g.First=start; g.Bits=std::move(out); g.Indicator=any; g.Seen=SeenNonzero(any)||ReachableErrors.count(any);
        Note(g.Form,1,start,a.Bias); Note(g.Form,1,b.At,-b.Bias);
        for ( int v : a.Lits ) Note(g.Form,v,start,1);
        for ( int v : b.Lits ) Note(g.Form,v,b.At,-1);
        for ( int k=start; k<b.At; k++ )
        {
            if ( bias.Bit(k) ) Note(g.Form,1,k,1);
            for ( int v : input[k] ) Note(g.Form,v,k,1);
            if ( root ) Note(g.Form,CopyLit(Outputs[k]),k,-1);
        }
        Open.push_back(std::move(g));
    }
    void Balance( int l, int h, const Boundary & from, const Boundary & to, bool root )
    {
        std::map<int,Wide> weights;
        for ( const Signal & x : from ) weights[x.Id]=weights[x.Id]+x.Weight;
        for ( const Signal & x : to ) weights[x.Id]=weights[x.Id]+(-x.Weight);
        Columns input(W);
        Wide bias;
        for ( auto it : weights )
        {
            int lit=it.first; Wide w=it.second;
            if ( lit==1 ) { bias=bias+w; continue; }
            if ( !lit ) continue;
            if ( w.Bit(W-1) ) { bias=bias+w; w=-w; lit^=1; }
            for ( int k=0; k<W; k++ ) if ( w.Bit(k) ) input[k].push_back(lit);
        }
        ChildCut.assign(Gia_ManObjNum(Graph),0);
        for ( const Signal & s : from ) if ( s.Id>>1 ) ChildCut[s.Id>>1]=1;
        Local loc=Candidates(Scope(l,h));
        Ints carry(Packs*64);
        Anchor last={0,0,{}};
        int minCarry=0, maxCarry=0;
        for ( int k=0; k<W; k++ )
        {
            if ( bias.Bit(k) ) for ( int & v : carry ) v++;
            for ( int lit : input[k] )
                for ( int w=0; w<Packs; w++ )
                {
                    word sim=Vote(lit,w);
                    for ( int j=0; j<64; j++ ) carry[64*w+j]+=(int)((sim>>j)&1);
                }
            if ( root )
                for ( int w=0; w<Packs; w++ )
                {
                    word sim=Vote(CopyLit(Outputs[k]),w);
                    for ( int j=0; j<64; j++ ) carry[64*w+j]-=(int)((sim>>j)&1);
                }
            for ( int & v : carry ) v=(v-(v%2+2)%2)/2;
            // Rounding outward bounds the carry even on patterns absent from
            // simulation. A valid row balance has even local differences.
            int low=minCarry+(int)bias.Bit(k)-(int)root;
            minCarry=(low-(low%2+2)%2)/2;
            maxCarry=(maxCarry+(int)bias.Bit(k)+(int)input[k].size())/2;
            Anchor next={k+1,0,{}};
            int effort=45;
            bool matched=true;
            if ( k+1!=W )
            {
                Ints fit(carry.begin(),carry.begin()+64*VoteWords);
                matched=Carry(loc,fit,next,effort) && CarryFits(next,carry);
            }
            if ( !matched )
            {
                abctime begin=Abc_Clock();
                bool fitted=SynthesisTime<12*CLOCKS_PER_SEC && LogicCarry(loc,input,carry,k+1,root,next);
                SynthesisTime+=Abc_Clock()-begin;
                if ( !fitted && !SplitCarry(loc,input,bias,carry,k+1,root,next) )
                {
                    if ( k+1-last.At<3 ) continue;
                    next=LookAhead(input,bias,k+1,minCarry,maxCarry,root);
                }
                Poly.Start(Graph);
            }
            Window(input,bias,last,next,root);
            last=std::move(next);
        }
    }
    // Recover the two input rows of the final carry-propagate adder.
    // At a verified position, x+y+c = s+2*d permits replacing the sum
    // output by two local operand bits and the signed carry endpoints.
    // Adjacent endpoints then cancel even for a parallel-prefix adder.
    bool ExposeAdder( Boundary & boundary )
    {
        struct Choice { int Score=0, Previous=0, A=0, B=0, Type=0; };
        std::vector<Ints> carries(W+1,Ints(1,0));
        std::vector<std::vector<Choice>> states(W+1);
        auto fanins=[&](int lit, int & a, int & b)
        {
            Gia_Obj_t * x, * y;
            if ( !Gia_ObjRecognizeExor(Gia_ManObj(Graph,lit>>1),&x,&y) ) return false;
            a=Gia_Obj2Lit(Graph,x); b=Gia_Obj2Lit(Graph,y)^(lit&1);
            return true;
        };
        for ( int i=1; i<W; i++ )
        {
            int a,b;
            if ( fanins(CopyLit(Outputs[i]),a,b) ) carries[i]={0,a,a^1,b,b^1};
        }
        Local all=Candidates(Scope(0,Rows-1));
        auto lookup=[&](const Words & v)
        {
            auto it=all.Index.find({v[0],v[1]});
            if ( it!=all.Index.end() )
                for ( int lit : it->second )
                {
                    int w=2;
                    while ( w<VoteWords && Vote(lit,w)==v[w] ) w++;
                    if ( w==VoteWords ) return lit;
                }
            return -1;
        };
        states[0].resize(1);
        for ( int i=0; i<W; i++ )
        {
            int o=CopyLit(Outputs[i]);
            for ( int b : carries[i+1] )
            {
                Choice best;
                best.Score=-1000000;
                for ( int j=0; j<(int)carries[i].size(); j++ )
                {
                    int a=carries[i][j];
                    Choice c;
                    c.Previous=j; c.Score=states[i][j].Score;
                    if ( a && b )
                    {
                        Words p(VoteWords),g(VoteWords);
                        int w=0;
                        for ( ; w<VoteWords; w++ )
                        {
                            p[w]=Vote(o,w)^Vote(a,w);
                            word carry=p[w]&Vote(a,w);
                            if ( carry&~Vote(b,w) ) break;
                            g[w]=Vote(b,w)^carry;
                        }
                        if ( w==VoteWords )
                        {
                            int prop=lookup(p), gen=lookup(g), x, y;
                            if ( prop>=0 && gen>=2 && (gen>>1)!=(a>>1) && (gen>>1)!=(b>>1) )
                            { c.A=prop; c.B=gen; c.Type=1; }
                            if ( prop>=0 && fanins(prop,x,y) )
                                for ( int phase=0; phase<2; phase++ )
                                {
                                    int u=x^phase,v=y^phase;
                                    int q=0;
                                    while ( q<VoteWords && (Vote(u,q)^Vote(v,q))==p[q] && (Vote(u,q)&Vote(v,q))==g[q] ) q++;
                                    if ( q==VoteWords ) { c.A=u; c.B=v; c.Type=2; break; }
                                }
                        }
                    }
                    c.Score+=c.Type==2 ? 10 : c.Type ? 7 : -int(b!=0);
                    if ( c.Score>best.Score ) best=c;
                }
                states[i+1].push_back(best);
            }
        }
        if ( states[W][0].Score<3*W ) return false;
        struct Bridge { int A, B, In, Out, Type, Error; };
        std::vector<Bridge> bridges(W);
        std::vector<char> cut(Gia_ManObjNum(Graph));
        int index=0;
        for ( int i=W-1; i>=0; i-- )
        {
            Choice c=states[i+1][index];
            int out=carries[i+1][index], in=carries[i][c.Previous];
            index=c.Previous;
            int err=1;
            if ( c.Type )
            {
                int p=c.Type==2 ? Gia_ManHashXor(Graph,c.A,c.B) : c.A;
                int g=c.Type==2 ? Gia_ManHashAnd(Graph,c.A,c.B) : c.B;
                int h=Gia_ManHashAnd(Graph,p,in);
                int s=Gia_ManHashXor(Graph,p,in), d=Gia_ManHashOr(Graph,g,h);
                err=Gia_ManHashOr(Graph,Gia_ManHashXor(Graph,s,CopyLit(Outputs[i])),Gia_ManHashXor(Graph,d,out));
                if ( c.Type==1 ) err=Gia_ManHashOr(Graph,err,Gia_ManHashAnd(Graph,g,h));
                cut[c.A>>1]=cut[c.B>>1]=1;
            }
            bridges[i]={c.A,c.B,in,out,c.Type,err};
        }
        for ( int i=0; i<W; i++ )
        {
            const Bridge & b=bridges[i];
            int pair[]={b.Error,0};
            bool valid=b.Type && (!b.Error || ZeroOnCut(b.Error,8) || ZeroOnCut(b.Error,16) ||
                       Acec_MulCheckLocal(Graph,pair,2,cut.data(),(int)cut.size(),350)==1);
            Wide weight=Wide::Place(1,i), twice=weight+weight;
            if ( !valid ) { boundary.push_back({CopyLit(Outputs[i]),weight}); continue; }
            AdderBits++;
            boundary.push_back({b.A,weight}); boundary.push_back({b.B,b.Type==2 ? weight : twice});
            boundary.push_back({b.In,weight}); boundary.push_back({b.Out,-twice});
        }
        Poly.Start(Graph);
        return AdderBits>=W/3;
    }
    bool Make( int l, int h, bool root, Boundary & result )
    {
        Boundary left;
        if ( h-l<=3 )
        {
            for ( int j=l; j<=h; j++ )
                if ( Step==2 ) left.insert(left.end(),Booth[j].begin(),Booth[j].end());
                else for ( int i=0; i<N; i++ ) left.push_back({Raw[j][i],Wide::Place(1,i+j)});
            if ( h==l || (h-l<3 && Evidence[l][h]<N/2) ) { result.swap(left); return true; }
        }
        else
        {
            int cut=Split[l][h];
            Boundary right;
            if ( !Make(l,cut,false,left) || !Make(cut+1,h,false,right) ) return false;
            left.insert(left.end(),right.begin(),right.end());
        }
        if ( !root )
        {
            Block b={l,h,{}};
            if ( !Fit(b,false) && !Fit(b,true) )
            {
                // A synthesis step can absorb a whole boundary wire into
                // its fanouts. Its already reconstructed children remain
                // exact operands for every enclosing group.
                result.swap(left); MissingGroups++; return true;
            }
            MatchedGroups++;
            for ( const Signal & s : b.Terms ) result.push_back({s.Id ? Copied[s.Id] : 1,s.Weight});
        }
        if ( !root && h-l<=3 && RowCheck.Prove(left,result) ) VerifiedGroups++;
        else if ( root )
        {
            if ( MatchedGroups<2 ) return false;
            // These terms form an independent product before using any
            // final-adder signals. Add the exact corrections still owed
            // by the child groups. They cancel their tentative boundaries.
            RootTerms=left;
            for ( const OpenWindow & g : Open )
                for ( const auto & t : g.Form )
                {
                    Wide w=Wide::Place((word)Abc_AbsInt(t.second),t.first.first);
                    RootTerms.push_back({t.first.second,t.second<0 ? -w : w});
                }
            Boundary adder;
            if ( ExposeAdder(adder) ) Balance(l,h,left,adder,false);
            else Balance(l,h,left,result,true);
        }
        else Balance(l,h,left,result,false);
        return true;
    }
public:
    Matcher( Gia_Man_t * p,int axis,int step, const std::vector<Pattern> & patterns ) : Target(p), N(Gia_ManCiNum(p)/2), W(2*N), Axis(axis), Step(step), Rows(N/step),
        Patterns(1024), Packs(Patterns/64+N+16), Changed(W), Training(patterns) {}
    ~Matcher() { if ( Reach ) sat_solver_delete(Reach); if ( Graph ) Gia_ManStop(Graph); }
    Gia_Man_t * Run( int verbose, std::vector<Pattern> * feedback )
    {
        if ( !Tree() ) return NULL;
        Simulate(); CreateGraph(); Poly.Start(Graph); Poly.Cells(Graph); RowCheck.Start(Graph,N,Axis);
        Boundary root;
        if ( !Make(0,Rows-1,true,root) ) return NULL;
        if ( Open.size()>=4 )
        {
            abctime stop=Abc_Clock()+6*CLOCKS_PER_SEC;
            for ( OpenWindow & window : Open )
            {
                if ( Abc_Clock()>=stop ) break;
                if ( window.Seen && !ReachableErrors.count(window.Indicator) ) continue;
                if ( Classify(window.Indicator)==l_True ) window.Seen=true;
            }
            if ( feedback && !Found.empty() ) feedback->insert(feedback->end(),Found.begin(),Found.end());
        }
        FinishWindows(feedback && !feedback->empty());
        bool alternative=false;
        for ( int v : Changed ) alternative|=v!=0;
        Ints simple,binary;
        if ( alternative )
        {
            Wide bias;
            std::map<int,Wide> weights;
            for ( const Signal & s : RootTerms )
            {
                Wide w=s.Weight;
                if ( s.Id&1 ) { bias=bias+w; w=-w; }
                if ( s.Id>>1 ) weights[s.Id>>1]=weights[s.Id>>1]+w;
            }
            simple=Sum(weights,bias);
            for ( int k=0; k<W; k++ ) Record(BitResiduals,BitConstant,CopyLit(Outputs[k]),k,1);
            binary=Sum(BitResiduals,BitConstant);
        }
        for ( int k=0; k<W; k++ ) Record(Residuals,Constant,CopyLit(Outputs[k]),k,1);
        Ints out=Sum(Residuals,Constant);
        int changed=0;
        for ( int k=0; k<W; k++ )
        {
            changed=Gia_ManHashOr(Graph,changed,Changed[k]);
            int actual=CopyLit(Outputs[k]);
            int bit=Gia_ManHashMux(Graph,changed,out[k],actual);
            if ( alternative && bit!=actual )
            {
                int x=Gia_ManHashXor(Graph,bit,actual), y=Gia_ManHashXor(Graph,simple[k],actual);
                int z=Gia_ManHashXor(Graph,binary[k],actual);
                bit=Gia_ManHashXor(Graph,actual,Gia_ManHashAnd(Graph,Gia_ManHashAnd(Graph,x,y),z));
            }
            Gia_ManAppendCo(Graph,bit);
        }
        Gia_ManHashStop(Graph);
        Gia_Man_t * p=Gia_ManCleanup(Graph);
        if ( verbose ) Abc_Print(1,"&mulmatch: %d row groups certified by operand elimination, %d of %d weighted windows certified on cuts, %d further balances proved.\n",VerifiedGroups,Checks,Windows,MergedProofs);
        if ( verbose && AdderBits ) Abc_Print(1,"&mulmatch: %d final adder positions certified.\n",AdderBits);
        if ( verbose && SynthCarries ) Abc_Print(1,"&mulmatch: %d hidden carries reconstructed from local logic.\n",SynthCarries);
        if ( verbose && MissingGroups ) Abc_Print(1,"&mulmatch: %d missing group boundaries expanded into their children.\n",MissingGroups);
        return p;
    }
};

} // namespace

/**Function*************************************************************

  Synopsis    [Matches redundant partial sums by their weighted boundaries.]

  Description [A cut spanning operand rows l through h is fitted to their
  exact partial product. Simulation suggests its weights and small carries.
  Each window contributes its exact signed imbalance to the reference. All
  intermediate boundaries and carries telescope, leaving the independently
  specified product. At the root the imbalance corrects the observed outputs.
  Keeping every uncertified residual also corrects a faulty target.]

***********************************************************************/
Acec_MulAttempt_t Acec_MulWeighted( Gia_Man_t * p, int step, int axis, int fVerbose )
{
    if ( !p || (step!=1 && step!=2) || (axis!=0 && axis!=1) ) return {NULL,0};
    int n=Gia_ManCiNum(p)/2;
    if ( n<16 || n>64 || n%step ) return {NULL,0};
    for ( int flip=0; flip<(step==2 ? 1 : 2); flip++ )
    {
        std::vector<std::pair<word,word>> patterns, found;
        Matcher matcher(p,axis^flip,step,patterns);
        Gia_Man_t * ref=matcher.Run(fVerbose,&found);
        Gia_Man_t * second=NULL;
        if ( ref && !found.empty() )
        {
            int verdict=Acec_MulQuick(p,ref,800);
            if ( verdict==ACEC_MUL_INCONSISTENT ) { Gia_ManStop(ref); return {NULL,1}; }
            if ( verdict!=ACEC_MUL_UNDECIDED ) return {ref,0};
            if ( fVerbose ) Abc_Print(1,"&mulmatch: refining weighted carries with %d SAT patterns.\n",(int)found.size());
            Matcher next(p,axis^flip,step,found);
            second=next.Run(fVerbose,NULL);
        }
        if ( ref )
        {
            Gia_Man_t * result=Acec_MulPolish(p,ref,second,fVerbose);
            return {result,result==NULL};
        }
    }
    return {NULL,0};
}

ABC_NAMESPACE_IMPL_END
