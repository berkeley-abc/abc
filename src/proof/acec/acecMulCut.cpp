/**CFile****************************************************************

  FileName    [acecMulCut.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [CEC for arithmetic circuits.]

  Synopsis    [Proves multiplier cutpoints and constructs corrected arithmetic cones.]

  Author      [Alan Mishchenko]

  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - June 20, 2005.]

  Revision    [$Id: acecMulCut.cpp,v 1.00 2005/06/20 00:00:00 alanmi Exp $]

***********************************************************************/

#include <algorithm>
#include <stdint.h>
#include <functional>
#include <iterator>
#include <map>
#include <queue>
#include <set>
#include <unordered_map>
#include <vector>
#include "acecInt.h"
#include "sat/bsat/satSolver.h"
#include "sat/cadical/ccadical.h"
#include "proof/cec/cec.h"

#ifdef ABC_USE_CUDD
#include "bdd/cudd/cudd.h"
#endif

ABC_NAMESPACE_IMPL_START

namespace {

/**Function*************************************************************

  Synopsis    [Canonicalizes a signature up to complementation.]

***********************************************************************/
word Canon( word x ) { return x & 1 ? ~x : x; }

/**Function*************************************************************

  Synopsis    [Reads a complemented GIA literal from a simulation word array.]

***********************************************************************/
word SimLiteral( const std::vector<word> & sim, int lit )
{
    return lit & 1 ? ~sim[lit >> 1] : sim[lit >> 1];
}

/**Function*************************************************************

  Synopsis    [Simulates gates appended after the previously computed nodes.]

***********************************************************************/
void SimulateGates( Gia_Man_t * p, std::vector<word> & sim, int first )
{
    sim.resize(Gia_ManObjNum(p));
    for ( int i = first; i < Gia_ManObjNum(p); i++ )
    {
        Gia_Obj_t * obj = Gia_ManObj(p,i);
        if ( !Gia_ObjIsAnd(obj) ) continue;
        word x = SimLiteral(sim,Gia_ObjFaninLit0(obj,i));
        word y = SimLiteral(sim,Gia_ObjFaninLit1(obj,i));
        if ( Gia_ObjIsMux(p,obj) )
        {
            word c = SimLiteral(sim,Gia_ObjFaninLit2(p,i));
            sim[i] = (c & y) | (~c & x);
        }
        else sim[i] = Gia_ObjIsXor(obj) ? x ^ y : x & y;
    }
}

/**Function*************************************************************

  Synopsis    [Simulates a GIA using supplied or deterministic private input patterns.]

***********************************************************************/
std::vector<word> Simulate( Gia_Man_t * p, const std::vector<word> * patterns = NULL )
{
    std::vector<word> sim(Gia_ManObjNum(p));
    word seed = ABC_CONST(0x7746328f489eb8d3);
    int i;
    Gia_Obj_t * obj;
    Gia_ManForEachCi( p, obj, i )
    {
        seed ^= seed >> 12;
        seed ^= seed << 25;
        seed ^= seed >> 27;
        sim[Gia_ObjId(p,obj)] = patterns ? (*patterns)[i] : seed * ABC_CONST(0x2545f4914f6cdd1d);
    }
    SimulateGates(p,sim,1);
    return sim;
}

/**Function*************************************************************

  Synopsis    [Rejects arithmetic alternatives that disagree on any sampled input.]

***********************************************************************/
bool SameProductSignatures( const std::vector<word> & sim, const int * first,
                            const int * other, int width )
{
    for ( int i = 0; i < width; i++ )
        if ( SimLiteral(sim,first[i]) != SimLiteral(sim,other[i]) )
        {
            Abc_Print(-1,"&mulmatch: arithmetic constructions disagree in simulation at bit %d.\n",i);
            return false;
        }
    return true;
}

/**Function*************************************************************

  Synopsis    [Copies a GIA gate into a structurally hashed AIG.]

***********************************************************************/
int CopyGate( Gia_Man_t * out, Gia_Man_t * src, Gia_Obj_t * obj, int id, const std::vector<int> & lits )
{
    auto get = [&](int lit) { return lits[lit>>1] ^ (lit&1); };
    int x = get(Gia_ObjFaninLit0(obj,id)), y = get(Gia_ObjFaninLit1(obj,id));
    if ( Gia_ObjIsMux(src,obj) ) return Gia_ManHashMux(out,get(Gia_ObjFaninLit2(src,id)),y,x);
    return Gia_ObjIsXor(obj) ? Gia_ManHashXor(out,x,y) : Gia_ManHashAnd(out,x,y);
}

/**Function*************************************************************

  Synopsis    [Generates common input patterns for rare multiplier signals.]

  Description [Backward AIG justification tries to excite signals that
  stayed constant during uniform simulation. A successful partial input
  assignment is completed with private pseudorandom bits. The signatures
  only propose correspondences; exact proofs validate the replacements.]

***********************************************************************/
class RarePatterns
{
    Gia_Man_t * Gia;
    std::vector<signed char> Assigned;
    std::vector<int> Trail;
    int Work = 0;
    word Seed = ABC_CONST(0xb1519e7003cd641f);
    word Random()
    {
        Seed ^= Seed >> 12; Seed ^= Seed << 25; Seed ^= Seed >> 27;
        return Seed * ABC_CONST(0x2545f4914f6cdd1d);
    }
    void Undo( size_t n )
    {
        while ( Trail.size() > n )
        {
            Assigned[Trail.back()] = -1;
            Trail.pop_back();
        }
    }
    bool Force( int id, int value, int depth )
    {
        if ( !id ) return value == 0;
        if ( Assigned[id] >= 0 ) return Assigned[id] == value;
        if ( ++Work > 1100 || depth > 160 ) return false;
        Gia_Obj_t * obj = Gia_ManObj(Gia,id);
        size_t mark = Trail.size();
        Assigned[id] = (signed char)value;
        Trail.push_back(id);
        if ( Gia_ObjIsCi(obj) ) return true;
        int a = Gia_ObjFaninLit0(obj,id), b = Gia_ObjFaninLit1(obj,id);
        auto set = [&](int l,int v) { return Force(l>>1,v^(l&1),depth+1); };
        size_t keep = Trail.size();
        if ( Gia_ObjIsMux(Gia,obj) || Gia_ObjIsXor(obj) )
        {
            bool mux = Gia_ObjIsMux(Gia,obj);
            int choose = (int)(Random()&1);
            for ( int j = 0; j < 2; j++ )
            {
                int phase = j ^ choose;
                if ( mux ? (set(Gia_ObjFaninLit2(Gia,id),phase) && set(phase ? b : a,value))
                         : (set(a,phase) && set(b,phase^value)) ) return true;
                Undo(keep);
            }
        }
        else
        {
            if ( Random()&1 ) std::swap(a,b);
            if ( value ? (set(a,1) && set(b,1)) : (set(a,0) || set(b,0)) ) return true;
        }
        Undo(mark);
        return false;
    }
public:
    RarePatterns( Gia_Man_t * p ) : Gia(p), Assigned(Gia_ManObjNum(p),-1) {}
    std::vector<word> Generate( const std::vector<word> & sim )
    {
        std::vector<int> gates;
        Gia_Obj_t * obj;
        int id;
        Gia_ManForEachAnd( Gia, obj, id )
            if ( !Canon(sim[id]) ) gates.push_back(id);
        std::vector<word> inputs(Gia_ManCiNum(Gia));
        for ( word & x : inputs ) x = Random();
        if ( gates.empty() ) return inputs;
        for ( int bit = 0; bit < 64; bit++ )
        {
            int accepted = 0;
            for ( int tries = 0; tries < 22 && accepted < 5; tries++ )
            {
                int id = gates[(size_t)(Random()%gates.size())];
                Work = 0;
                accepted += Force(id,sim[id]==0,0);
            }
            for ( int j = 0; j < (int)inputs.size(); j++ )
            {
                int v = Assigned[Gia_ManCiIdToId(Gia,j)];
                if ( v >= 0 )
                {
                    word mask = ((word)1)<<bit;
                    inputs[j] = v ? inputs[j]|mask : inputs[j]&~mask;
                }
            }
            Undo(0);
        }
        return inputs;
    }
};

struct SignaturePair
{
    word A, B;
    bool operator==( const SignaturePair & s ) const { return A == s.A && B == s.B; }
};
struct SignatureHash
{
    size_t operator()( const SignaturePair & s ) const
    {
        word x = s.A ^ (s.B*ABC_CONST(0x9e3779b97f4a7c15));
        return (size_t)(x^(x>>32));
    }
};
/**Function*************************************************************

  Synopsis    [Canonicalizes two simulation words with a common polarity.]

***********************************************************************/
SignaturePair PairKey( word a, word b ) { return a&1 ? SignaturePair{~a,~b} : SignaturePair{a,b}; }

/**Function*************************************************************

  Synopsis    [Estimates residual cone sizes between possible cutpoints.]

  Description [Adds the cone penalties on both sides. A high-scoring first
  stage is insufficient if later stages leave a large unmatched cone.]

***********************************************************************/
double ConeCost( Gia_Man_t * p, const std::vector<int> & cls, const std::vector<int> & shared,
                 const std::vector<int> * active, int stamp, std::vector<double> & arrival )
{
    double cost = 0;
    std::vector<int> size(Gia_ManObjNum(p),1);
    arrival.assign(Gia_ManObjNum(p),0.0);
    Gia_Obj_t * obj; int i;
    Gia_ManForEachAnd( p, obj, i )
    {
        if ( active && (*active)[i] != stamp ) continue;
        int len = size[Gia_ObjFaninId0(obj,i)] + size[Gia_ObjFaninId1(obj,i)];
        if ( Gia_ObjIsMux(p,obj) ) len += size[Gia_ObjFaninId2(p,i)];
        // Saturating fanin-cone volume avoids exponential arithmetic on reconvergence.
        len = std::min(2048,len);
        cost += (double)len*len;
        bool match = cls[i] >= 0 && shared[cls[i]] == stamp;
        if ( !match ) size[i] = len;
        double prev = std::max(arrival[Gia_ObjFaninId0(obj,i)],arrival[Gia_ObjFaninId1(obj,i)]);
        if ( Gia_ObjIsMux(p,obj) ) prev = std::max(prev,arrival[Gia_ObjFaninId2(p,i)]);
        arrival[i] = len*(double)len + (match ? 0.83 : 0.98)*prev;
    }
    return cost;
}

/**Function*************************************************************

  Synopsis    [Proves difficult matches or finds distinguishing inputs.]

  Description [The incremental solver encodes the complete input cones of
  queried gates. Satisfying assignments supply extra simulation patterns.
  Only proofs in both polarities remove a signed arithmetic residual.]

***********************************************************************/
class ResidueSat
{
    Gia_Man_t * Graph;
    sat_solver * Sat = NULL;
    std::vector<int> Vars, Todo;
    word * Patterns;
    int Models = 0;
    bool Different = false;

    int Encode( int lit )
    {
        if ( !Sat ) Sat=sat_solver_new();
        Vars.resize(Gia_ManObjNum(Graph),-1);
        Todo.clear(); Todo.push_back(lit>>1);
        while ( !Todo.empty() )
        {
            int id=Todo.back();
            if ( Vars[id]>=0 ) { Todo.pop_back(); continue; }
            Gia_Obj_t * g=Gia_ManObj(Graph,id);
            if ( Gia_ObjIsAnd(g) )
            {
                int a=Gia_ObjFaninLit0(g,id), b=Gia_ObjFaninLit1(g,id);
                if ( Vars[a>>1]<0 ) { Todo.push_back(a>>1); continue; }
                if ( Vars[b>>1]<0 ) { Todo.push_back(b>>1); continue; }
                Vars[id]=sat_solver_addvar(Sat);
                sat_solver_add_and(Sat,Vars[id],Vars[a>>1],Vars[b>>1],a&1,b&1,0);
            }
            else
            {
                Vars[id]=sat_solver_addvar(Sat);
                if ( !id ) sat_solver_add_const(Sat,Vars[id],1);
            }
            Todo.pop_back();
        }
        return Abc_Var2Lit(Vars[lit>>1],lit&1);
    }
public:
    ResidueSat( Gia_Man_t * g, word * patterns ) : Graph(g), Patterns(patterns) {}
    ~ResidueSat() { if ( Sat ) sat_solver_delete(Sat); }
    bool HasPatterns() const { return Models!=0; }
    bool FoundDifference() const { return Different; }
    void AddModel( const std::vector<int> & model )
    {
        if ( Models>=64 || model.empty() || model[0]<0 ) return;
        for ( int i=0; i<(int)model.size(); i++ )
            if ( model[i] ) Patterns[i]|=word(1)<<Models;
        Models++;
    }
    int ReachCube( const std::vector<int> & cube, std::vector<int> & explanation )
    {
        if ( cube.empty() ) return l_Undef;
        std::vector<int> assumptions,shorter;
        std::map<int,int> byVar;
        for ( int l : cube )
        {
            int v=Encode(l); assumptions.push_back(v);
            byVar[v>>1]=l;
        }
        int result=sat_solver_solve(Sat,assumptions.data(),assumptions.data()+assumptions.size(),850,180000,0,0);
        if ( result==l_True )
        {
            std::vector<int> model(Gia_ManCiNum(Graph));
            for ( int i=0; i<(int)model.size(); i++ )
            {
                int v=Vars[Gia_ManCiIdToId(Graph,i)];
                model[i]=v>=0 && sat_solver_var_value(Sat,v);
            }
            AddModel(model);
        }
        if ( result!=l_False ) return result;
        int * core=NULL, count=sat_solver_final(Sat,&core);
        for ( int i=0; i<count; i++ )
        {
            auto it=byVar.find(core[i]>>1);
            if ( it!=byVar.end() ) explanation.push_back(it->second);
        }
        std::sort(explanation.begin(),explanation.end());
        explanation.erase(std::unique(explanation.begin(),explanation.end()),explanation.end());
        for ( int l : explanation ) shorter.push_back(Encode(l));
        if ( shorter.empty() || (shorter.size()<cube.size() &&
             sat_solver_solve(Sat,shorter.data(),shorter.data()+shorter.size(),250,60000,0,0)!=l_False) )
            explanation=cube;
        return result;
    }
    bool Excludes( int a, int b )
    {
        int x=Encode(a), y=Encode(b);
        int assumptions[]={x,y^1};
        return sat_solver_solve(Sat,assumptions,assumptions+2,400,100000,0,0)==l_False;
    }
    bool Prove( int a, int b )
    {
        Different=false;
        if ( Sat && sat_solver_nconflicts(Sat)>16000 )
        {
            sat_solver_delete(Sat); Sat=NULL; Vars.clear();
        }
        int x=Encode(a), y=Encode(b);
        lit ass[2]={x,y^1};
        bool proved=true;
        for ( int phase=0; phase<2; phase++ )
        {
            int res=sat_solver_solve(Sat,ass,ass+2,750,160000,0,0);
            if ( res==l_True )
            {
                Different=true;
                if ( Models<64 )
                {
                    for ( int j=0; j<Gia_ManCiNum(Graph); j++ )
                    {
                        int v=Vars[Gia_ManCiIdToId(Graph,j)];
                        if ( v>=0 && sat_solver_var_value(Sat,v) ) Patterns[j]|=word(1)<<Models;
                    }
                    Models++;
                }
                return false;
            }
            proved &= res==l_False;
            ass[0]^=1; ass[1]^=1;
        }
        return proved;
    }
};

/**Function*************************************************************

  Synopsis    [Computes an unsigned integer product for one lane of bit-parallel PI patterns.]

***********************************************************************/
class IntegerProduct
{
    std::vector<uint32_t> a, b, product;
public:
    explicit IntegerProduct( int nBits ) : a((nBits-1)/32+1), b(a.size()), product(2*a.size()) {}
    void Compute( const std::vector<word> & inputs, int lane )
    {
        int nBits=(int)inputs.size()/2, nLimbs=(int)a.size();
        std::fill(a.begin(),a.end(),0);
        std::fill(b.begin(),b.end(),0);
        std::fill(product.begin(),product.end(),0);
        for ( int i=0; i<nBits; i++ )
        {
            a[i>>5]|=(uint32_t)((inputs[i]>>lane)&1)<<(i&31);
            b[i>>5]|=(uint32_t)((inputs[nBits+i]>>lane)&1)<<(i&31);
        }
        for ( int i=0; i<nLimbs; i++ )
        {
            word carry=0;
            for ( int j=0; j<nLimbs; j++ )
            {
                word sum=(word)a[i]*b[j]+product[i+j]+carry;
                product[i+j]=(uint32_t)sum;
                carry=sum>>32;
            }
            product[i+nLimbs]=(uint32_t)carry;
        }
    }
    int Bit( int i ) const { return (product[i>>5]>>(i&31))&1; }
    int FirstMismatch( const std::vector<word> & outputs, int lane ) const
    {
        for ( int i=0; i<(int)outputs.size(); i++ )
            if ( (int)((outputs[i]>>lane)&1)!=Bit(i) ) return i;
        return -1;
    }
};

/**Function*************************************************************

  Synopsis    [Simulates the primary outputs on the supplied input words.]

***********************************************************************/
std::vector<word> SimulateOutputs( Gia_Man_t * p, const std::vector<word> & inputs )
{
    std::vector<word> sim=Simulate(p,&inputs), outputs(Gia_ManCoNum(p));
    for ( int i=0; i<(int)outputs.size(); i++ )
        outputs[i]=SimLiteral(sim,Gia_ObjFaninLit0p(p,Gia_ManCo(p,i)));
    return outputs;
}

} // namespace

/**Function*************************************************************

  Synopsis    [Checks each output against schoolbook unsigned multiplication.]

  Description [Uses 64 operand pairs, exhaustive through width three and
  including carry chains, single bits, alternating bits and random pairs
  at larger widths. Base-2^32 limbs cover the full input width. A sampled
  mismatch rejects the reference, while agreement certifies no output.]

***********************************************************************/
int Acec_MulCheckProduct( Gia_Man_t * pRef, int nBits )
{
    if ( !pRef || nBits<=0 || Gia_ManRegNum(pRef) || Gia_ManCiNum(pRef)%2 ||
         Gia_ManCiNum(pRef)/2!=nBits || Gia_ManCoNum(pRef)!=Gia_ManCiNum(pRef) )
    {
        Abc_Print(-1,"&mulmatch: unexpected interface on the constructed product.\n");
        return 0;
    }
    int width=Gia_ManCiNum(pRef);
    std::vector<word> inputs(width);
    word seed=ABC_CONST(0xc1f651c67c62c6e0);
    for ( int i=0; i<width; i++ )
    {
        int bit=i%nBits;
        bool second=i>=nBits;
        seed^=seed>>12; seed^=seed<<25; seed^=seed>>27;
        inputs[i]=seed*ABC_CONST(0x2545f4914f6cdd1d);
        if ( nBits<=3 )
        {
            inputs[i]=0;
            for ( int lane=0; lane<64; lane++ )
                inputs[i]|=(word)((lane>>i)&1)<<lane;
            continue;
        }
        // Lane zero is 0*0. The remaining seven exercise dense and sparse operands.
        unsigned directed=2u | ((unsigned)(second || bit==0)<<2) |
            ((unsigned)(!second || bit==0)<<3) | ((unsigned)(bit==nBits-1)<<4) |
            ((unsigned)((bit&1)==(int)second)<<5) | ((unsigned)(bit==0)<<6) |
            ((unsigned)(second ? bit==1 : bit!=nBits-1)<<7);
        inputs[i]=(inputs[i]&~(word)255) | directed;
    }
    std::vector<word> outputs=SimulateOutputs(pRef,inputs);
    IntegerProduct product(nBits);
    for ( int lane=0; lane<64; lane++ )
    {
        product.Compute(inputs,lane);
        int bit=product.FirstMismatch(outputs,lane);
        if ( bit>=0 )
        {
            Abc_Print(-1,"&mulmatch: reference disagrees with integer multiplication at bit %d on test vector %d.\n",bit,lane);
            return 0;
        }
    }
    return 1;
}

/**Function*************************************************************

  Synopsis    [Justifies rare target signals to diversify matching patterns.]

***********************************************************************/
void Acec_MulRarePatterns( Gia_Man_t * p, word * pInputs, int nWords )
{
    std::vector<word> scores=Simulate(p);
    RarePatterns generator(p);
    for ( int w=0; w<nWords; w++ )
    {
        std::vector<word> inputs=generator.Generate(scores);
        std::copy(inputs.begin(),inputs.end(),pInputs+(size_t)w*inputs.size());
        std::vector<word> sim=Simulate(p,&inputs);
        for ( size_t i=0; i<scores.size(); i++ )
            if ( !Canon(scores[i]) && sim[i]!=scores[i] ) scores[i]=1;
    }
}

/**Function*************************************************************

  Synopsis    [Checks arithmetic bit pairs on a shared Boolean boundary.]

  Description [Stopping at a previously selected cut treats its signals as
  independent. Only a proof in this overapproximation certifies the original
  pair. The solver receives adjacent output pairs and its own wall limit.]

***********************************************************************/
static int Acec_MulCheckPairs( Gia_Man_t * p, const int * pPairs, int nLits,
                               const char * pCut, int nCut, int nMillis, char * pMatches, int * pModel=NULL, int fixed0=-1, int fixed1=-1 )
{
    if ( nLits<=0 || (nLits&1) ) return -1;
    if ( pMatches ) std::fill(pMatches,pMatches+nLits/2,0);
    if ( !p || !pPairs || nMillis<=0 || nCut<0 || (nCut && !pCut) ) return -1;
    abctime start=Abc_Clock();
    int last=0;
    for ( int j=0; j<nLits; j++ )
    {
        if ( (unsigned)pPairs[j]/2 >= (unsigned)Gia_ManObjNum(p) ||
             Gia_ObjIsCo(Gia_ManObj(p,pPairs[j]>>1)) ) return -1;
        last=std::max(last,pPairs[j]>>1);
    }
    std::vector<char> used((size_t)last+1);
    std::vector<int> map(last+1);
    for ( int j=0; j<nLits; j++ ) used[(unsigned)pPairs[j]/2]=1;
    auto fixed=[&](int i)
    {
        if ( fixed0>=0 && (fixed0>>1)==i ) return 1-(fixed0&1);
        if ( fixed1>=0 && (fixed1>>1)==i ) return 1-(fixed1&1);
        return -1;
    };
    auto leaf=[&](int i) { return (i<nCut && pCut[i]) || fixed(i)>=0; };
    for ( int i=last; i>0; i-- )
    {
        Gia_Obj_t * o=Gia_ManObj(p,i);
        if ( !used[i] || leaf(i) || !Gia_ObjIsAnd(o) ) continue;
        if ( Gia_ObjIsMux(p,o) ) used[Gia_ObjFaninId2(p,i)]=1;
        used[Gia_ObjFaninId0(o,i)]=used[Gia_ObjFaninId1(o,i)]=1;
    }
    Gia_Man_t * aig=Gia_ManStart(std::max(16,last/3));
    Gia_ManHashStart(aig);
    if ( !nCut && fixed0<0 && fixed1<0 )
    {
        for ( int j=0; j<Gia_ManCiNum(p); j++ )
        {
            int id=Gia_ManCiIdToId(p,j), lit=Gia_ManAppendCi(aig);
            if ( id<=last ) map[id]=lit;
        }
    }
    else
        for ( int i=1; i<=last; i++ )
            if ( used[i] && (leaf(i) || Gia_ObjIsCi(Gia_ManObj(p,i))) )
                map[i]=fixed(i)>=0 ? fixed(i) : Gia_ManAppendCi(aig);
    for ( int i=1; i<=last; i++ )
    {
        if ( !used[i] || map[i] || leaf(i) ) continue;
        Gia_Obj_t * o=Gia_ManObj(p,i);
        map[i]=CopyGate(aig,p,o,i,map);
    }
    for ( int j=0; j<nLits; j++ ) Gia_ManAppendCo(aig,map[pPairs[j]>>1]^(pPairs[j]&1));
    Gia_ManHashStop(aig);
    Cec_ParCec_t pars;
    Cec_ManCecSetDefaultParams(&pars);
    pars.fSilent=1; pars.nBTLimit=300;
    Cec_ParLimit_t limit={};
    limit.TimeToStop=start+((abctime)nMillis*CLOCKS_PER_SEC)/1000;
    Gia_Man_t * reduced=NULL;
    int result=Cec_ManVerifyWithLimits(aig,&pars,&limit,pMatches ? &reduced : NULL);
    if ( pModel && !nCut && fixed0<0 && fixed1<0 && !result && aig->pCexComb && aig->pCexComb->nPis==Gia_ManCiNum(p) )
        for ( int j=0; j<Gia_ManCiNum(p); j++ ) pModel[j]=Abc_InfoHasBit(aig->pCexComb->pData,j);
    if ( pMatches && result==1 ) std::fill(pMatches,pMatches+nLits/2,1);
    if ( reduced && Gia_ManCoNum(reduced)==nLits )
        for ( int k=0; k<nLits; k+=2 )
            pMatches[k/2]=Gia_ObjFaninLit0p(reduced,Gia_ManCo(reduced,k))==
                          Gia_ObjFaninLit0p(reduced,Gia_ManCo(reduced,k+1));
    if ( reduced ) Gia_ManStop(reduced);
    Gia_ManStop(aig);
    return result;
}

/**Function*************************************************************

  Synopsis    [Checks equivalence on a cut with the given time budget.]

***********************************************************************/
int Acec_MulCheckLocal( Gia_Man_t * p, const int * pairs, int nLits, const char * cut, int nCut, int ms )
{
    return Acec_MulCheckPairs(p,pairs,nLits,cut,nCut,ms,NULL);
}

#ifdef ABC_USE_CUDD
/**Function*************************************************************

  Synopsis    [Proves a local carry identity by ordered decision diagrams.]

  Description [Two lookahead expressions can have very different AND
  trees. Treat their common frontier as independent variables and order
  the two final rows by bit position. An exhausted BDD allocation leaves
  the identity open for SAT.]

***********************************************************************/
static bool Acec_MulCarryBdd( Gia_Man_t * p, int a, int b, const std::vector<char> & cut,
                              const std::vector<int> & rank, bool reverse, abctime stop )
{
    if ( a==b || a==(b^1) ) return a==b;
    int last=std::max(a,b)>>1;
    std::vector<char> side(last+1);
    std::vector<int> gates,leaves;
    std::priority_queue<int> todo;
    auto add=[&](int id,int color)
    {
        if ( !side[id] ) todo.push(id);
        side[id]|=color;
    };
    add(a>>1,1); add(b>>1,2);
    while ( !todo.empty() )
    {
        int id=todo.top(); todo.pop();
        if ( !id ) continue;
        Gia_Obj_t * obj=Gia_ManObj(p,id);
        if ( (id<(int)cut.size() && cut[id]) || side[id]==3 || !Gia_ObjIsAnd(obj) || gates.size()>=10000 )
        {
            leaves.push_back(id);
            if ( leaves.size()>700 ) return false;
            continue;
        }
        gates.push_back(id);
        add(Gia_ObjFaninId0(obj,id),side[id]); add(Gia_ObjFaninId1(obj,id),side[id]);
    }
    std::sort(leaves.begin(),leaves.end(),[&](int x,int y)
    {
        int rx=x<(int)rank.size() ? rank[x] : 0, ry=y<(int)rank.size() ? rank[y] : 0;
        return rx==ry ? x<y : reverse ? rx<ry : rx>ry;
    });
    DdManager * dd=Cudd_Init((unsigned)leaves.size(),0,32,4096,24000000);
    if ( !dd ) return false;
    std::vector<DdNode *> value(last+1);
    value[0]=Cudd_Not(Cudd_ReadOne(dd));
    for ( int j=0; j<(int)leaves.size(); j++ ) value[leaves[j]]=Cudd_bddIthVar(dd,j);
    auto lit=[&](int v) { return Cudd_NotCond(value[v>>1],v&1); };
    bool done=true;
    for ( auto it=gates.rbegin(); it!=gates.rend(); ++it )
    {
        int id=*it;
        Gia_Obj_t * obj=Gia_ManObj(p,id);
        if ( Abc_Clock()>=stop || Cudd_ReadKeys(dd)>100000 ) { done=false; break; }
        DdNode * node=Cudd_bddAndLimit(dd,lit(Gia_ObjFaninLit0(obj,id)),lit(Gia_ObjFaninLit1(obj,id)),20000);
        if ( !node ) { done=false; break; }
        Cudd_Ref(node); value[id]=node;
    }
    bool equal=done && lit(a)==lit(b);
    Cudd_Quit(dd);
    return equal;
}
#endif

/**Function*************************************************************

  Synopsis    [Selects an arithmetic construction by its unmatched cones.]

  Description [Only simulations influence the selection. All root vectors
  implement the prescribed product. The final CEC operates on the full AIGs.]

***********************************************************************/
int Acec_MulSelect( Gia_Man_t * pTarget, Gia_Man_t * pCand, Vec_Wec_t * vRoots, Vec_Wec_t * vAlternates, int fVerbose )
{
    std::vector<word> t = Simulate(pTarget), r = Simulate(pCand);
    std::unordered_map<word,int> ids;
    std::vector<int> tc(t.size(),-1), rc(r.size(),-1), active(r.size(),-1);
    int i, j, k, lit, chosen = 0;
    Gia_Obj_t * obj;
    Gia_ManForEachAnd( pTarget, obj, i )
    {
        word key = Canon(t[i]);
        if ( key ) tc[i] = ids.emplace(key,i).first->second;
    }
    Gia_ManForEachAnd( pCand, obj, i )
    {
        auto it = ids.find(Canon(r[i]));
        if ( it != ids.end() ) rc[i] = it->second;
    }
    std::vector<int> shared(t.size(),-1);
    double best = -1;
    int nOuts = Gia_ManCoNum(pTarget);
    std::vector<std::vector<double>> ranks;
    std::vector<double> ta, ra;
    Vec_Int_t * roots;
    if ( !Vec_WecSize(vRoots) || !nOuts ) return -1;
    Vec_WecForEachLevel( vRoots, roots, k )
    {
        if ( Vec_IntSize(roots) != nOuts ) return -1;
        if ( k && !SameProductSignatures(r,Vec_IntArray(Vec_WecEntry(vRoots,0)),Vec_IntArray(roots),nOuts) )
            return -1;
        Vec_IntForEachEntry( roots, lit, j ) active[lit>>1] = k;
        Gia_ManForEachAndReverse( pCand, obj, i )
        {
            if ( active[i] != k ) continue;
            active[Gia_ObjFaninId0(obj,i)] = active[Gia_ObjFaninId1(obj,i)] = k;
            if ( rc[i] >= 0 ) shared[rc[i]] = k;
        }
        double cost = ConeCost(pTarget,tc,shared,NULL,k,ta) + ConeCost(pCand,rc,shared,&active,k,ra);
        ranks.emplace_back();
        for ( int o = 0; o < nOuts; o++ )
            ranks.back().push_back(ta[Gia_ObjFaninId0p(pTarget,Gia_ManCo(pTarget,o))]+ra[Vec_IntEntry(roots,o)>>1]);
        if ( fVerbose > 1 ) Abc_Print(1,"  construction %2d : %.0f\n",k,cost);
        if ( best < 0 || cost < best ) { best = cost; chosen = k; }
    }
    // Each construction implements every product bit. Selectively changing
    // the source of an individual PO therefore needs no equivalence assumption.
    Vec_Int_t * mixed = Vec_IntAlloc(nOuts);
    int changed = 0;
    for ( int o = 0; o < nOuts; o++ )
    {
        int pick = chosen;
        for ( k = 0; k < (int)ranks.size(); k++ )
            if ( ranks[k][o] < ranks[pick][o] ) pick = k;
        if ( ranks[pick][o] >= 0.72*ranks[chosen][o] ) pick = chosen;
        Vec_IntPush(mixed,Vec_IntEntry(Vec_WecEntry(vRoots,pick),o));
        changed += pick != chosen;
    }
    if ( changed )
    {
        Vec_Int_t * save = Vec_WecPushLevel(vRoots);
        Vec_IntAppend(save,mixed);
        chosen = Vec_WecSize(vRoots)-1;
    }
    // When several schedules explain different portions of the same
    // product, keep other complete arithmetic cones for the final cut proof.
    // Only the selected product bit is exposed on the returned reference.
    if ( vAlternates && nOuts >= 32 )
    {
        int nRanks = (int)ranks.size();
        std::vector<Vec_Int_t *> alternatives;
        for ( int a = 0; a < 3; a++ ) alternatives.push_back(Vec_WecPushLevel(vAlternates));
        for ( int o = 0; o < nOuts; o++ )
        {
            std::vector<int> order(nRanks), lits(1,Vec_IntEntry(Vec_WecEntry(vRoots,chosen),o));
            for ( int j = 0; j < nRanks; j++ ) order[j] = j;
            std::stable_sort(order.begin(),order.end(),[&](int a,int b) { return ranks[a][o] < ranks[b][o]; });
            for ( int j : order )
            {
                int l = Vec_IntEntry(Vec_WecEntry(vRoots,j),o);
                if ( std::find(lits.begin(),lits.end(),l) == lits.end() ) lits.push_back(l);
                if ( lits.size() == alternatives.size()+1 ) break;
            }
            for ( int j = 0; j < (int)alternatives.size(); j++ )
                Vec_IntPush(alternatives[j],j+1 < (int)lits.size() ? lits[j+1] : lits[0]);
        }
    }
    Vec_IntFree(mixed);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: individualized %d of %d product bits.\n",changed,nOuts);
    return chosen;
}

namespace AcecMulCut {

const int CutInputs = 32;
struct Gate { int Type, A, B, C; };

class LocalCut
{
    Gia_Man_t * Target;
    Gia_Man_t * Ref;
    std::vector<int> Nearby, Fringe, Mark[2], Copy[2], Leaves, WindowId, WindowStamp, WindowDepth;
    int WindowEpoch = 0, WindowGates = 0;
    std::vector<Gate> Gates;
    sat_solver * Sat = NULL;
    int Stamp = 0;
    bool PrimaryOnly = false;
    bool Valid = false;

    void Reach( int id, int depth )
    {
        Fringe.clear();
        Fringe.push_back(id);
        Nearby[id] = Stamp;
        size_t first = 0, last = 1;
        auto visit = [&](int fanin)
        {
            if ( Nearby[fanin] == Stamp ) return;
            Nearby[fanin] = Stamp;
            Fringe.push_back(fanin);
        };
        // A deep first fanin must leave room for the other immediate fanins
        // of the cell. Their shared cut is usually only a few levels away.
        for ( int d = 1; d < depth && first < last && Fringe.size() < 192; d++ )
        {
            for ( ; first < last && Fringe.size() < 192; first++ )
            {
                int i = Fringe[first];
                Gia_Obj_t * obj = Gia_ManObj(Target,i);
                if ( !Gia_ObjIsAnd(obj) ) continue;
                visit(Gia_ObjFaninId0(obj,i)); visit(Gia_ObjFaninId1(obj,i));
                if ( Gia_ObjIsMux(Target,obj) ) visit(Gia_ObjFaninId2(Target,i));
            }
            last = Fringe.size();
        }
    }
    int Leaf( int id )
    {
        int pos = 0;
        while ( pos < (int)Leaves.size() && Leaves[pos] != id ) pos++;
        if ( pos == CutInputs ) { Valid = false; return 0; }
        if ( pos == (int)Leaves.size() ) Leaves.push_back(id);
        return 2*(pos+1);
    }
    int Build( int side, int lit, int depth, bool root = false )
    {
        int id = lit>>1;
        if ( !Valid || id == 0 ) return lit & 1;
        if ( Mark[side][id] == Stamp ) return Copy[side][id] ^ (lit & 1);
        Gia_Man_t * p = side ? Ref : Target;
        Gia_Obj_t * obj = Gia_ManObj(p,id);
        int res = -1;
        if ( !root && side && Map[id] >= 0 && ((!PrimaryOnly && Nearby[Map[id]>>1] == Stamp) || Gia_ObjIsCi(obj)) )
            res = Leaf(Map[id]>>1) ^ (Map[id]&1);
        if ( !root && !side && (Gia_ObjIsCi(obj) || std::find(Leaves.begin(),Leaves.end(),id) != Leaves.end()) )
            res = Leaf(id);
        if ( res < 0 )
        {
            if ( depth == 0 || Gates.size() >= 120 || !Gia_ObjIsAnd(obj) )
            {
                Valid = false;
                return 0;
            }
            Gate g = {Gia_ObjIsMux(p,obj) ? 2 : Gia_ObjIsXor(obj) ? 1 : 0,0,0,0};
            g.A = Build(side,Gia_ObjFaninLit0(obj,id),depth-1);
            g.B = Build(side,Gia_ObjFaninLit1(obj,id),depth-1);
            if ( g.Type == 2 ) g.C = Build(side,Gia_ObjFaninLit2(p,id),depth-1);
            res = 2*(CutInputs+1+(int)Gates.size());
            Gates.push_back(g);
        }
        Copy[side][id] = res;
        Mark[side][id] = Stamp;
        return res ^ (lit & 1);
    }
    int WindowVar( int id )
    {
        if ( !id ) return 0;
        if ( WindowStamp[id] != WindowEpoch )
        {
            WindowStamp[id] = WindowEpoch; WindowDepth[id] = 0;
            WindowId[id] = sat_solver_addvar(Sat);
        }
        return WindowId[id];
    }
    void Constrain( int id, int depth )
    {
        Gia_Obj_t * obj = Gia_ManObj(Target,id);
        if ( !depth || !Gia_ObjIsAnd(obj) || WindowGates >= 300 ) return;
        int out = WindowVar(id);
        if ( WindowDepth[id] >= depth ) return;
        bool fresh = !WindowDepth[id];
        WindowDepth[id] = depth;
        int a = Gia_ObjFaninLit0(obj,id), b = Gia_ObjFaninLit1(obj,id);
        int va = WindowVar(a>>1), vb = WindowVar(b>>1);
        if ( fresh )
        {
            WindowGates++;
            if ( Gia_ObjIsMux(Target,obj) )
            {
                int c = Gia_ObjFaninLit2(Target,id);
                sat_solver_add_mux(Sat,out,WindowVar(c>>1),vb,va,c&1,b&1,a&1,0);
            }
            else if ( Gia_ObjIsXor(obj) ) sat_solver_add_xor(Sat,out,va,vb,(a^b)&1);
            else sat_solver_add_and(Sat,out,va,vb,a&1,b&1,0);
        }
        Constrain(a>>1,depth-1); Constrain(b>>1,depth-1);
        if ( Gia_ObjIsMux(Target,obj) ) Constrain(Gia_ObjFaninId2(Target,id),depth-1);
    }
public:
    // Positive reference object -> equivalent phased target literal.
    std::vector<int> Map;
    LocalCut( Gia_Man_t * t, Gia_Man_t * r ) : Target(t), Ref(r), Nearby(Gia_ManObjNum(t)), Map(Gia_ManObjNum(r),-1)
    {
        WindowId.resize(Gia_ManObjNum(t)); WindowStamp.resize(Gia_ManObjNum(t)); WindowDepth.resize(Gia_ManObjNum(t));
        Mark[0].resize(Gia_ManObjNum(t)); Mark[1].resize(Gia_ManObjNum(r));
        Copy[0].resize(Gia_ManObjNum(t)); Copy[1].resize(Gia_ManObjNum(r));
        for ( int i = 0; i < Gia_ManCiNum(r); i++ ) Map[Gia_ManCiIdToId(r,i)] = 2*Gia_ManCiIdToId(t,i);
        Map[0] = 0;
    }
    ~LocalCut() { if ( Sat ) sat_solver_delete(Sat); }
    bool ProveSat( int r, int t, bool window )
    {
        if ( !Sat ) Sat = sat_solver_new();
        else sat_solver_restart(Sat);
        int var = CutInputs+1;
        sat_solver_setnvars(Sat,var+(int)Gates.size());
        sat_solver_add_const(Sat,0,1);
        for ( Gate g : Gates )
        {
            if ( g.Type == 0 ) sat_solver_add_and(Sat,var,g.A>>1,g.B>>1,g.A&1,g.B&1,0);
            else if ( g.Type == 1 ) sat_solver_add_xor(Sat,var,g.A>>1,g.B>>1,(g.A^g.B)&1);
            else sat_solver_add_mux(Sat,var,g.C>>1,g.B>>1,g.A>>1,g.C&1,g.B&1,g.A&1,0);
            var++;
        }
        if ( window )
        {
            WindowEpoch++; WindowGates = 0;
            for ( int i = 0; i < (int)Leaves.size(); i++ )
            {
                int id = Leaves[i];
                WindowStamp[id] = WindowEpoch; WindowId[id] = i+1; WindowDepth[id] = 0;
            }
            // Each constraint is an actual target gate on a previously justified
            // boundary. Unexpanded fanins remain free, a sound relaxation.
            for ( int id : Leaves ) Constrain(id,5);
        }
        lit assumptions[2] = {r,t^1};
        if ( sat_solver_solve(Sat,assumptions,assumptions+2,60,0,0,0) != l_False ) return false;
        assumptions[0] ^= 1;
        assumptions[1] ^= 1;
        return sat_solver_solve(Sat,assumptions,assumptions+2,60,0,0,0) == l_False;
    }
    bool Prove( int refId, int targetLit, bool primaryOnly = false )
    {
        static const word vars[6] = {ABC_CONST(0xaaaaaaaaaaaaaaaa),ABC_CONST(0xcccccccccccccccc),
            ABC_CONST(0xf0f0f0f0f0f0f0f0),ABC_CONST(0xff00ff00ff00ff00),
            ABC_CONST(0xffff0000ffff0000),ABC_CONST(0xffffffff00000000)};
        Stamp++; Valid = true; Gates.clear(); Leaves.clear();
        PrimaryOnly = primaryOnly;
        if ( !PrimaryOnly ) Reach(targetLit>>1,11);
        int r = Build(1,2*refId,14,true), t = Build(0,targetLit,14,true);
        if ( !Valid ) return false;
        if ( Leaves.size() > 9 ) return ProveSat(r,t,!primaryOnly);
        std::vector<word> tt(CutInputs+1+Gates.size());
        auto read = [&](int l) { return (l & 1) ? ~tt[l>>1] : tt[l>>1]; };
        for ( int i = 0; i < std::min(6,(int)Leaves.size()); i++ ) tt[i+1] = vars[i];
        for ( int w = 0; w < (1 << std::max(0,(int)Leaves.size()-6)); w++ )
        {
            for ( int i = 6; i < (int)Leaves.size(); i++ ) tt[i+1] = (w & (1 << (i-6))) ? ~(word)0 : 0;
            int n = CutInputs+1;
            for ( Gate g : Gates )
            {
                word x = read(g.A), y = read(g.B);
                tt[n++] = g.Type == 2 ? (read(g.C)&y) | (~read(g.C)&x) : g.Type ? x^y : x&y;
            }
            if ( read(r) != read(t) ) return !primaryOnly && ProveSat(r,t,true);
        }
        return true;
    }
};

/**Function*************************************************************

  Synopsis    [Tests alternative small boundaries of an arithmetic cell.]

  Description [Taking the first matching gate on each path can cut through
  a factored majority on one side and hide one of the three operands.
  Expanding a few such gates exposes a common cell boundary. Both graphs
  must evaluate to the same truth table on independent boundary bits.]

***********************************************************************/
class CellCuts
{
    Gia_Man_t * Graph[2];
    const std::vector<int> & Map;
    std::vector<int> Mark[2];
    std::vector<word> Truth[2];
    int Epoch = 0, Work = 0;

    int Fanins( int side, int id, int * args, int & type )
    {
        Gia_Man_t * p = Graph[side];
        Gia_Obj_t * obj = Gia_ManObj(p,id), * x, * y;
        if ( !Gia_ObjIsAnd(obj) ) return 0;
        args[0] = Gia_ObjFaninLit0(obj,id); args[1] = Gia_ObjFaninLit1(obj,id);
        if ( Gia_ObjIsMux(p,obj) ) { type = 2; args[2] = Gia_ObjFaninLit2(p,id); return 3; }
        if ( Gia_ObjIsXor(obj) ) { type = 1; return 2; }
        if ( Gia_ObjRecognizeExor(obj,&x,&y) )
        {
            type = 1; args[0] = Gia_Obj2Lit(p,x); args[1] = Gia_Obj2Lit(p,y);
            return 2;
        }
        type = 0;
        return 2;
    }
    bool Evaluate( int side, int lit, int depth, word & value )
    {
        int id = lit>>1;
        if ( Mark[side][id] != Epoch )
        {
            if ( !depth || ++Work > 40 ) return false;
            int args[3], type, count = Fanins(side,id,args,type);
            if ( !count ) return false;
            word v[3];
            for ( int j = 0; j < count; j++ )
                if ( !Evaluate(side,args[j],depth-1,v[j]) ) return false;
            Truth[side][id] = type == 2 ? (v[2]&v[1]) | (~v[2]&v[0]) : type ? v[0]^v[1] : v[0]&v[1];
            Mark[side][id] = Epoch;
        }
        value = lit&1 ? ~Truth[side][id] : Truth[side][id];
        return true;
    }
    bool Test( const std::vector<int> & leaves, int ref, int target )
    {
        static const word vars[4] = {ABC_CONST(0xaaaaaaaaaaaaaaaa),ABC_CONST(0xcccccccccccccccc),
                                    ABC_CONST(0xf0f0f0f0f0f0f0f0),ABC_CONST(0xff00ff00ff00ff00)};
        for ( int id : leaves ) if ( Map[id] < 0 ) return false;
        Epoch++; Work = 0;
        for ( int side = 0; side < 2; side++ ) { Mark[side][0] = Epoch; Truth[side][0] = 0; }
        for ( int j = 0; j < (int)leaves.size(); j++ )
        {
            int r = leaves[j], t = Map[r]>>1;
            if ( Mark[0][t] != Epoch ) { Mark[0][t] = Epoch; Truth[0][t] = vars[j]; }
            Mark[1][r] = Epoch; Truth[1][r] = Map[r]&1 ? ~Truth[0][t] : Truth[0][t];
        }
        word a, b;
        return Evaluate(0,target,12,a) && Evaluate(1,2*ref,12,b) && a == b;
    }
public:
    CellCuts( Gia_Man_t * t, Gia_Man_t * r, const std::vector<int> & map ) : Graph{t,r}, Map(map)
    {
        for ( int k = 0; k < 2; k++ )
        {
            Mark[k].resize(Gia_ManObjNum(Graph[k]));
            Truth[k].resize(Mark[k].size());
        }
    }
    bool Prove( int ref, int target )
    {
        std::vector<std::vector<int>> queue(1,std::vector<int>(1,ref));
        std::set<std::vector<int>> seen;
        for ( size_t pos = 0; pos < queue.size() && pos < 36; pos++ )
        {
            std::vector<int> current = queue[pos];
            if ( pos && Test(current,ref,target) ) return true;
            for ( int id : current )
            {
                int args[3], type, n = Fanins(1,id,args,type);
                if ( !n ) continue;
                std::vector<int> next;
                for ( int x : current ) if ( x != id ) next.push_back(x);
                for ( int j = 0; j < n; j++ ) if ( args[j]>>1 ) next.push_back(args[j]>>1);
                std::sort(next.begin(),next.end());
                next.erase(std::unique(next.begin(),next.end()),next.end());
                if ( next.size() <= 4 && seen.insert(next).second ) queue.push_back(std::move(next));
            }
        }
        return false;
    }
};

/**Function*************************************************************

  Synopsis    [Keeps alternative implementations justified by earlier proofs.]

  Description [A target gate and an arithmetic gate may have very different
  fanin cones. Keeping their proven equality as a SAT lemma lets later cells
  use either derivation at a cut boundary.]

***********************************************************************/
class Equalities
{
    std::vector<int> Head;
    struct Edge { int Lit, Next; };
    std::vector<Edge> Edges;
    void OneWay( int a, int b )
    {
        int id = a>>1, value = b^(a&1);
        if ( id >= (int)Head.size() ) Head.resize(id+1,-1);
        int count = 0;
        for ( int j = Head[id]; j >= 0; j = Edges[j].Next )
        {
            if ( Edges[j].Lit == value || ++count >= 4 ) return;
        }
        Edges.push_back({value,Head[id]});
        Head[id] = (int)Edges.size()-1;
    }
public:
    void Add( int a, int b )
    {
        if ( a == b ) return;
        OneWay(a,b); OneWay(b,a);
    }
    template<class F> void Visit( int id, F fn ) const
    {
        if ( id >= (int)Head.size() ) return;
        for ( int j = Head[id]; j >= 0; j = Edges[j].Next ) fn(Edges[j].Lit);
    }
};

/**Function*************************************************************

  Synopsis    [Certifies proposed correspondences on the shared AIG.]

  Description [Local cuts can lose correlations between Booth selectors.
  Both polarities of a proposed equality must be UNSAT in the original
  primary-input space. The incremental solver encodes only requested
  cones and shares their already certified implementations.]

***********************************************************************/
class ConeSat
{
    Gia_Man_t * Gia;
    const Equalities & Known;
    sat_solver * Sat = NULL;
    std::vector<int> Vars, Stack;
    int Limit, Queries = 0;
    int Encode( int lit )
    {
        int root = lit>>1;
        if ( Vars.size() < (size_t)Gia_ManObjNum(Gia) ) Vars.resize(Gia_ManObjNum(Gia),-1);
        Stack.clear();
        Stack.push_back(root);
        int added = 0;
        while ( !Stack.empty() )
        {
            int i = Stack.back();
            if ( Vars[i] >= 0 ) { Stack.pop_back(); continue; }
            if ( added >= 256 ) return -1;
            Gia_Obj_t * obj = Gia_ManObj(Gia,i);
            if ( Gia_ObjIsAnd(obj) )
            {
                int a=Gia_ObjFaninLit0(obj,i), b=Gia_ObjFaninLit1(obj,i);
                if ( Vars[a>>1] < 0 ) { Stack.push_back(a>>1); continue; }
                if ( Vars[b>>1] < 0 ) { Stack.push_back(b>>1); continue; }
                Vars[i]=sat_solver_addvar(Sat);
                // The shared working AIG uses ordinary two-input ANDs only.
                sat_solver_add_and(Sat,Vars[i],Vars[a>>1],Vars[b>>1],a&1,b&1,0);
            }
            else if ( Gia_ObjIsCi(obj) ) Vars[i]=sat_solver_addvar(Sat);
            else
            {
                if ( i!=0 ) return -1;
                Vars[i]=sat_solver_addvar(Sat);
                sat_solver_add_const(Sat,Vars[i],1);
            }
            Known.Visit(i,[&](int alt)
            {
                if ( (alt>>1) < (int)Vars.size() && Vars[alt>>1] >= 0 )
                    sat_solver_add_buffer(Sat,Vars[i],Vars[alt>>1],alt&1);
            });
            added++;
            Stack.pop_back();
        }
        return Abc_Var2Lit(Vars[root],lit&1);
    }
public:
    ConeSat( Gia_Man_t * p, int budget, const Equalities & known ) : Gia(p), Known(known), Limit(budget) {}
    ~ConeSat() { if ( Sat ) sat_solver_delete(Sat); }
    bool Prove( int a, int b )
    {
        if ( a == b ) return true;
        if ( a == (b^1) ) return false;
        if ( !Sat ) Sat=sat_solver_new();
        if ( Queries >= 240 || sat_solver_nconflicts(Sat) >= Limit ) return false;
        Queries++;
        int x=Encode(a);
        if ( x < 0 ) return false;
        int y=Encode(b);
        if ( y < 0 ) return false;
        lit assumptions[2]={x,y^1};
        if ( sat_solver_solve(Sat,assumptions,assumptions+2,40,3000,0,260000) != l_False ) return false;
        assumptions[0]^=1; assumptions[1]^=1;
        return sat_solver_solve(Sat,assumptions,assumptions+2,40,3000,0,260000) == l_False;
    }
};

/**Function*************************************************************

  Synopsis    [Cancels identical leaves of differently associated XOR cones.]

  Description [The two phases and the symmetric difference determine the
  miter exactly. An oversized subexpression remains a single leaf. This
  keeps wide parity cones bounded without making any assumption about them.]

***********************************************************************/
class XorFrontier
{
    Gia_Man_t * Gia;
    struct Form
    {
        std::vector<int> Terms;
        int Phase = 0;
        bool Ready = false;
    };
    std::vector<Form> Forms;

    void Derive( int id )
    {
        Form & f = Forms[id];
        if ( f.Ready ) return;
        f.Ready = true;
        if ( !id ) return;
        Gia_Obj_t * obj = Gia_ManObj(Gia,id), * a, * b;
        if ( Gia_ObjRecognizeExor(obj,&a,&b) )
        {
            int l = Gia_Obj2Lit(Gia,a), r = Gia_Obj2Lit(Gia,b);
            Derive(l>>1); Derive(r>>1);
            const Form & x = Forms[l>>1], & y = Forms[r>>1];
            if ( x.Terms.size()+y.Terms.size() <= 96 )
            {
                f.Phase = x.Phase ^ y.Phase ^ ((l^r)&1);
                std::set_symmetric_difference(x.Terms.begin(),x.Terms.end(),y.Terms.begin(),y.Terms.end(),std::back_inserter(f.Terms));
                return;
            }
        }
        f.Terms.push_back(id);
    }
    int Build( std::vector<int> terms, int phase )
    {
        if ( terms.empty() ) return phase;
        for ( int & t : terms ) t *= 2;
        while ( terms.size() > 1 )
        {
            size_t count = 0;
            for ( size_t i = 0; i < terms.size(); i += 2 )
                terms[count++] = i+1 < terms.size() ? Gia_ManHashXor(Gia,terms[i],terms[i+1]) : terms[i];
            terms.resize(count);
        }
        return terms[0] ^ phase;
    }
public:
    explicit XorFrontier( Gia_Man_t * p ) : Gia(p) {}
    bool Cancel( int & a, int & b )
    {
        Forms.resize(Gia_ManObjNum(Gia));
        Derive(a>>1); Derive(b>>1);
        const Form & x = Forms[a>>1], & y = Forms[b>>1];
        if ( x.Terms.size()+y.Terms.size() <= 2 ) return false;
        std::vector<int> left,right;
        std::set_difference(x.Terms.begin(),x.Terms.end(),y.Terms.begin(),y.Terms.end(),std::back_inserter(left));
        if ( left.size() == x.Terms.size() ) return false;
        std::set_difference(y.Terms.begin(),y.Terms.end(),x.Terms.begin(),x.Terms.end(),std::back_inserter(right));
        int phase = (a^b)&1;
        phase ^= x.Phase ^ y.Phase;
        a = Build(std::move(left),phase);
        b = Build(std::move(right),0);
        return true;
    }
};

/**Function*************************************************************

  Synopsis    [Uses exact XOR equations implied by certified correspondences.]

  Description [A prefix carry can occur inside different XOR groupings on
  the two sides. Each recognized XOR and each previously established
  equality contributes a linear equation over GF(2). Sparse elimination
  isolates common carries even when neither side contains the same XOR
  subexpression. A bounded reduction may abandon an equation.]

***********************************************************************/
class ParityBasis
{
    Gia_Man_t * Gia;
    struct Equation
    {
        std::vector<int> Right;
        int Phase = -1;
    };
    std::vector<Equation> Basis;
    void Extend()
    {
        int old = (int)Basis.size();
        Basis.resize(Gia_ManObjNum(Gia));
        for ( int id = old; id < (int)Basis.size(); id++ )
        {
            Gia_Obj_t * a, * b;
            if ( !Gia_ObjRecognizeExor(Gia_ManObj(Gia,id),&a,&b) ) continue;
            int x = Gia_Obj2Lit(Gia,a), y = Gia_Obj2Lit(Gia,b);
            Basis[id].Phase = (x^y)&1;
            x >>= 1; y >>= 1;
            if ( x == y ) continue;
            if ( x > y ) std::swap(x,y);
            if ( x ) Basis[id].Right.push_back(x);
            if ( y ) Basis[id].Right.push_back(y);
        }
    }
    bool Reduce( int a, int b, std::vector<int> & fixed, int & phase )
    {
        Extend();
        phase = (a^b)&1;
        a >>= 1; b >>= 1;
        if ( a == b ) return true;
        std::vector<int> todo, scratch;
        if ( a > b ) std::swap(a,b);
        if ( a ) todo.push_back(a);
        if ( b ) todo.push_back(b);
        int steps = 0;
        while ( !todo.empty() )
        {
            int id = todo.back();
            todo.pop_back();
            const Equation & eq = Basis[id];
            if ( eq.Phase < 0 )
            {
                fixed.push_back(id);
                continue;
            }
            if ( ++steps > 190 || todo.size()+fixed.size()+eq.Right.size() > 100 ) return false;
            phase ^= eq.Phase;
            scratch.clear();
            std::set_symmetric_difference(todo.begin(),todo.end(),eq.Right.begin(),eq.Right.end(),
                                          std::back_inserter(scratch));
            todo.swap(scratch);
        }
        std::reverse(fixed.begin(),fixed.end());
        return true;
    }
public:
    explicit ParityBasis( Gia_Man_t * p ) : Gia(p) {}
    void Learn( int a, int b )
    {
        if ( a == b ) return;
        std::vector<int> terms;
        int phase;
        if ( !Reduce(a,b,terms,phase) || terms.empty() ) return;
        int pivot = terms.back();
        terms.pop_back();
        Basis[pivot].Right.swap(terms);
        Basis[pivot].Phase = phase;
    }
    void Cancel( int & a, int & b )
    {
        if ( a == b ) return;
        std::vector<int> terms;
        int phase;
        if ( !Reduce(a,b,terms,phase) || terms.size() > 2 ) return;
        a = (terms.empty() ? 0 : 2*terms[0]) ^ phase;
        b = terms.size() < 2 ? 0 : 2*terms[1];
    }
};

/**Function*************************************************************

  Synopsis    [Checks the two cones above their common structural frontier.]

  Description [The shared AIG contains the certified arithmetic cells.
  Expanding in descending level order finds common gates reached by both
  roots. Each frontier gate is an independent variable, so an UNSAT result
  also holds when its actual fanins are restored.]

***********************************************************************/
class SharedCut
{
    Gia_Man_t * Gia;
    const Equalities & Known;
    std::vector<int> Mark, Side, Var, Gates, Encoded, Boundary, Level;
    std::vector<std::vector<int>> Invariants;
    int Stamp = 0;
    sat_solver * Sat = NULL;
public:
    SharedCut( Gia_Man_t * p, const Equalities & known ) : Gia(p), Known(known) {}
    ~SharedCut() { if ( Sat ) sat_solver_delete(Sat); }
    bool Prove( int a, int b, int gateLimit, int conflicts, int extend = 0, ResidueSat * reach=NULL )
    {
        if ( a==b ) return true;
        if ( a==(b^1) ) return false;
        int n=Gia_ManObjNum(Gia);
        Mark.resize(n,0);Side.resize(n);Var.resize(n);Encoded.resize(n);
        Stamp++;
        // The entire target was copied before the first reference gate.
        // Ordering by object ID can spend the whole window on one side
        // before reaching any of the common leaves on the other side.
        for ( int i = (int)Level.size(); i < n; i++ )
        {
            Gia_Obj_t * obj = Gia_ManObj(Gia,i);
            Level.push_back(Gia_ObjIsAnd(obj) ? 1+std::max(Level[Gia_ObjFaninId0(obj,i)],
                                                           Level[Gia_ObjFaninId1(obj,i)]) : 0);
        }
        std::priority_queue<std::pair<int,int>> todo;
        Gates.clear();Boundary.clear();
        auto visit=[&](int i,int side)
        {
            if ( Mark[i]!=Stamp )
            {
                Mark[i]=Stamp;Side[i]=0;Var[i]=-1;todo.emplace(Level[i],i);
            }
            Side[i]|=side;
        };
        visit(a>>1,1);visit(b>>1,2);
        int common=0;
        while ( !todo.empty() && (int)Gates.size()<gateLimit )
        {
            int i=todo.top().second;todo.pop();
            if ( Side[i]==3 ) { common++;Boundary.push_back(i);continue; }
            Gia_Obj_t * obj=Gia_ManObj(Gia,i);
            if ( !Gia_ObjIsAnd(obj) ) continue;
            Gates.push_back(i);
            visit(Gia_ObjFaninId0(obj,i),Side[i]);visit(Gia_ObjFaninId1(obj,i),Side[i]);
        }
        if ( !common && !todo.empty() && !reach ) return false;
        if ( !Sat ) Sat=sat_solver_new(); else sat_solver_restart(Sat);
        auto var=[&](int i)
        {
            if ( Mark[i]!=Stamp || Var[i]<0 )
            {
                Mark[i]=Stamp;
                Var[i]=sat_solver_addvar(Sat);
                if ( !i ) sat_solver_add_const(Sat,Var[i],1);
            }
            return Var[i];
        };
        auto encode = [&](int i)
        {
            Gia_Obj_t * obj = Gia_ManObj(Gia,i);
            int x = Gia_ObjFaninLit0(obj,i), y = Gia_ObjFaninLit1(obj,i);
            int v = var(i), v0 = var(x>>1), v1 = var(y>>1);
            sat_solver_add_and(Sat,v,v0,v1,x&1,y&1,0);
            Encoded[i] = Stamp;
        };
        for ( auto it = Gates.rbegin(); it != Gates.rend(); ++it ) encode(*it);
        if ( extend )
        {
            std::vector<int> initial = Boundary;
            initial.insert(initial.end(),Gates.begin(),Gates.end());
            int count = 0;
            for ( int id : initial )
            {
                Known.Visit(id,[&](int alt)
                {
                    if ( count >= gateLimit ) return;
                    int aVar = var(id), bVar = var(alt>>1);
                    sat_solver_add_buffer(Sat,aVar,bVar,alt&1);
                    Boundary.push_back(alt>>1);
                    count++;
                });
                if ( count >= gateLimit ) break;
            }
        }
        int extra = 0;
        for ( int d = 0; d < extend && !Boundary.empty(); d++ )
        {
            std::vector<int> next;
            for ( int i : Boundary )
            {
                Gia_Obj_t * obj = Gia_ManObj(Gia,i);
                if ( Encoded[i] == Stamp || !Gia_ObjIsAnd(obj) ) continue;
                encode(i);
                next.push_back(Gia_ObjFaninId0(obj,i));
                next.push_back(Gia_ObjFaninId1(obj,i));
                if ( ++extra >= gateLimit ) break;
            }
            if ( extra >= gateLimit ) break;
            Boundary.swap(next);
        }
        lit ass[2]={Abc_Var2Lit(var(a>>1),a&1),Abc_Var2Lit(var(b>>1),!(b&1))};
        auto block=[&](const std::vector<int> & cube)
        {
            std::vector<int> clause;
            for ( int l : cube )
            {
                int id=l>>1;
                if ( Mark[id]!=Stamp || Var[id]<0 ) return;
                clause.push_back(Abc_Var2Lit(Var[id],!(l&1)));
            }
            sat_solver_addclause(Sat,clause.data(),clause.data()+clause.size());
        };
        if ( reach ) for ( const auto & cube : Invariants ) block(cube);
        abctime stop=reach ? Abc_Clock()+CLOCKS_PER_SEC : 0;
        for ( int phase=0; phase<2; phase++ )
        {
            for ( int round=0; ; round++ )
            {
                int status=sat_solver_solve(Sat,ass,ass+2,conflicts,200*conflicts,0,0);
                if ( status==l_False ) break;
                if ( !reach || status!=l_True || round>=32 || Abc_Clock()>=stop ) return false;
                // Justify the two disagreeing root values. All assignments
                // to this smaller boundary cube force the same disagreement.
                std::vector<int> stack={a>>1,b>>1},cube,core;
                std::set<int> visited;
                while ( !stack.empty() )
                {
                    int id=stack.back(); stack.pop_back();
                    if ( !id || !visited.insert(id).second ) continue;
                    int value=sat_solver_var_value(Sat,Var[id]);
                    if ( Encoded[id]!=Stamp ) { cube.push_back(2*id+!value); continue; }
                    Gia_Obj_t * obj=Gia_ManObj(Gia,id);
                    int x=Gia_ObjFaninLit0(obj,id), y=Gia_ObjFaninLit1(obj,id);
                    if ( value ) { stack.push_back(x>>1); stack.push_back(y>>1); }
                    else
                    {
                        bool xv=sat_solver_var_value(Sat,Var[x>>1])!=(x&1);
                        bool yv=sat_solver_var_value(Sat,Var[y>>1])!=(y&1);
                        stack.push_back((xv || (!yv && Level[y>>1]<Level[x>>1]) ? y : x)>>1);
                    }
                }
                if ( reach->ReachCube(cube,core)!=l_False ) return false;
                block(core);
                if ( Invariants.size()<1024 ) Invariants.push_back(std::move(core));
            }
            ass[0]^=1; ass[1]^=1;
        }
        return true;
    }
};

} // namespace AcecMulCut

using namespace AcecMulCut;

/**Function*************************************************************

  Synopsis    [Checks the output grouping and signatures before matching arithmetic cones.]

***********************************************************************/
static bool Acec_MulCheckAlignment( Gia_Man_t * pTarget, Gia_Man_t * pRef, int fCarryRows,
                                    std::vector<word> & r )
{
    if ( !pTarget || !pRef || Gia_ManRegNum(pTarget) || Gia_ManRegNum(pRef) ||
         Gia_ManCiNum(pTarget) != Gia_ManCiNum(pRef) || !Gia_ManCoNum(pTarget) )
        return false;
    int nOuts = Gia_ManCoNum(pTarget), nRefOuts = Gia_ManCoNum(pRef);
    if ( !nRefOuts || nRefOuts % nOuts || (fCarryRows && nRefOuts / nOuts != 3) )
    {
        Abc_Print(-1,"&mulmatch: incompatible arithmetic output rows.\n");
        return false;
    }
    r = Simulate(pRef);
    if ( !fCarryRows && nRefOuts > nOuts )
    {
        std::vector<int> outputs(nRefOuts);
        for ( int i = 0; i < nRefOuts; i++ )
            outputs[i] = Gia_ObjFaninLit0p(pRef,Gia_ManCo(pRef,i));
        for ( int i = nOuts; i < nRefOuts; i += nOuts )
            if ( !SameProductSignatures(r,outputs.data(),outputs.data()+i,nOuts) ) return false;
    }
    return true;
}

/**Function*************************************************************

  Synopsis    [Aligns internal cell implementations using exact cut truth tables.]

  Description [A shared cut leaf denotes a previously proved equality or a
  corresponding input. Each new equality must hold for every assignment to
  the cut leaves, including assignments unreachable in the full circuit.
  The same proof condition applies to every replaced output driver.]

***********************************************************************/
Gia_Man_t * Acec_MulAlign( Gia_Man_t * pTarget, Gia_Man_t * pRef, int fVerbose, int fCarryRows, int fSimple )
{
    std::vector<word> r;
    if ( !Acec_MulCheckAlignment(pTarget,pRef,fCarryRows,r) ) return NULL;
    int nOuts=Gia_ManCoNum(pTarget);
    std::vector<word> t=Simulate(pTarget);
    RarePatterns generator(pTarget);
    std::vector<word> ci = generator.Generate(t);
    std::vector<word> otherT = Simulate(pTarget,&ci), otherR = Simulate(pRef,&ci);
    std::unordered_map<SignaturePair,int,SignatureHash> heads;
    std::vector<int> next(t.size(),-1);
    int i, used = 0;
    Gia_Obj_t * obj;
    heads.emplace(SignaturePair{0,0},0);
    Gia_ManForEachCi( pTarget, obj, i )
    {
        int id = Gia_ObjId(pTarget,obj);
        heads.emplace(PairKey(t[id],otherT[id]),id);
    }
    Gia_ManForEachAnd( pTarget, obj, i )
    {
        SignaturePair k = PairKey(t[i],otherT[i]);
        if ( !k.A && !k.B ) continue;
        auto it = heads.emplace(k,i);
        if ( !it.second ) { next[i] = it.first->second; it.first->second = i; }
    }
    LocalCut cut(pTarget,pRef);
    CellCuts cells(pTarget,pRef,cut.Map);
    std::vector<char> refOutput(r.size(),0);
    Gia_ManForEachCo( pRef, obj, i )
        if ( !fCarryRows || i<Gia_ManCoNum(pTarget) ) refOutput[Gia_ObjFaninId0p(pRef,obj)] = 1;
    Gia_ManForEachAnd( pRef, obj, i )
    {
        if ( refOutput[i] ) continue;
        auto it = heads.find(PairKey(r[i],otherR[i]));
        if ( it == heads.end() ) continue;
        for ( int id = it->second, q = 0; id >= 0 && q < 4; id = next[id], q++ )
        {
            int lit = 2*id + (t[id] != r[i]);
            if ( cut.Prove(i,lit) || cells.Prove(i,lit) || cut.Prove(i,lit,true) )
            {
                cut.Map[i] = lit;
                used++;
                break;
            }
        }
    }
    Gia_Man_t * p = Gia_ManStart(std::max(Gia_ManObjNum(pTarget),Gia_ManObjNum(pRef)));
    char name[] = "mulmatch";
    p->pName = Abc_UtilStrsav(name);
    Gia_ManHashStart(p);
    std::vector<int> tc(t.size()), rc(r.size());
    for ( i = 0; i < Gia_ManCiNum(pRef); i++ )
        rc[Gia_ManCiIdToId(pRef,i)] = tc[Gia_ManCiIdToId(pTarget,i)] = Gia_ManAppendCi(p);
    Gia_ManForEachAnd( pTarget, obj, i ) tc[i] = CopyGate(p,pTarget,obj,i,tc);
    int targetSize=Gia_ManObjNum(p);
    Equalities known;
    ParityBasis linear(p);
    auto learn = [&](int a, int b) { known.Add(a,b); linear.Learn(a,b); };
    ConeSat full(p,std::min(18000,Gia_ManAndNum(pRef)),known);
    SharedCut shared(p,known);
    XorFrontier parity(p);
    int extra=0, outputProofs=0, queries=0;
    int deep = 0;
    Gia_ManForEachAnd( pRef, obj, i )
    {
        int lit = cut.Map[i];
        rc[i] = CopyGate(p,pRef,obj,i,rc);
        if ( lit >= 0 )
        {
            int certified = tc[lit>>1] ^ (lit&1);
            learn(rc[i],certified);
            rc[i] = certified;
            continue;
        }
        auto it=heads.find(PairKey(r[i],otherR[i]));
        if ( it==heads.end() ) continue;
        for ( int id=it->second, q=0; id>=0 && q<3; id=next[id],q++ )
        {
            int proposed=tc[id]^(t[id]!=r[i]);
            int x = rc[i], y = proposed;
            linear.Cancel(x,y);
            if ( x != y ) parity.Cancel(x,y);
            if ( x == y || shared.Prove(x,y,64,20) ||
                (queries++ < 12*Gia_ManCiNum(p) && shared.Prove(x,y,190,60,2)) ||
                (refOutput[i] && shared.Prove(x,y,900,220,3)) || full.Prove(x,y) )
            {
                extra += proposed != rc[i];
                learn(rc[i],proposed);
                rc[i]=proposed;
                break;
            }
        }
    }
    int kept = 0;
    std::vector<int> results;
    for ( i = 0; i < nOuts; i++ )
    {
        int primary = Gia_ObjFaninLit0p(pRef,Gia_ManCo(pRef,i));
        int result = rc[primary>>1] ^ (primary&1);
        int tLit = Gia_ObjFaninLit0p(pTarget,Gia_ManCo(pTarget,i));
        int actual = tc[tLit>>1] ^ (tLit&1);
        if ( result != actual )
        {
            std::vector<int> tried;
            word expected = t[tLit>>1] ^ (tLit&1 ? ~(word)0 : 0);
            for ( int k = i; k < (fCarryRows ? nOuts : Gia_ManCoNum(pRef)); k += nOuts )
            {
                int lit = Gia_ObjFaninLit0p(pRef,Gia_ManCo(pRef,k));
                int candidate = rc[lit>>1] ^ (lit&1);
                if ( std::find(tried.begin(),tried.end(),candidate) != tried.end() ) continue;
                tried.push_back(candidate);
                if ( candidate != actual )
                {
                    if ( (r[lit>>1] ^ (lit&1 ? ~(word)0 : 0)) != expected ) continue;
                    int x = candidate, y = actual;
                    linear.Cancel(x,y);
                    parity.Cancel(x,y);
                    if ( !shared.Prove(x,y,320,160,2) &&
                         !shared.Prove(x,y,1600,320,4) &&
                         (k != i || deep++ >= 48 || !shared.Prove(x,y,4800,500,5)) ) continue;
                }
                learn(candidate,actual);
                result = actual;
                kept += k != i;
                outputProofs++;
                break;
            }
        }
        results.push_back(result);
    }
    if ( fCarryRows )
    {
        auto row=[&](int k)
        {
            int lit=Gia_ObjFaninLit0p(pRef,Gia_ManCo(pRef,k));
            return rc[lit>>1]^(lit&1);
        };
        auto actual=[&](int k)
        {
            int lit=Gia_ObjFaninLit0p(pTarget,Gia_ManCo(pTarget,k));
            return tc[lit>>1]^(lit&1);
        };
        // With an arbitrary carry hint h, delta = h XOR the true carry.
        // If p is propagate, the next delta is the local discrepancy XOR
        // (p AND delta). This identity holds even for an incorrect target.
        // A previously proved sum certifies a zero delta at that position.
        int hint=0, delta=0;
        for ( i=0; i<nOuts; i++ )
        {
            int a=row(nOuts+i), b=row(2*nOuts+i);
            int prop=Gia_ManHashXor(p,a,b);
            if ( i && results[i]==actual(i) ) delta=0;
            else results[i]=i ? Gia_ManHashXor(p,actual(i),delta) : prop;
            if ( i+1==nOuts ) break;
            int nextProp=Gia_ManHashXor(p,row(nOuts+i+1),row(2*nOuts+i+1));
            int nextHint=Gia_ManHashXor(p,actual(i+1),nextProp);
            int carry=Gia_ManHashOr(p,Gia_ManHashAnd(p,a,b),Gia_ManHashAnd(p,prop,hint));
            int x=carry, y=nextHint;
            linear.Cancel(x,y); parity.Cancel(x,y);
            int error=x==y || shared.Prove(x,y,380,90,2) ? 0 : Gia_ManHashXor(p,x,y);
            delta=Gia_ManHashXor(p,error,Gia_ManHashAnd(p,prop,delta));
            hint=nextHint;
        }
    }
    int unresolved=0;
    auto targetResult=[&](int k)
    {
        int z=Gia_ObjFaninLit0p(pTarget,Gia_ManCo(pTarget,k));
        return tc[z>>1]^(z&1);
    };
    for ( i=0; i<nOuts; i++ ) unresolved+=results[i]!=targetResult(i);
    if ( !fSimple && nOuts>=64 && unresolved>=8 )
    {
        std::vector<int> pairs,indices;
        for ( int k=0; k<nOuts; k++ ) if ( results[k]!=targetResult(k) )
        {
            indices.push_back(k); pairs.push_back(results[k]); pairs.push_back(targetResult(k));
        }
        std::vector<char> proved(indices.size());
        Acec_MulCheckPairs(p,pairs.data(),(int)pairs.size(),NULL,0,600,proved.data());
        for ( size_t j=0; j<indices.size(); j++ ) if ( proved[j] )
        {
            int k=indices[j];
            learn(results[k],targetResult(k)); results[k]=targetResult(k);
            unresolved--; outputProofs++;
        }
    }
    if ( !fSimple && nOuts>=128 && unresolved>=8 )
    {
        // An earlier missing implementation can obscure strong matches farther
        // along the tree. Try them with an explicit condition for every
        // unproved equality. Whenever any condition fails, the independently
        // constructed arithmetic cone supplies the output on that assignment.
        std::vector<int> tentative(rc.size()), valid(rc.size(),1);
        for ( i=0; i<Gia_ManCiNum(pRef); i++ )
        {
            int id=Gia_ManCiIdToId(pRef,i);
            tentative[id]=rc[id];
        }
        int local=0, guarded=0;
        Gia_ManForEachAnd(pRef,obj,i)
        {
            if ( (rc[i]>>1)<targetSize ) { tentative[i]=rc[i]; continue; }
            int v=CopyGate(p,pRef,obj,i,tentative);
            int cond=Gia_ManHashAnd(p,valid[Gia_ObjFaninId0(obj,i)],valid[Gia_ObjFaninId1(obj,i)]);
            if ( Gia_ObjIsMux(pRef,obj) ) cond=Gia_ManHashAnd(p,cond,valid[Gia_ObjFaninId2(pRef,i)]);
            auto it=heads.find(PairKey(r[i],otherR[i]));
            if ( it!=heads.end() )
            {
                int id=it->second, guess=tc[id]^(t[id]!=r[i]);
                int x=v,y=guess;
                linear.Cancel(x,y); parity.Cancel(x,y);
                if ( x==y || shared.Prove(x,y,180,30,1) ) local++;
                else
                {
                    cond=Gia_ManHashAnd(p,cond,Gia_ManHashXor(p,x,y)^1);
                    guarded++;
                }
                v=guess;
            }
            tentative[i]=v;
            valid[i]=v==rc[i] ? 1 : cond;
        }
        int usedGuards=0;
        // Thousands of unrelated predicates can obscure the original
        // shared cuts. Keep the direct arithmetic cones at that density.
        for ( i=0; i<nOuts && guarded<=4*nOuts; i++ )
        {
            if ( results[i]==targetResult(i) ) continue;
            int z=Gia_ObjFaninLit0p(pRef,Gia_ManCo(pRef,i));
            int v=tentative[z>>1]^(z&1), cond=valid[z>>1];
            if ( v==targetResult(i) )
            {
                results[i]=Gia_ManHashMux(p,cond,v,results[i]);
                usedGuards++;
            }
        }
        if ( fVerbose ) Abc_Print(1,"&mulmatch: %d later cells matched on local cuts, %d conditional equalities cover %d outputs.\n",local,guarded,usedGuards);
    }
    for ( int lit : results ) Gia_ManAppendCo(p,lit);
    Gia_ManHashStop(p);
    Gia_Man_t * clean = Gia_ManCleanup(p);
    Gia_ManStop(p);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: %d internal implementations certified on cuts, %d additional internal and %d final cells certified (%d via alternate arithmetic cones).\n",used,extra,outputProofs,kept);
    return clean;
}

namespace {

/**Function*************************************************************

  Synopsis    [Maintains phase-aware equivalence classes of GIA literals.]

  Description [Parents always have smaller node IDs. Merging complementary
  roots is a contradiction and leaves the forest unchanged.]

***********************************************************************/
class LiteralClasses
{
    std::vector<int> Parent;
public:
    int Root( int lit )
    {
        int id = lit >> 1;
        if ( id >= (int)Parent.size() || Parent[id] < 0 ) return lit;
        int root = lit;
        while ( Parent[root >> 1] >= 0 ) root = Parent[root >> 1] ^ (root & 1);
        Parent[id] = root ^ (lit & 1);
        return root;
    }
    bool Merge( int a, int b )
    {
        int x = Root(a), y = Root(b);
        if ( x == y ) return true;
        if ( x == (y ^ 1) )
        {
            Abc_Print(-1,"&mulmatch: contradictory literal equivalence.\n");
            return false;
        }
        if ( x < y ) std::swap(x,y);
        if ( (x >> 1) >= (int)Parent.size() ) Parent.resize((x >> 1)+1,-1);
        Parent[x >> 1] = y ^ (x & 1);
        return true;
    }
};

/**Function*************************************************************

  Synopsis    [Extracts low-cost representatives of the unresolved counter pairs.]

***********************************************************************/
static std::vector<int> Acec_MulExtractPairs( Gia_Man_t * p, LiteralClasses & equivalences,
                                              Vec_Int_t * vChecks, const std::vector<int> & open,
                                              int nOriginal )
{
    std::vector<int> alternate;
    // A proven cell can be implemented by either side of its
    // equivalence class. Extract an acyclic arithmetic implementation
    // of the difficult cones. Strictly increasing path cost excludes
    // cycles even if an equivalent gate occurs later in the AIG.
    int size=Gia_ManObjNum(p), unreachable=1000000000;
    std::vector<int> classes(size), cost(size,unreachable), gate(size,-1);
    for ( int i=0; i<size; i++ ) classes[i]=equivalences.Root(2*i);
    for ( int pass=0; pass<12; pass++ )
    {
        bool changedCost=false;
        for ( int id=0; id<size; id++ )
        {
            int c=classes[id]>>1, value=0;
            Gia_Obj_t * obj=Gia_ManObj(p,id);
            if ( Gia_ObjIsAnd(obj) )
            {
                int a=classes[Gia_ObjFaninId0(obj,id)]>>1, b=classes[Gia_ObjFaninId1(obj,id)]>>1;
                value=std::max(cost[a],cost[b])+(id<nOriginal ? 4 : 1);
            }
            if ( value<cost[c] )
            {
                cost[c]=value; gate[c]=id; changedCost=true;
            }
        }
        if ( !changedCost ) break;
    }
    std::vector<int> work, active, extracted(size,-1);
    auto addClass=[&](int lit)
    {
        int c=classes[lit>>1]>>1;
        if ( extracted[c]==-1 ) { extracted[c]=-2; work.push_back(c); }
    };
    for ( int i : open ) { addClass(Vec_IntEntry(vChecks,i+1)); addClass(Vec_IntEntry(vChecks,i+2)); }
    while ( !work.empty() )
    {
        int c=work.back(); work.pop_back(); active.push_back(c);
        int id=gate[c];
        Gia_Obj_t * obj=Gia_ManObj(p,id);
        if ( !Gia_ObjIsAnd(obj) ) continue;
        addClass(Gia_ObjFaninLit0(obj,id)); addClass(Gia_ObjFaninLit1(obj,id));
    }
    std::sort(active.begin(),active.end(),[&](int a,int b) { return cost[a]!=cost[b] ? cost[a]<cost[b] : a<b; });
    auto value=[&](int literal)
    {
        int cl=classes[literal>>1]^(literal&1);
        return extracted[cl>>1]^(cl&1);
    };
    for ( int c : active )
    {
        int id=gate[c];
        Gia_Obj_t * obj=Gia_ManObj(p,id);
        int v=2*id;
        if ( Gia_ObjIsAnd(obj) )
        {
            int a=value(Gia_ObjFaninLit0(obj,id)), b=value(Gia_ObjFaninLit1(obj,id));
            v=Gia_ManHashAnd(p,a,b);
        }
        extracted[c]=v^(classes[id]&1);
    }
    for ( int i : open )
    {
        alternate.push_back(value(Vec_IntEntry(vChecks,i+1)));
        alternate.push_back(value(Vec_IntEntry(vChecks,i+2)));
    }
    return alternate;
}

/**Function*************************************************************

  Synopsis    [Adds three equal-weight bits and returns the next-column carry.]

***********************************************************************/
static int Acec_MulAddBits( Gia_Man_t * p, int a, int b, int c, int & carry )
{
    int prop=Gia_ManHashXor(p,a,b);
    carry=Gia_ManHashOr(p,Gia_ManHashAnd(p,a,b),Gia_ManHashAnd(p,prop,c));
    return Gia_ManHashXor(p,prop,c);
}

/**Function*************************************************************

  Synopsis    [Reduces equal-weight correction bits to one word modulo the output width.]

***********************************************************************/
static std::vector<int> Acec_MulReduceColumns( Gia_Man_t * p, std::vector<std::vector<int>> & matrix )
{
    int width=(int)matrix.size();
    std::vector<int> out(width);
    for ( int i=0; i<width; i++ )
    {
        auto & col=matrix[i];
        while ( col.size()>=2 )
        {
            int a=col.back(); col.pop_back();
            int b=col.back(); col.pop_back();
            int c=0, carry;
            if ( !col.empty() ) { c=col.back(); col.pop_back(); }
            col.push_back(Acec_MulAddBits(p,a,b,c,carry));
            if ( carry && i+1<width ) matrix[i+1].push_back(carry);
        }
        out[i]=col.empty()?0:col.front();
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Applies positive and negative counter corrections to the base product word.]

***********************************************************************/
static std::vector<int> Acec_MulApplyCorrections( Gia_Man_t * p, const std::vector<int> & base,
                                                  std::vector<std::vector<int>> & pos,
                                                  std::vector<std::vector<int>> & neg,
                                                  const std::vector<int> & guards )
{
    int width=(int)base.size();
    for ( int i=0; i<width; i++ ) pos[i].push_back(base[i]);
    std::vector<int> positive=Acec_MulReduceColumns(p,pos), negative=Acec_MulReduceColumns(p,neg), out(width);
    int carry=1,prefix=0;
    for ( int i=0; i<width; i++ )
    {
        prefix=Gia_ManHashOr(p,prefix,guards[i]);
        int sum=Acec_MulAddBits(p,positive[i],negative[i]^1,carry,carry);
        out[i]=Gia_ManHashMux(p,prefix,sum,base[i]);
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Cancels adjacent weighted residuals with proofs and retains the unresolved digits.]

***********************************************************************/
static std::vector<int> Acec_MulGroupCorrections( Gia_Man_t * p, const std::vector<int> & base,
                                                  const std::vector<std::vector<std::pair<int,int>>> & differences,
                                                  ResidueSat & global, int & remaining )
{
    int width=(int)base.size();
    std::vector<int> model(Gia_ManCiNum(p),-1);
    // At a speculative boundary the positive and negative errors of
    // different cells can cancel. Compare the weighted sides of a
    // neighborhood directly and keep every unresolved binary digit.
    std::vector<std::vector<int>> pos(width),neg(width);
    std::vector<int> guards(width);
    for ( int lo=0; lo<width; )
    {
        if ( differences[lo].empty() ) { lo++; continue; }
        int hi=lo,count=0;
        for ( int j=lo+1; j<width && j<=hi+3 && j<lo+20; j++ )
            if ( !differences[j].empty() ) hi=j;
        std::vector<std::vector<int>> left(width),right(width);
        for ( int j=lo; j<=hi; j++ )
        {
            std::map<int,int> weights;
            for ( auto pair : differences[j] ) { weights[pair.first]++; weights[pair.second]--; count++; }
            for ( auto item : weights )
            {
                if ( item.second>0 ) left[j].insert(left[j].end(),item.second,item.first);
                if ( item.second<0 ) right[j].insert(right[j].end(),-item.second,item.first);
            }
        }
        std::vector<int> lhs=Acec_MulReduceColumns(p,left),rhs=Acec_MulReduceColumns(p,right),pairs,columns;
        for ( int j=lo; j<width; j++ ) if ( lhs[j]!=rhs[j] )
        { pairs.push_back(lhs[j]); pairs.push_back(rhs[j]); columns.push_back(j); }
        std::vector<char> yes(columns.size());
        if ( !columns.empty() && count>=2 )
        {
            model[0]=-1;
            Acec_MulCheckPairs(p,pairs.data(),(int)pairs.size(),NULL,0,2500,yes.data(),model.data());
            global.AddModel(model);
        }
        bool closed=true;
        for ( size_t j=0; j<columns.size(); j++ ) if ( !yes[j] )
        {
            int k=columns[j];
            pos[k].push_back(lhs[k]); neg[k].push_back(rhs[k]);
            guards[k]=Gia_ManHashOr(p,guards[k],Gia_ManHashXor(p,lhs[k],rhs[k]));
            closed=false;
        }
        if ( closed ) remaining-=count;
        lo=hi+1;
    }
    return Acec_MulApplyCorrections(p,base,pos,neg,guards);
}

} // namespace

/**Function*************************************************************

  Synopsis    [Adds exact signed corrections for speculative counter matches.]

  Description [Each triple records a column, an independently computed bit
  and the proposed replacement. Local proofs simplify the integer sum of
  all counter residuals. Retaining the two one-sided error bits on every
  unresolved match preserves the product for every primary input.]

***********************************************************************/
Gia_Man_t * Acec_MulRepair( Gia_Man_t * p, Vec_Int_t * vChecks, Vec_Int_t * vBits, int nOriginal, int iFinal, const int * pFrontier, int nFrontier, word * pPatterns, int * pPending, int * pRefine, int fVerbose, const int * pTarget, int * pBounds )
{
    if ( !p || !vBits || !Vec_IntSize(vBits) || !vChecks || Vec_IntSize(vChecks)%3 ||
         !pPending || !pRefine || !Gia_ManCiNum(p) || (pBounds && !pTarget) || nFrontier < 0 || (nFrontier && !pFrontier) ) return NULL;
    int width=Vec_IntSize(vBits), pending=0;
    for ( int j=0; j<Vec_IntSize(vChecks); j+=3 )
        if ( (unsigned)Vec_IntEntry(vChecks,j) >= (unsigned)width ) return NULL;
    std::vector<std::vector<int>> up(width),down(width);
    std::vector<int> changed(width);
    std::vector<std::vector<std::pair<int,int>>> differences(width);
    Equalities known;
    SharedCut cut(p,known);
    ParityBasis linear(p);
    XorFrontier parity(p);
    std::vector<int> open;
    LiteralClasses equivalences;
    auto learn = [&](int a, int b)
    {
        if ( !equivalences.Merge(a,b) ) return false;
        known.Add(a,b);
        linear.Learn(a,b);
        return true;
    };
    for ( int i=0; i<Vec_IntSize(vChecks); i+=3 )
    {
        int a=Vec_IntEntry(vChecks,i+1), b=Vec_IntEntry(vChecks,i+2);
        int x=a,y=b;
        linear.Cancel(x,y);
        if ( x!=y ) parity.Cancel(x,y);
        if ( x==y || cut.Prove(x,y,90,30,1) || cut.Prove(x,y,450,100,3) )
        {
            if ( !learn(a,b) ) return NULL;
        }
        else open.push_back(i);
    }
    // Rehash certified equivalence classes before checking the remaining
    // cells. This can expose a common arithmetic cut several stages away.
    std::vector<int> copy;
    auto normalize=[&](int v)
    {
        return (v>>1)<(int)copy.size() ? copy[v>>1]^(v&1) : v;
    };
    if ( !open.empty() )
    {
        int size=Gia_ManObjNum(p);
        copy.resize(size);
        for ( int id=1; id<size; id++ )
        {
            int r=equivalences.Root(2*id);
            if ( r!=2*id ) { copy[id]=normalize(r); continue; }
            Gia_Obj_t * o=Gia_ManObj(p,id);
            if ( Gia_ObjIsCi(o) ) { copy[id]=2*id; continue; }
            int a=normalize(Gia_ObjFaninLit0(o,id)), b=normalize(Gia_ObjFaninLit1(o,id));
            copy[id]=Gia_ManHashAnd(p,a,b);
        }
    }
    // Checking a CLA or prefix adder over the recovered row pins avoids
    // re-solving their multiplier cones. Each shared pin may take either
    // value, so any equality on this boundary holds for the actual rows.
    if ( nFrontier && iFinal>=0 && !open.empty() )
    {
        std::vector<char> cutMask(Gia_ManObjNum(p));
        for ( int j=0; j<nFrontier; j++ )
        {
            int a=pFrontier[j], b=normalize(a);
            if ( a>=2 && (a>>1)<nOriginal ) cutMask[a>>1]=1;
            if ( b>=2 && (b>>1)<nOriginal ) cutMask[b>>1]=1;
        }
        std::vector<int> pairs,positions;
        for ( int j=0; j<(int)open.size(); j++ ) if ( open[j]>=iFinal )
        {
            int i=open[j];
            pairs.push_back(normalize(Vec_IntEntry(vChecks,i+1)));
            pairs.push_back(normalize(Vec_IntEntry(vChecks,i+2)));
            positions.push_back(j);
        }
        if ( !pairs.empty() )
        {
            std::vector<char> proved(positions.size()),done(open.size());
            Acec_MulCheckPairs(p,pairs.data(),(int)pairs.size(),cutMask.data(),(int)cutMask.size(),4500,proved.data());
#ifdef ABC_USE_CUDD
            std::vector<int> rank(Gia_ManObjNum(p));
            for ( int j=0; j<nFrontier; j++ ) if ( pFrontier[j]>=2 )
                rank[pFrontier[j]>>1]=rank[normalize(pFrontier[j])>>1]=j+1;
            for ( int j=1; j<(int)rank.size(); j++ ) if ( !rank[j] )
            {
                Gia_Obj_t * o=Gia_ManObj(p,j);
                if ( Gia_ObjIsAnd(o) ) rank[j]=std::max(rank[Gia_ObjFaninId0(o,j)],rank[Gia_ObjFaninId1(o,j)]);
            }
            abctime stop=Abc_Clock()+4*CLOCKS_PER_SEC;
            for ( int j=0; j<(int)positions.size() && Abc_Clock()<stop; j++ ) if ( !proved[j] )
                for ( int order=0; order<2 && !proved[j]; order++ )
                    proved[j]=Acec_MulCarryBdd(p,pairs[2*j],pairs[2*j+1],cutMask,rank,order!=0,
                                              std::min<abctime>(stop,Abc_Clock()+(abctime)CLOCKS_PER_SEC/3));
#endif
            // Fixing both operand bits kills, generates, or propagates a
            // carry. Constant propagation then removes the long products
            // in an expanded lookahead. All four cofactors must agree.
            abctime casesEnd=Abc_Clock()+6*CLOCKS_PER_SEC;
            for ( int j=0; j<(int)positions.size() && Abc_Clock()<casesEnd; j++ ) if ( !proved[j] )
            {
                int col=Vec_IntEntry(vChecks,open[positions[j]]);
                for ( int k=std::max(col-1,0); k<=col && !proved[j] && 2*k+1<nFrontier; k++ )
                {
                    int u=normalize(pFrontier[2*k])&~1, v=normalize(pFrontier[2*k+1])&~1;
                    if ( !u || !v || u==v ) continue;
                    int phase=0;
                    for ( ; phase<4 && Abc_Clock()<casesEnd; phase++ )
                        if ( Acec_MulCheckPairs(p,&pairs[2*j],2,cutMask.data(),(int)cutMask.size(),240,
                                              NULL,NULL,u+(phase&1),v+(phase>>1))!=1 ) break;
                    if ( phase==4 ) proved[j]=1;
                }
            }
            for ( int j=0; j<(int)positions.size(); j++ ) if ( proved[j] )
            {
                int i=open[positions[j]];
                if ( !learn(Vec_IntEntry(vChecks,i+1),Vec_IntEntry(vChecks,i+2)) ) return NULL;
                if ( !learn(pairs[2*j],pairs[2*j+1]) ) return NULL;
                done[positions[j]]=1;
            }
            size_t n=0;
            for ( int j=0; j<(int)open.size(); j++ ) if ( !done[j] ) open[n++]=open[j];
            open.resize(n);
        }
    }
    ResidueSat global(p,pPatterns);
    std::vector<int> hard;
    std::vector<char> differs;
    for ( int i : open )
    {
        int a=normalize(Vec_IntEntry(vChecks,i+1)), b=normalize(Vec_IntEntry(vChecks,i+2));
        int x=a,y=b;
        linear.Cancel(x,y); parity.Cancel(x,y);
        if ( x==y || cut.Prove(x,y,1600,240,5) || cut.Prove(x,y,6200,600,8) || global.Prove(x,y) )
        {
            if ( !learn(a,b) ) return NULL;
            continue;
        }
        hard.push_back(i); differs.push_back((char)global.FoundDifference());
    }
    open.swap(hard);
    std::vector<char> swept(open.size());
    std::vector<int> model(Gia_ManCiNum(p),-1);
    std::vector<int> alternate;
    if ( !open.empty() && open.size()<=450 )
    {
        alternate=Acec_MulExtractPairs(p,equivalences,vChecks,open,nOriginal);
        Acec_MulCheckPairs(p,alternate.data(),(int)alternate.size(),NULL,0,open.size()<=4 ? 10500 : 5000,swept.data(),model.data());
        global.AddModel(model);
    }
    if ( open.size()>=8 && open.size()<=450 )
    {
        std::vector<int> pairs,indices;
        for ( int k=0; k<(int)open.size(); k++ ) if ( !swept[k] )
        {
            int i=open[k]; indices.push_back(k);
            pairs.push_back(normalize(Vec_IntEntry(vChecks,i+1)));
            pairs.push_back(normalize(Vec_IntEntry(vChecks,i+2)));
        }
        if ( !pairs.empty() )
        {
            std::vector<char> yes(indices.size());
            model[0]=-1;
            Acec_MulCheckPairs(p,pairs.data(),(int)pairs.size(),NULL,0,5500,yes.data(),model.data());
            for ( size_t j=0; j<indices.size(); j++ ) swept[indices[j]]=yes[j];
            global.AddModel(model);
        }
    }
    abctime signTime=0;
    auto positive=[&](int a,int b)
    {
        int bit=Gia_ManHashAnd(p,a,b^1);
        if ( !bit || signTime>=3*CLOCKS_PER_SEC ) return bit;
        abctime start=Abc_Clock();
        int both=Gia_ManHashAnd(p,a,b);
        bool absent=cut.Prove(a,both,400,80,2) || global.Excludes(a,b);
        signTime+=Abc_Clock()-start;
        return absent ? 0 : bit;
    };
    abctime localTime=0, refinementTime=0;
    for ( size_t k=0; k<open.size(); k++ )
    {
        int i=open[k];
        int col=Vec_IntEntry(vChecks,i);
        int a=normalize(Vec_IntEntry(vChecks,i+1)), b=normalize(Vec_IntEntry(vChecks,i+2));
        if ( swept[k] ) { if ( !learn(a,b) ) return NULL; continue; }
        if ( !differs[k] && refinementTime<16*CLOCKS_PER_SEC )
        {
            abctime begin=Abc_Clock();
            bool equal=cut.Prove(a,b,700,260,2,&global);
            if ( !equal && !alternate.empty() )
                equal=cut.Prove(alternate[2*k],alternate[2*k+1],1200,350,3,&global);
            refinementTime+=Abc_Clock()-begin;
            if ( equal ) { if ( !learn(a,b) ) return NULL; continue; }
        }
        if ( !differs[k] && localTime<55*CLOCKS_PER_SEC )
        {
            int pair[2]={Gia_ManHashXor(p,a,b),0};
            abctime start=Abc_Clock();
            model[0]=-1;
            int result=Acec_MulCheckPairs(p,pair,2,NULL,0,open.size()<=4 ? 12000 : 3500,NULL,model.data());
            global.AddModel(model);
            localTime+=Abc_Clock()-start;
            if ( result==1 ) { if ( !learn(a,b) ) return NULL; continue; }
        }
        int plus=positive(a,b), minus=positive(b,a);
        if ( !plus && !minus ) { if ( !learn(a,b) ) return NULL; continue; }
        differences[col].emplace_back(a,b);
        changed[col]=Gia_ManHashOr(p,changed[col],Gia_ManHashOr(p,plus,minus));
        if ( plus ) up[col].push_back(plus);
        if ( minus ) down[col].push_back(minus);
        pending++;
    }
    *pPending=pending;
    std::vector<int> base(width);
    for ( int i=0; i<width; i++ ) base[i]=normalize(Vec_IntEntry(vBits,i));
    if ( pBounds )
        for ( int i=0; i<width; i++ )
        {
            int t=normalize(pTarget[i]);
            pBounds[2*i]=(int)down[i].size()+(base[i]!=t && positive(t,base[i])!=0);
            pBounds[2*i+1]=(int)up[i].size()+(base[i]!=t && positive(base[i],t)!=0);
        }
    if ( fVerbose && pending && pending<=8 )
    {
        Abc_Print(1,"&mulmatch: unresolved counter columns");
        for ( int i=0; i<width; i++ )
            for ( size_t j=0; j<differences[i].size(); j++ ) Abc_Print(1," %d",i);
        Abc_Print(1,".\n");
    }
    std::vector<int> result=Acec_MulApplyCorrections(p,base,up,down,changed);
    if ( pending>=4 && pending<=400 )
    {
        std::vector<int> other=Acec_MulGroupCorrections(p,base,differences,global,*pPending);
        if ( !SameProductSignatures(Simulate(p),result.data(),other.data(),width) ) return NULL;
        for ( int i=0; i<width; i++ ) if ( result[i]!=base[i] )
        {
            int x=Gia_ManHashXor(p,result[i],base[i]), y=Gia_ManHashXor(p,other[i],base[i]);
            result[i]=Gia_ManHashXor(p,base[i],Gia_ManHashAnd(p,x,y));
        }
    }
    *pRefine=global.HasPatterns();
    for ( int v : result ) Gia_ManAppendCo(p,v);
    Gia_ManHashStop(p);
    Gia_Man_t * clean=Gia_ManCleanup(p);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: %d of %d counter correspondences certified, %d signed corrections retained.\n",
                              Vec_IntSize(vChecks)/3-pending,Vec_IntSize(vChecks)/3,pending);
    if ( fVerbose && *pPending<pending ) Abc_Print(1,"&mulmatch: %d additional cell corrections cancel in weighted groups.\n",pending-*pPending);
    return clean;
}

/**Function*************************************************************

  Synopsis    [Certifies a counter before exposing it to downstream cells.]

  Description [Refusing a hard correspondence leaves the independently
  computed bit in place. All subsequent arithmetic thus remains valid
  without accumulating corrections for the refused cell.]

***********************************************************************/
struct Acec_CellProof_t_
{
    Equalities Known;
    SharedCut Cut;
    ParityBasis Linear;
    XorFrontier Xors;
    int Deep=0;
    Acec_CellProof_t_( Gia_Man_t * p ) : Cut(p,Known), Linear(p), Xors(p) {}
};
/**Function*************************************************************

  Synopsis    [Starts an incremental proof context for arithmetic cells.]

***********************************************************************/
Acec_CellProof_t * Acec_MulCellStart( Gia_Man_t * p ) { return new Acec_CellProof_t(p); }
/**Function*************************************************************

  Synopsis    [Frees the proof context owned by the cell matcher.]

***********************************************************************/
void Acec_MulCellStop( Acec_CellProof_t * p ) { delete p; }
/**Function*************************************************************

  Synopsis    [Checks and records equality of two cell literals.]

***********************************************************************/
int Acec_MulCellCheck( Acec_CellProof_t * p, int a, int b )
{
    int x=a,y=b;
    p->Linear.Cancel(x,y); p->Xors.Cancel(x,y);
    if ( x!=y && !p->Cut.Prove(x,y,120,40,1) && !p->Cut.Prove(x,y,500,100,3) &&
         (p->Deep++>=180 || !p->Cut.Prove(x,y,2200,300,5)) ) return 0;
    p->Known.Add(a,b); p->Linear.Learn(a,b);
    return 1;
}

/**Function*************************************************************

  Synopsis    [Bounds the possible disagreement bits of a signed correction.]

  Description [For column error d, incoming signed carry c and target
  bit t, the next carry is floor((t+c+d)/2). Exactly the odd values of
  c+d flip the bit. All independently reconstructed words have the same
  discrepancy and the same t. Forward and backward reachability retain
  every feasible correction, including when its signs are correlated.]

***********************************************************************/
static void Acec_MulBoundBits( const int * a, const int * b, const std::vector<char> & equal,
                               std::vector<char> & possible )
{
    int width=(int)equal.size(), ca=*std::max_element(a,a+2*width);
    int cb=b ? *std::max_element(b,b+2*width) : 0;
    if ( ca>32 || cb>32 ) return;
    int row=2*cb+1, stride=(2*ca+1)*row;
    if ( stride>289 ) return;
    std::vector<char> reach((size_t)(width+1)*stride), next(stride,1), prev(stride);
    auto index=[&](int x,int y) { return (x+ca)*row+y+cb; };
    auto lower=[](int x) { return x>=0 ? x/2 : -((-x+1)/2); };
    auto visit=[&](int bit,int state,const std::function<void(int,bool)> & take)
    {
        int c=state/row-ca, e=state%row-cb;
        for ( int x=c-a[2*bit]; x<=c+a[2*bit+1]; x++ )
        {
            bool odd=(x%2)!=0;
            if ( odd && equal[bit] ) continue;
            int q=lower(x);
            if ( !b )
            {
                take(index(q,0),odd);
                if ( odd ) take(index(q+1,0),true);
                continue;
            }
            for ( int y=e-b[2*bit]; y<=e+b[2*bit+1]; y++ )
            {
                if ( (x-y)%2 ) continue;
                int r=lower(y);
                take(index(q,r),odd);
                if ( odd ) take(index(q+1,r+1),true);
            }
        }
    };
    reach[index(0,0)]=1;
    for ( int i=0; i<width; i++ )
        for ( int c=0; c<stride; c++ ) if ( reach[(size_t)i*stride+c] )
            visit(i,c,[&](int out,bool) { reach[(size_t)(i+1)*stride+out]=1; });
    for ( int i=width-1; i>=0; i-- )
    {
        bool flips=false;
        std::fill(prev.begin(),prev.end(),0);
        for ( int c=0; c<stride; c++ ) if ( reach[(size_t)i*stride+c] )
            visit(i,c,[&](int out,bool odd)
            {
                if ( next[out] ) { prev[c]=1; flips|=odd; }
            });
        possible[i]&=(char)flips;
        prev.swap(next);
    }
}

/**Function*************************************************************

  Synopsis    [Propagates certified bits through signed carry bounds to a fixed point.]

***********************************************************************/
static void Acec_MulCloseBounds( const int * bounds, int nBounds, std::vector<char> & equal )
{
    if ( !nBounds ) return;
    int width=(int)equal.size(), added;
    do
    {
        std::vector<char> possible(width,1);
        for ( int j=0; j<nBounds; j++ )
        {
            const int * a=bounds+(size_t)j*2*width;
            Acec_MulBoundBits(a,NULL,equal,possible);
            for ( int k=0; k<j; k++ ) Acec_MulBoundBits(a,bounds+(size_t)k*2*width,equal,possible);
        }
        added=0;
        for ( int i=0; i<width; i++ ) if ( !equal[i] && !possible[i] ) { equal[i]=1; added++; }
    } while ( added );
}

/**Function*************************************************************

  Synopsis    [Replays a CEC witness on both original GIAs and checks their outputs against the integer product.]

***********************************************************************/
static int Acec_MulCheckWitness( Gia_Man_t * target, Gia_Man_t * ref, Abc_Cex_t * cex )
{
    int width=Gia_ManCiNum(target);
    if ( !cex || cex->nRegs || cex->iFrame || cex->nPis!=width || cex->nBits!=width ||
         (unsigned)cex->iPo >= (unsigned)width )
    {
        Abc_Print(-1,"&mulmatch: internal CEC returned an invalid counterexample.\n");
        return ACEC_MUL_INCONSISTENT;
    }
    std::vector<word> inputs(width);
    for ( int i=0; i<width; i++ ) inputs[i]=Abc_InfoHasBit(cex->pData,i)!=0;
    std::vector<word> actual=SimulateOutputs(target,inputs), candidate=SimulateOutputs(ref,inputs);
    if ( !((actual[cex->iPo]^candidate[cex->iPo])&1) )
    {
        Abc_Print(-1,"&mulmatch: internal CEC counterexample does not reproduce at bit %d.\n",cex->iPo);
        return ACEC_MUL_INCONSISTENT;
    }
    IntegerProduct product(width/2);
    product.Compute(inputs,0);
    int designBit=product.FirstMismatch(actual,0), refBit=product.FirstMismatch(candidate,0);
    if ( designBit>=0 )
        Abc_Print(1,"&mulmatch: integer multiplication confirms the design counterexample at bit %d (expected %d, observed %d).\n",
                  designBit,product.Bit(designBit),(int)(actual[designBit]&1));
    if ( refBit>=0 )
    {
        Abc_Print(-1,"&mulmatch: arithmetic reference fails the CEC counterexample at bit %d (expected %d, observed %d).\n",
                  refBit,product.Bit(refBit),(int)(candidate[refBit]&1));
        return ACEC_MUL_INCONSISTENT;
    }
    return ACEC_MUL_DIFFERENT;
}

/**Function*************************************************************

  Synopsis    [Checks whether the simplest reconstructed circuit already suffices.]

***********************************************************************/
int Acec_MulProbe( Gia_Man_t * target, Gia_Man_t * ref, int nMillis, char * pKnown,
                   const int * bounds, int nBounds, Gia_Man_t ** pCertified )
{
    if ( pCertified ) *pCertified=NULL;
    if ( !target || !ref || Gia_ManRegNum(target) || Gia_ManRegNum(ref) ||
         Gia_ManCiNum(target)!=Gia_ManCiNum(ref) || !Gia_ManCoNum(target) ||
         Gia_ManCoNum(target)!=Gia_ManCoNum(ref) || Gia_ManCoNum(target)!=Gia_ManCiNum(target) ||
         (Gia_ManCiNum(target)&1) || nBounds<0 || (nBounds && !bounds) )
    {
        Abc_Print(-1,"&mulmatch: incompatible whole-product comparison.\n");
        return ACEC_MUL_INCONSISTENT;
    }
    abctime deadline=Abc_Clock()+((abctime)nMillis*(abctime)CLOCKS_PER_SEC)/1000;
    Gia_Man_t * work=Gia_ManStart(Gia_ManObjNum(target)+Gia_ManObjNum(ref));
    work->pName=Abc_UtilStrsav(ref->pName);
    Gia_ManHashStart(work);
    std::vector<int> inputs, sides[2];
    for ( int i=0; i<Gia_ManCiNum(target); i++ ) inputs.push_back(Gia_ManAppendCi(work));
    for ( int side=0; side<2; side++ )
    {
        Gia_Man_t * g=side ? ref : target;
        std::vector<int> copy(Gia_ManObjNum(g));
        Gia_Obj_t * o; int i;
        Gia_ManForEachCi(g,o,i) copy[Gia_ObjId(g,o)]=inputs[i];
        Gia_ManForEachAnd(g,o,i) copy[i]=CopyGate(work,g,o,i,copy);
        Gia_ManForEachCo(g,o,i)
        {
            int lit=Gia_ObjFaninLit0p(g,o);
            sides[side].push_back(copy[lit>>1]^(lit&1));
        }
    }
    int width=(int)sides[0].size(), result=-1;
    if ( pKnown )
        for ( int i=0; i<width; i++ ) pKnown[i]|=(sides[0][i]==sides[1][i]);
    if ( sides[0]==sides[1] ) result=1;
    else if ( Abc_Clock()<deadline )
    {
        for ( size_t i=0; i<sides[0].size(); i++ )
        {
            Gia_ManAppendCo(work,sides[0][i]); Gia_ManAppendCo(work,sides[1][i]);
        }
        Gia_ManHashStop(work);
        Cec_ParCec_t pars; Cec_ManCecSetDefaultParams(&pars);
        pars.fSilent=1; pars.nBTLimit=150;
        Cec_ParLimit_t limits={};
        limits.TimeToStop=deadline;
        Gia_Man_t * reduced=NULL;
        result=Cec_ManVerifyWithLimits(work,&pars,&limits,pKnown ? &reduced : NULL);
        if ( result==-1 && reduced && Gia_ManCoNum(reduced)==2*width )
            for ( int i=0; i<width; i++ )
                pKnown[i]|=(Gia_ObjFaninLit0p(reduced,Gia_ManCo(reduced,2*i))==
                            Gia_ObjFaninLit0p(reduced,Gia_ManCo(reduced,2*i+1)));
        if ( reduced ) Gia_ManStop(reduced);
    }
    if ( result==ACEC_MUL_DIFFERENT )
        result=Acec_MulCheckWitness(target,ref,work->pCexComb);
    if ( result==-1 && pKnown && pCertified && nBounds )
    {
        std::vector<char> equal(pKnown,pKnown+width);
        Acec_MulCloseBounds(bounds,nBounds,equal);
        std::copy(equal.begin(),equal.end(),pKnown);
        if ( std::find(equal.begin(),equal.end(),0)==equal.end() )
        {
            if ( !Gia_ManCoNum(work) )
            {
                for ( int v : sides[0] ) Gia_ManAppendCo(work,v);
                *pCertified=Gia_ManCleanup(work);
            }
            else
            {
                std::vector<int> indices(width);
                for ( int i=0; i<width; i++ ) indices[i]=2*i;
                *pCertified=Gia_ManDupCones(work,indices.data(),width,0);
            }
            result=1;
        }
    }
    Gia_ManStop(work);
    return result;
}

/**Function*************************************************************

  Synopsis    [Runs a bounded whole-reference equivalence check.]

***********************************************************************/
int Acec_MulQuick( Gia_Man_t * target, Gia_Man_t * ref, int nMillis )
{
    return Acec_MulProbe(target,ref,nMillis,NULL,NULL,0,NULL);
}

/**Function*************************************************************

  Synopsis    [Computes high product bits from operand prefixes.]

  Description [Let x,y be the top r operand bits. In units of
  2^(2N-2r), the full product is between L=x*y and (x+1)*(y+1),
  with a strict upper bound. Thus its integer prefix is in [L,H],
  with H=L+x+y. For bit j with H-L < 2^(j-1) the interval can cross
  at most one bit-j boundary. When it crosses, the next lower product
  bit is one just below the boundary and zero just above it.]

***********************************************************************/
static std::vector<int> Acec_MulTopRange( Gia_Man_t * p, const std::vector<int> & lower, int r )
{
    int width=(int)lower.size(), n=width/2;
    if ( !p || (width&1) || Gia_ManCiNum(p)<width || r<3 || r>n ) return {};
    int w=2*r;
    std::vector<int> x(w),y(w),lo(w),term(w),out=lower;
    for ( int i=0; i<r; i++ )
    {
        x[i]=2*Gia_ManCiIdToId(p,n-r+i);
        y[i]=2*Gia_ManCiIdToId(p,2*n-r+i);
    }
    auto add=[&](std::vector<int> & a,const std::vector<int> & b)
    {
        int carry=0;
        for ( int k=0; k<w; k++ )
        {
            int prop=Gia_ManHashXor(p,a[k],b[k]), gen=Gia_ManHashAnd(p,a[k],b[k]);
            a[k]=Gia_ManHashXor(p,prop,carry);
            carry=Gia_ManHashOr(p,gen,Gia_ManHashAnd(p,prop,carry));
        }
    };
    for ( int i=0; i<r; i++ )
    {
        std::fill(term.begin(),term.end(),0);
        for ( int j=0; j<r; j++ ) term[i+j]=Gia_ManHashAnd(p,x[i],y[j]);
        add(lo,term);
    }
    std::vector<int> hi=lo;
    add(hi,x); add(hi,y);
    for ( int offset=1; offset<=r-2; offset++ )
    {
        int i=width-offset, j=w-offset;
        int crosses=Gia_ManHashXor(p,lo[j],hi[j]);
        out[i]=Gia_ManHashXor(p,lo[j],Gia_ManHashAnd(p,crosses,lower[i-1]^1));
    }
    return out;
}

/**Function*************************************************************

  Synopsis    [Checks open outputs with certified arithmetic equalities.]

  Description [Independent constructions implement the same word on every
  input. Their equalities and previously verified target outputs are valid
  permanent SAT lemmas. A failed or interrupted query keeps the arithmetic
  cone. Only a proof that the whole discrepancy is impossible replaces it.]

***********************************************************************/
static void Acec_MulOutputSat( Gia_Man_t * p, const std::vector<std::vector<int>> & choices,
                               const std::vector<int> & actual, const std::vector<int> & differences,
                               std::vector<int> & bits, std::vector<int> & open, int & certified )
{
    if ( open.empty() || open.size()>48 || choices.size()<2 || Gia_ManObjNum(p)>1400000 ) return;
    std::vector<char> used(Gia_ManObjNum(p));
    std::vector<std::pair<int,int>> lemmas;
    for ( size_t i=0; i<actual.size(); i++ )
    {
        for ( size_t j=1; j<choices.size(); j++ )
            if ( choices[0][i]!=choices[j][i] ) lemmas.emplace_back(choices[0][i],choices[j][i]);
        if ( bits[i]==actual[i] && choices[0][i]!=actual[i] ) lemmas.emplace_back(choices[0][i],actual[i]);
    }
    if ( lemmas.empty() ) return;
    for ( auto pair : lemmas ) used[pair.first>>1]=used[pair.second>>1]=1;
    for ( int i : open ) used[differences[i]>>1]=1;
    CCaDiCaL * sat=ccadical_init();
    ccadical_set_option(sat,"quiet",1);
    auto lit=[](int v) { int id=(v>>1)+1; return v&1 ? -id : id; };
    auto clause=[&](int a,int b,int c=0)
    {
        ccadical_add(sat,a); ccadical_add(sat,b);
        if ( c ) ccadical_add(sat,c);
        ccadical_add(sat,0);
    };
    ccadical_add(sat,-1); ccadical_add(sat,0);
    for ( int id=Gia_ManObjNum(p)-1; id>0; id-- ) if ( used[id] )
    {
        Gia_Obj_t * o=Gia_ManObj(p,id);
        if ( !Gia_ObjIsAnd(o) ) continue;
        int v=id+1;
        if ( Gia_ObjIsMuxType(o) )
        {
            int a,b,c=Gia_ObjRecognizeMuxLits(p,o,&a,&b);
            used[c>>1]=used[a>>1]=used[b>>1]=1;
            int select=lit(c), on=lit(a), off=lit(b);
            clause(-select,-on,v); clause(-select,on,-v);
            clause(select,-off,v); clause(select,off,-v);
        }
        else
        {
            int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
            used[a>>1]=used[b>>1]=1;
            int x=lit(a), y=lit(b);
            clause(-v,x); clause(-v,y); clause(v,-x,-y);
        }
    }
    for ( auto pair : lemmas )
    {
        int a=lit(pair.first), b=lit(pair.second);
        clause(-a,b); clause(a,-b);
    }
    abctime end=Abc_Clock()+18*CLOCKS_PER_SEC, query=end;
    ccadical_set_terminate(sat,&query,[](void * stop) { return (int)(Abc_Clock()>=*(abctime *)stop); });
    std::vector<int> next;
    for ( int i : open )
    {
        if ( Abc_Clock()>=end ) { next.push_back(i); continue; }
        query=std::min<abctime>(end,Abc_Clock()+(open.size()<=3 ? 6 : 1)*(abctime)CLOCKS_PER_SEC);
        int bad=lit(differences[i]);
        ccadical_assume(sat,bad);
        ccadical_limit(sat,"conflicts",open.size()<=3 ? 30000 : 4500);
        if ( ccadical_solve(sat)!=20 ) { next.push_back(i); continue; }
        bits[i]=actual[i]; certified++;
        ccadical_add(sat,-bad); ccadical_add(sat,0);
    }
    ccadical_release(sat);
    open.swap(next);
}

/**Function*************************************************************

  Synopsis    [Proves constants in open discrepancy cones and rehashes their output drivers.]

***********************************************************************/
static void Acec_MulProveConstants( Gia_Man_t * work, const std::vector<int> & actual,
                                    std::vector<int> & differences, std::vector<int> & bits,
                                    std::vector<int> & open, int & certified )
{
    auto sim=Simulate(work);
    RarePatterns generator(work);
    auto inputs=generator.Generate(sim), more=Simulate(work,&inputs);
    std::map<int,int> frequencies;
    for ( int k : open )
    {
        std::set<int> seen;
        std::vector<std::pair<int,int>> stack={{differences[k],0}};
        while ( !stack.empty() )
        {
            auto item=stack.back(); stack.pop_back();
            int v=item.first,id=v>>1;
            if ( !id || !seen.insert(v).second ) continue;
            word expected=0-word(v&1);
            if ( sim[id]==expected && more[id]==expected ) frequencies[v]++;
            Gia_Obj_t * o=Gia_ManObj(work,id);
            if ( item.second>=5 || !Gia_ObjIsAnd(o) ) continue;
            stack.emplace_back(Gia_ObjFaninLit0(o,id),item.second+1);
            stack.emplace_back(Gia_ObjFaninLit1(o,id),item.second+1);
        }
    }
    std::vector<std::pair<int,int>> ordered;
    for ( auto f : frequencies ) if ( f.second>=2 ) ordered.emplace_back(-f.second,f.first);
    std::sort(ordered.begin(),ordered.end());
    std::map<int,int> constants;
    abctime limit=Abc_Clock()+10*CLOCKS_PER_SEC;
    for ( size_t j=0; j<std::min(size_t(24),ordered.size()) && Abc_Clock()<limit; j++ )
    {
        int v=ordered[j].second, pair[]={v,0};
        if ( Acec_MulCheckLocal(work,pair,2,NULL,0,j<3 ? 1800 : 450)==1 ) constants[v>>1]=v&1;
    }
    if ( !constants.empty() )
    {
        int size=Gia_ManObjNum(work);
        std::vector<int> mapped(size);
        for ( int id=1; id<size; id++ )
        {
            auto it=constants.find(id);
            if ( it!=constants.end() ) { mapped[id]=it->second; continue; }
            Gia_Obj_t * o=Gia_ManObj(work,id);
            if ( Gia_ObjIsCi(o) ) { mapped[id]=2*id; continue; }
            int a=Gia_ObjFaninLit0(o,id),b=Gia_ObjFaninLit1(o,id);
            mapped[id]=Gia_ManHashAnd(work,mapped[a>>1]^(a&1),mapped[b>>1]^(b&1));
        }
        std::vector<int> next;
        for ( int k : open )
        {
            int lit=differences[k], v=mapped[lit>>1]^(lit&1);
            differences[k]=v; bits[k]=Gia_ManHashXor(work,actual[k],v);
            if ( v ) next.push_back(k); else certified++;
        }
        open.swap(next);
    }
}

/**Function*************************************************************

  Synopsis    [Rehashes checked arithmetic alternatives under proven literal equalities.]

***********************************************************************/
static bool Acec_MulProveAliases( Gia_Man_t * work, const std::vector<std::vector<int>> & choices,
                                  const std::vector<int> & actual, std::vector<int> & bits,
                                  std::vector<int> & open, int & certified, XorFrontier & parity,
                                  const std::function<int(int,int,int)> & difference )
{
    int width=(int)bits.size(), count=(int)choices.size();
    // Equal product bits of independent arithmetic constructions are
    // unconditional lemmas. A verified low sum often exposes the carry
    // required by the next still-open cone, even in a prefix adder.
    Equalities aliases;
    ParityBasis linear(work);
    SharedCut cut(work,aliases);
    int size=Gia_ManObjNum(work);
    LiteralClasses classes;
    auto learn = [&](int a, int b)
    {
        if ( !classes.Merge(a,b) ) return false;
        if ( a!=b ) { aliases.Add(a,b); linear.Learn(a,b); }
        return true;
    };
    for ( int i=0; i<width; i++ )
    {
        for ( int j=1; j<count; j++ )
            if ( !learn(choices[0][i],choices[j][i]) ) return false;
        if ( bits[i]==actual[i] && !learn(choices[0][i],actual[i]) ) return false;
    }
    std::vector<int> mapped(size), own(size);
    auto map=[&](int v) { return mapped[v>>1]^(v&1); };
    for ( int id=1; id<size; id++ )
    {
        Gia_Obj_t * o=Gia_ManObj(work,id);
        if ( Gia_ObjIsCi(o) ) own[id]=2*id;
        else
        {
            int a=Gia_ObjFaninLit0(o,id), b=Gia_ObjFaninLit1(o,id);
            own[id]=Gia_ManHashAnd(work,map(a),map(b));
        }
        int r=classes.Root(2*id);
        mapped[id]=(r>>1)==id ? own[id] : map(r);
    }
    std::vector<int> next;
    abctime end=Abc_Clock()+12*CLOCKS_PER_SEC;
    for ( int i : open )
    {
        bool proved=false;
        std::vector<int> candidates;
        for ( const auto & c : choices )
        {
            int v=c[i];
            candidates.push_back(v); candidates.push_back(own[v>>1]^(v&1));
        }
        std::sort(candidates.begin(),candidates.end());
        candidates.erase(std::unique(candidates.begin(),candidates.end()),candidates.end());
        for ( int v : candidates )
        {
            int a=v,b=actual[i];
            linear.Cancel(a,b); parity.Cancel(a,b);
            if ( a==b || (Abc_Clock()<end && cut.Prove(a,b,1500,250,4)) ) { proved=true; break; }
        }
        if ( !proved && open.size()<=12 && Abc_Clock()<end )
        {
            int guard=1;
            for ( int step=1; step<=4; step++ )
                for ( int k : {i-step,i+step} ) if ( k>=0 && k<width && bits[k]==actual[k] )
                    for ( const auto & c : choices ) if ( c[k]!=actual[k] )
                        guard=Gia_ManHashAnd(work,guard,Gia_ManHashXor(work,c[k],actual[k])^1);
            for ( int v : candidates )
            {
                if ( Abc_Clock()>=end ) break;
                int diff=difference(v,actual[i],4);
                int pair[]={Gia_ManHashAnd(work,guard,diff),0};
                if ( !pair[0] || Acec_MulCheckLocal(work,pair,2,NULL,0,950)==1 ) { proved=true; break; }
            }
        }
        if ( proved )
        {
            bits[i]=actual[i]; certified++;
            for ( const auto & c : choices )
                if ( !learn(c[i],actual[i]) ) return false;
        }
        else next.push_back(i);
    }
    open.swap(next);
    return true;
}

/**Function*************************************************************

  Synopsis    [Certifies individual output cones of a derived multiplier.]

  Description [A shared full-width proof may spend its budget on one large
  carry cone. Subdivide unresolved output pairs and retain each established
  equality. All other outputs keep their original arithmetic definition.
  The caller borrows the target and transfers distinct derived graphs here.]

***********************************************************************/
Gia_Man_t * Acec_MulPolishChoices( Gia_Man_t * target, Gia_Man_t ** refs, int count, int fVerbose, const int * bounds, int nBounds )
{
    if ( !refs || count<=0 ) return NULL;
    bool valid = target && !Gia_ManRegNum(target) && Gia_ManCoNum(target)>0 &&
                 nBounds>=0 && (!nBounds || bounds);
    std::set<Gia_Man_t *> owned;
    for ( int j=0; j<count; j++ )
    {
        Gia_Man_t * ref=refs[j];
        if ( !ref || ref==target || !owned.insert(ref).second ) valid=false;
        else if ( valid && (Gia_ManRegNum(ref) || Gia_ManCiNum(ref)!=Gia_ManCiNum(target) ||
                            Gia_ManCoNum(ref)!=Gia_ManCoNum(target)) ) valid=false;
    }
    if ( !valid )
    {
        Abc_Print(-1,"&mulmatch: incompatible arithmetic alternatives.\n");
        for ( Gia_Man_t * ref : owned ) Gia_ManStop(ref);
        return NULL;
    }
    int width=Gia_ManCoNum(target), i;
    std::vector<int> tc(Gia_ManObjNum(target)), bits(width), actual(width), open;
    std::vector<std::vector<int>> choices(count,std::vector<int>(width));
    Gia_Man_t * work=Gia_ManStart(Gia_ManObjNum(refs[0])+Gia_ManObjNum(target));
    work->pName=Abc_UtilStrsav(refs[0]->pName);
    Gia_ManHashStart(work);
    for ( i=0; i<Gia_ManCiNum(target); i++ ) tc[Gia_ManCiIdToId(target,i)]=Gia_ManAppendCi(work);
    Gia_Obj_t * obj;
    Gia_ManForEachAnd(target,obj,i) tc[i]=CopyGate(work,target,obj,i,tc);
    for ( int j=0; j<count; j++ )
    {
        Gia_Man_t * ref=refs[j];
        std::vector<int> copy(Gia_ManObjNum(ref));
        for ( i=0; i<Gia_ManCiNum(ref); i++ ) copy[Gia_ManCiIdToId(ref,i)]=tc[Gia_ManCiIdToId(target,i)];
        Gia_ManForEachAnd(ref,obj,i) copy[i]=CopyGate(work,ref,obj,i,copy);
        for ( i=0; i<width; i++ )
        {
            int v=Gia_ObjFaninLit0p(ref,Gia_ManCo(ref,i));
            choices[j][i]=copy[v>>1]^(v&1);
        }
        Gia_ManStop(ref);
    }
    std::vector<word> signatures;
    if ( count>1 )
    {
        signatures=Simulate(work);
        for ( int j=1; j<count; j++ )
            if ( !SameProductSignatures(signatures,choices[0].data(),choices[j].data(),width) )
            {
                Gia_ManStop(work);
                return NULL;
            }
    }
    XorFrontier parity(work);
    std::function<int(int,int,int)> difference=[&](int a,int b,int depth)
    {
        if ( a==b || a==(b^1) ) return a^b;
        if ( depth )
            for ( int side=0; side<2; side++ )
            {
                int value=side ? b : a, mux=side ? a : b;
                Gia_Obj_t * o=Gia_ManObj(work,mux>>1);
                if ( !Gia_ObjIsAnd(o) || !Gia_ObjIsMuxType(o) ) continue;
                int t,e,c=Gia_ObjRecognizeMuxLits(work,o,&t,&e);
                t^=mux&1; e^=mux&1;
                if ( t==value ) return Gia_ManHashAnd(work,c^1,difference(value,e,depth-1));
                if ( e==value ) return Gia_ManHashAnd(work,c,difference(value,t,depth-1));
            }
        parity.Cancel(a,b);
        return Gia_ManHashXor(work,a,b);
    };
    std::vector<int> differences(width);
    for ( i=0; i<width; i++ )
    {
        int x=Gia_ObjFaninLit0p(target,Gia_ManCo(target,i));
        actual[i]=tc[x>>1]^(x&1); bits[i]=choices[0][i];
        if ( count>1 && bits[i]!=actual[i] )
        {
            // Every independently derived product agrees even on a faulty
            // target. One structural match suffices for this bit, and any
            // remaining discrepancy must occur in every derivation.
            int diff=1;
            for ( const auto & c : choices ) if ( c[i]==actual[i] ) { diff=0; break; }
            for ( int j=0; j<count && diff; j++ )
                diff=Gia_ManHashAnd(work,diff,difference(choices[j][i],actual[i],3));
            bits[i]=Gia_ManHashXor(work,actual[i],diff);
        }
        differences[i]=difference(bits[i],actual[i],4);
        if ( !differences[i] ) bits[i]=actual[i];
        if ( actual[i]!=bits[i] ) open.push_back(i);
    }
    int certified=0;
    auto tighten=[&]()
    {
        if ( !nBounds || open.empty() ) return;
        std::vector<char> equal(width);
        for ( int k=0; k<width; k++ ) equal[k]=(bits[k]==actual[k]);
        Acec_MulCloseBounds(bounds,nBounds,equal);
        size_t keep=0;
        for ( int k : open )
        {
            if ( !equal[k] ) open[keep++]=k;
            else { bits[k]=actual[k]; differences[k]=0; certified++; }
        }
        open.resize(keep);
    };
    tighten();
    abctime stop=Abc_Clock()+40*CLOCKS_PER_SEC;
    if ( open.size()>=4 )
    {
        Acec_MulProveConstants(work,actual,differences,bits,open,certified);
        tighten();
    }
    for ( int block : {32,8,2,1} )
    {
        std::vector<int> next;
        for ( int j=0; j<(int)open.size(); j+=block )
        {
            int n=std::min(block,(int)open.size()-j);
            if ( Abc_Clock()>=stop ) { next.insert(next.end(),open.begin()+j,open.end()); break; }
            std::vector<int> pairs;
            std::vector<char> yes(n);
            for ( int k=j; k<j+n; k++ )
            {
                int index=open[k];
                if ( block==32 || block==2 ) { pairs.push_back(differences[index]); pairs.push_back(0); }
                else { pairs.push_back(actual[index]); pairs.push_back(bits[index]); }
            }
            Acec_MulCheckPairs(work,pairs.data(),(int)pairs.size(),NULL,0,block==1 ? 2200 : 1300,yes.data());
            for ( int k=0; k<n; k++ )
            {
                int index=open[j+k];
                if ( yes[k] ) { bits[index]=actual[index]; certified++; }
                else next.push_back(index);
            }
        }
        open.swap(next); tighten();
        if ( open.empty() || Abc_Clock()>=stop ) break;
    }
    if ( nBounds && Gia_ManCiNum(work)==width && !(width&1) && !open.empty() && open.back()>=width-6 )
    {
        // Every rebuilt bit is an exact product bit even on a faulty
        // target. A checked adjacent output can therefore replace the
        // entire carry cone in this independent high-end construction.
        for ( int r=3; r<=std::min(8,width/2); r++ )
        {
            std::vector<int> range=Acec_MulTopRange(work,bits,r);
            if ( signatures.empty() ) signatures=Simulate(work);
            else SimulateGates(work,signatures,(int)signatures.size());
            if ( range.size()!=bits.size() || !SameProductSignatures(signatures,choices[0].data(),range.data(),width) )
            {
                Gia_ManStop(work);
                return NULL;
            }
            for ( int k : open ) if ( k>=width-r+2 )
            {
                int err=difference(range[k],actual[k],4);
                differences[k]=Gia_ManHashAnd(work,differences[k],err);
                bits[k]=Gia_ManHashXor(work,actual[k],differences[k]);
            }
            choices.push_back(std::move(range));
        }
        std::vector<int> next;
        for ( int k : open )
            if ( bits[k]==actual[k] ) certified++; else next.push_back(k);
        open.swap(next); tighten();
    }
    if ( choices.size()>=2 && !open.empty() && open.size()<=64 )
    {
        if ( !Acec_MulProveAliases(work,choices,actual,bits,open,certified,parity,difference) )
        {
            Gia_ManStop(work);
            return NULL;
        }
        tighten();
    }
    Acec_MulOutputSat(work,choices,actual,differences,bits,open,certified);
    tighten();
    for ( int v : bits ) Gia_ManAppendCo(work,v);
    Gia_ManHashStop(work);
    Gia_Man_t * clean=Gia_ManCleanup(work);
    Gia_ManStop(work);
    if ( fVerbose ) Abc_Print(1,"&mulmatch: %d additional product bits certified, %d arithmetic output cones retained.\n",certified,(int)open.size());
    return clean;
}

/**Function*************************************************************

  Synopsis    [Polishes one or two independently derived product graphs.]

***********************************************************************/
Gia_Man_t * Acec_MulPolish( Gia_Man_t * target, Gia_Man_t * ref, Gia_Man_t * other, int fVerbose )
{
    Gia_Man_t * choices[]={ref,other};
    return Acec_MulPolishChoices(target,choices,other ? 2 : 1,fVerbose,NULL,0);
}

ABC_NAMESPACE_IMPL_END
