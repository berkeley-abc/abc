/**CFile****************************************************************

  FileName    [abcDaomap.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [ABC command implementations.]

  Synopsis    [DAOmap on the gates of an ABC logic network.]

  Description [Reimplements the algorithm of Deming Chen and Jason Cong,
  "DAOmap: A Depth-optimal Area Optimization Mapping Algorithm for FPGA
  Designs", ICCAD 2004. Equation and figure numbers refer to the paper.]

  Author      [ABC contributors]

  Date        [December 2026]

***********************************************************************/

#include "base/abc/abc.h"
#include "base/io/ioAbc.h"
#include "base/main/main.h"
#include "misc/extra/extra.h"
#include "misc/util/utilTruth.h"
#include <float.h>

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

#define DAO_MAX_LUT 6

typedef struct Dao_Cut_t_ Dao_Cut_t;
struct Dao_Cut_t_
{
    int         nLeaves;
    int         Leaves[DAO_MAX_LUT]; // original object IDs, in increasing order
    int         nNodes;              // gates in the cone, excluding its leaves
    int         nDupNodes;           // numerator of the sum of the penalties in (7)
    int         Arrival;
    double      Area;
};

typedef struct Dao_Node_t_ Dao_Node_t;
struct Dao_Node_t_
{
    Dao_Cut_t * pCuts;
    int         nCuts, nCap;
    int         iBest;               // minimum area among the fastest cuts
    int         Arrival;
    double      Area;
    int         Required, iSelected;
    Abc_Obj_t * pWireDriver;         // source of an output-name buffer
    int         nFanouts;            // observable edges after resolving these wires
    int         nUses;               // fanouts in this LUT cover
    int         nCovers;             // LUTs containing this gate in this pass
    int         fTentative, fDuplicated; // accumulated from completed passes
    unsigned    Visit;
    int         nConeRefs;           // fanouts inside the cone being examined
    word        Truth;               // function in the variables of that cut
};

typedef struct Dao_Man_t_ Dao_Man_t;
struct Dao_Man_t_
{
    Abc_Ntk_t * pNtk;
    int         nLutSize, Depth;
    Dao_Node_t * pNodes;             // indexed by original object ID
    Vec_Ptr_t * vOrder;              // gates reachable from POs and latch inputs
    Vec_Ptr_t * vCone;               // interior gates in topological order
    unsigned    Visit;
};

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Returns the gate or combinational input driving one fanin.]

  Description [A BLIF netlist has a signal net between the gates. A logic
  network connects its gates directly.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Abc_Obj_t * Dao_RawFanin( Abc_Obj_t * pObj, int i )
{
    return Abc_ObjFanin0Ntk( Abc_ObjFanin(pObj, i) );
}

/**Function*************************************************************

  Synopsis    [Returns a fanin driver after resolving an output-name buffer.]

  Description []

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Abc_Obj_t * Dao_Fanin( Dao_Man_t * p, Abc_Obj_t * pObj, int i )
{
    Abc_Obj_t * pFanin = Dao_RawFanin( pObj, i );
    Abc_Obj_t * pDriver = p->pNodes[pFanin->Id].pWireDriver;
    return pDriver ? pDriver : pFanin;
}

/**Function*************************************************************

  Synopsis    [Orders the observable gates by input level and counts their fanouts.]

  Description [Treats one-input buffers at combinational outputs as signal
  aliases. Gates on the same level retain their original object order.]

  SideEffects [Sets the wire drivers and fanout counts and replaces the DFS order.]

  SeeAlso     []

***********************************************************************/
static void Dao_PrepareGraph( Dao_Man_t * p )
{
    Abc_Obj_t * pObj, * pDriver;
    Vec_Vec_t * vLevels = Vec_VecAlloc( 32 );
    Vec_Ptr_t * vLevel;
    int i, k;
    Abc_NtkForEachCo( p->pNtk, pObj, i )
    {
        pDriver = Dao_RawFanin( pObj, 0 );
        if ( Abc_ObjIsNode(pDriver) && Abc_ObjFaninNum(pDriver) == 1 &&
             Abc_SopIsBuf((char *)pDriver->pData) )
            p->pNodes[pDriver->Id].pWireDriver = Dao_RawFanin( pDriver, 0 );
    }
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        if ( p->pNodes[pObj->Id].pWireDriver )
        {
            p->pNodes[pObj->Id].pWireDriver = Dao_Fanin( p, pObj, 0 );
            continue;
        }
        // Use Arrival as a scratch level until delay propagation starts.
        p->pNodes[pObj->Id].Arrival = 1;
        for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
        {
            Dao_Node_t * pLeaf = &p->pNodes[Dao_Fanin(p, pObj, k)->Id];
            pLeaf->nFanouts++;
            p->pNodes[pObj->Id].Arrival = Abc_MaxInt( p->pNodes[pObj->Id].Arrival, pLeaf->Arrival + 1 );
        }
    }
    // Section 2 defines levels from the inputs. Within each level use the
    // original object order, so cut selection has a deterministic order.
    Abc_NtkForEachNode( p->pNtk, pObj, i )
        if ( p->pNodes[pObj->Id].Arrival > 0 )
            Vec_VecPush( vLevels, p->pNodes[pObj->Id].Arrival, pObj );
    Vec_PtrClear( p->vOrder );
    Vec_VecForEachLevel( vLevels, vLevel, i )
        Vec_PtrAppend( p->vOrder, vLevel );
    Vec_VecFree( vLevels );
    Abc_NtkForEachCo( p->pNtk, pObj, i )
        p->pNodes[Dao_Fanin(p, pObj, 0)->Id].nFanouts++;
}

/**Function*************************************************************

  Synopsis    [Merges the sorted leaves of two cuts up to the LUT size.]

  Description [Returns one for a feasible union in equation (1). On failure the
  caller discards the partial result.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Dao_Union( Dao_Cut_t * pRes, Dao_Cut_t * pA, Dao_Cut_t * pB, int K )
{
    int i = 0, j = 0, n = 0, Id;
    while ( i < pA->nLeaves || j < pB->nLeaves )
    {
        if ( n == K )
            return 0;
        if ( j == pB->nLeaves || (i < pA->nLeaves && pA->Leaves[i] < pB->Leaves[j]) )
            Id = pA->Leaves[i++];
        else
        {
            Id = pB->Leaves[j++];
            if ( i < pA->nLeaves && pA->Leaves[i] == Id )
                i++;
        }
        pRes->Leaves[n++] = Id;
    }
    pRes->nLeaves = n;
    return 1;
}

/**Function*************************************************************

  Synopsis    [Tests whether every leaf of one cut occurs in the other.]

  Description [Both leaf lists are sorted by object ID.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Dao_IsSubset( Dao_Cut_t * pSmall, Dao_Cut_t * pLarge )
{
    int i = 0, j;
    if ( pSmall->nLeaves > pLarge->nLeaves )
        return 0;
    for ( j = 0; j < pLarge->nLeaves && i < pSmall->nLeaves; j++ )
        if ( pSmall->Leaves[i] == pLarge->Leaves[j] )
            i++;
    return i == pSmall->nLeaves;
}

/**Function*************************************************************

  Synopsis    [Adds a cut and removes cuts absorbed by its leaf set.]

  Description [Implements Boolean absorption in equation (1). Equal cuts
  retain the smaller duplication penalty of equation (7).]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Dao_InsertCut( Dao_Node_t * pNode, Dao_Cut_t * pCut )
{
    int i, n = 0;
    for ( i = 0; i < pNode->nCuts; i++ )
        if ( Dao_IsSubset(&pNode->pCuts[i], pCut) )
        {
            if ( pNode->pCuts[i].nLeaves == pCut->nLeaves )
                pNode->pCuts[i].nDupNodes = Abc_MinInt(pNode->pCuts[i].nDupNodes, pCut->nDupNodes);
            return;
        }
    for ( i = 0; i < pNode->nCuts; i++ )
        if ( !Dao_IsSubset(pCut, &pNode->pCuts[i]) )
            pNode->pCuts[n++] = pNode->pCuts[i];
    if ( n == pNode->nCap )
    {
        pNode->nCap = n ? 2 * n : 8;
        pNode->pCuts = ABC_REALLOC( Dao_Cut_t, pNode->pCuts, pNode->nCap );
    }
    pNode->pCuts[n++] = *pCut;
    pNode->nCuts = n;
}

/**Function*************************************************************

  Synopsis    [Enumerates feasible unions of cuts over the fanins of one gate.]

  Description [Equation (1) offers the fanin itself or one of its cuts. The
  two-subcut penalty of equation (6) extends to multi-input gates.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Dao_Combine_rec( Dao_Man_t * p, Abc_Obj_t * pRoot, int iFanin, Dao_Cut_t * pPartial )
{
    Abc_Obj_t * pFanin;
    Dao_Node_t * pNode;
    Dao_Cut_t Unit = {0}, Next = {0}, * pSub;
    int i;
    if ( iFanin == Abc_ObjFaninNum(pRoot) )
    {
        Dao_InsertCut( &p->pNodes[pRoot->Id], pPartial );
        return;
    }
    pFanin = Dao_Fanin(p, pRoot, iFanin);
    pNode = &p->pNodes[pFanin->Id];
    // The singleton alternative in (1) contains the fanin vertex itself.
    // This is its size for the estimate (7), not a LUT in the final cover.
    Unit.nNodes = 1;
    Unit.nLeaves = 1;
    Unit.Leaves[0] = pFanin->Id;
    for ( i = -1; i < pNode->nCuts; i++ )
    {
        pSub = i == -1 ? &Unit : &pNode->pCuts[i];
        if ( !Dao_Union(&Next, pPartial, pSub, p->nLutSize) )
            continue;
        Next.nDupNodes = pPartial->nDupNodes;
        if ( p->pNodes[pFanin->Id].nFanouts > 1 )
            Next.nDupNodes += pSub->nNodes;
        Dao_Combine_rec( p, pRoot, iFanin + 1, &Next );
    }
}

/**Function*************************************************************

  Synopsis    [Visits interior gates in fanin order and counts cone references.]

  Description [Cut leaves are marked before traversal. Each interior gate is
  appended once, after its fanins.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Dao_VisitCone_rec( Dao_Man_t * p, Abc_Obj_t * pObj )
{
    Dao_Node_t * pNode = &p->pNodes[pObj->Id];
    Abc_Obj_t * pFanin;
    int i;
    if ( pNode->Visit == p->Visit )
        return;
    pNode->Visit = p->Visit;
    pNode->nConeRefs = 0;
    assert( Abc_ObjIsNode(pObj) );
    for ( i = 0; i < Abc_ObjFaninNum(pObj); i++ )
    {
        pFanin = Dao_Fanin( p, pObj, i );
        Dao_VisitCone_rec( p, pFanin );
        p->pNodes[pFanin->Id].nConeRefs++;
    }
    Vec_PtrPush( p->vCone, pObj );
}

/**Function*************************************************************

  Synopsis    [Collects the gates between a cut root and its leaves.]

  Description []

  SideEffects [Reuses the manager traversal marks and cone vector.]

  SeeAlso     []

***********************************************************************/
static void Dao_CollectCone( Dao_Man_t * p, Abc_Obj_t * pRoot, Dao_Cut_t * pCut )
{
    int i;
    if ( ++p->Visit == 0 )
    {
        for ( i = 0; i < Abc_NtkObjNumMax(p->pNtk); i++ )
            p->pNodes[i].Visit = 0;
        p->Visit = 1;
    }
    Vec_PtrClear( p->vCone );
    for ( i = 0; i < pCut->nLeaves; i++ )
    {
        p->pNodes[pCut->Leaves[i]].Visit = p->Visit;
        p->pNodes[pCut->Leaves[i]].nConeRefs = 0;
    }
    Dao_VisitCone_rec( p, pRoot );
}

/**Function*************************************************************

  Synopsis    [Computes the arrival time and forward area estimate for one cut.]

  Description [Uses equations (2) through (7). Each reconvergent stem inside
  the cut is counted once, as in Figure 3.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Dao_ScoreCut( Dao_Man_t * p, Abc_Obj_t * pRoot, Dao_Cut_t * pCut )
{
    Abc_Obj_t * pObj;
    int i, nReconvergent = 0, Arrival = 0;
    double Area = 0;
    Dao_CollectCone( p, pRoot, pCut );
    pCut->nNodes = Vec_PtrSize( p->vCone );
    if ( pCut->nLeaves == 0 )
        return; // constant cone, zero arrival time and zero propagated cost
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vCone, pObj, i )
        nReconvergent += p->pNodes[pObj->Id].nConeRefs > 1;
    for ( i = 0; i < pCut->nLeaves; i++ )
    {
        pObj = Abc_NtkObj(p->pNtk, pCut->Leaves[i]);
        Arrival = Abc_MaxInt( Arrival, p->pNodes[pObj->Id].Arrival );
        Area += p->pNodes[pObj->Id].Area / p->pNodes[pObj->Id].nFanouts;
    }
    pCut->Arrival = Arrival + 1;
    pCut->Area = Area + 0.8 * pCut->nLeaves /
        (pCut->nNodes + 0.4 * (p->pNodes[pRoot->Id].nFanouts + nReconvergent))
        + (double)pCut->nDupNodes / pCut->nLeaves;
}

/**Function*************************************************************

  Synopsis    [Computes each reachable gate's cuts and the minimum output depth.]

  Description [At each gate, area breaks ties among minimum-arrival cuts.
  Returns zero if a gate has no structural cut of the requested size.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Dao_Enumerate( Dao_Man_t * p )
{
    Abc_Obj_t * pObj;
    Dao_Cut_t Empty = {0};
    int i, k;
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        Dao_Combine_rec( p, pObj, 0, &Empty );
        if ( pNode->nCuts == 0 )
        {
            Abc_Print( -1, "daomap: node %s has no structural %d-feasible cut.\n",
                Abc_ObjName(Abc_ObjFanout0Ntk(pObj)), p->nLutSize );
            return 0;
        }
        pNode->Arrival = ABC_INFINITY;
        for ( k = 0; k < pNode->nCuts; k++ )
        {
            Dao_Cut_t * pCut = &pNode->pCuts[k];
            Dao_ScoreCut( p, pObj, pCut );
            if ( pCut->Arrival < pNode->Arrival ||
                 (pCut->Arrival == pNode->Arrival && pCut->Area < pNode->Area) )
            {
                pNode->iBest = k;
                pNode->Arrival = pCut->Arrival;
                pNode->Area = pCut->Area;
            }
        }
    }
    Abc_NtkForEachCo( p->pNtk, pObj, i )
        p->Depth = Abc_MaxInt( p->Depth, p->pNodes[Dao_Fanin(p, pObj, 0)->Id].Arrival );
    return 1;
}

/**Function*************************************************************

  Synopsis    [Computes the probing credit for one candidate cut.]

  Description [Section 4.4.2 describes three credits without specifying their
  magnitudes. Each occurrence receives the same fixed credit.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static double Dao_Probe( Dao_Man_t * p, Abc_Obj_t * pRoot, Dao_Cut_t * pCut )
{
    const double Credit = 0.01;
    Abc_Obj_t * pObj;
    int i, nCredits = p->pNodes[pRoot->Id].fDuplicated;
    Dao_CollectCone( p, pRoot, pCut );
    for ( i = 0; i < pCut->nLeaves; i++ )
    {
        Dao_Node_t * pLeaf = &p->pNodes[pCut->Leaves[i]];
        // One LUT consumes all of this input's former fanout edges.
        nCredits += pLeaf->nConeRefs > 1 && pLeaf->nConeRefs == pLeaf->nFanouts;
        nCredits += pLeaf->fDuplicated;
    }
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vCone, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        // Both branches of a previously duplicated stem end inside this LUT.
        nCredits += pNode->fDuplicated && pNode->nConeRefs > 1 &&
                    pNode->nConeRefs == pNode->nFanouts;
    }
    return Credit * nCredits;
}

/**Function*************************************************************

  Synopsis    [Chooses a feasible cut at the required time of a gate.]

  Description [Figure 5 uses the forward choice for a critical gate and
  scores sharing, slack and probing credits for other gates.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Dao_PickCut( Dao_Man_t * p, Abc_Obj_t * pRoot )
{
    Dao_Node_t * pNode = &p->pNodes[pRoot->Id];
    double BestCost = DBL_MAX;
    int i, k, iBest = pNode->iBest;
    assert( pNode->Required >= pNode->Arrival );
    if ( pNode->Required == pNode->Arrival )
        return iBest;
    for ( i = 0; i < pNode->nCuts; i++ )
    {
        Dao_Cut_t * pCut = &pNode->pCuts[i];
        int nShared = 0, Slack = pNode->Required - pCut->Arrival;
        double Divisor, Cost;
        if ( Slack < 0 )
            continue;
        for ( k = 0; k < pCut->nLeaves; k++ )
        {
            Dao_Node_t * pLeaf = &p->pNodes[pCut->Leaves[k]];
            if ( pLeaf->Required != ABC_INFINITY || pLeaf->fTentative )
                nShared++;
        }
        Divisor = nShared > 1 ? nShared : (nShared == 1 ? 1.15 : 1.0);
        Cost = pCut->Area / Divisor - 0.3 * Slack - Dao_Probe(p, pRoot, pCut);
        if ( Cost < BestCost )
        {
            BestCost = Cost;
            iBest = i;
        }
    }
    return iBest;
}

/**Function*************************************************************

  Synopsis    [Selects one LUT cover in reverse gate order and returns its size.]

  Description [Figure 4 propagates the required times from the outputs to
  selected cut leaves, then profiles duplication for the next pass.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Dao_Select( Dao_Man_t * p )
{
    Abc_Obj_t * pObj, * pGate;
    int i, k, nLuts = 0;
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        pNode->Required = ABC_INFINITY;
        pNode->iSelected = -1;
        pNode->nCovers = 0;
        pNode->nUses = 0;
    }
    Abc_NtkForEachCi( p->pNtk, pObj, i )
    {
        p->pNodes[pObj->Id].Required = ABC_INFINITY;
        p->pNodes[pObj->Id].nUses = 0;
    }
    Abc_NtkForEachCo( p->pNtk, pObj, i )
    {
        Dao_Node_t * pDriver = &p->pNodes[Dao_Fanin(p, pObj, 0)->Id];
        pDriver->Required = p->Depth;
        pDriver->nUses++;
    }
    Vec_PtrForEachEntryReverse( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        Dao_Cut_t * pCut;
        if ( pNode->Required == ABC_INFINITY )
            continue;
        pNode->iSelected = Dao_PickCut( p, pObj );
        pCut = &pNode->pCuts[pNode->iSelected];
        nLuts++;
        for ( k = 0; k < pCut->nLeaves; k++ )
        {
            Dao_Node_t * pLeaf = &p->pNodes[pCut->Leaves[k]];
            pLeaf->nUses++;
            pLeaf->Required = Abc_MinInt( pLeaf->Required, pNode->Required - 1 );
        }
        Dao_CollectCone( p, pObj, pCut );
        Vec_PtrForEachEntry( Abc_Obj_t *, p->vCone, pGate, k )
            p->pNodes[pGate->Id].nCovers++;
    }
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        // Profile branch points of the actual cover for subsequent passes.
        // The fanout > 3 rule in Sec. 5.2 applies to single-pass manual profiling.
        pNode->fTentative |= pNode->iSelected >= 0 && pNode->nUses > 1;
        pNode->fDuplicated |= pNode->nCovers > 1;
    }
    return nLuts;
}

/**Function*************************************************************

  Synopsis    [Evaluates a gate SOP on its fanins' cut truth tables.]

  Description [Handles ordinary and complemented covers and the ABC XOR form.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static word Dao_GateTruth( Dao_Man_t * p, Abc_Obj_t * pObj )
{
    char * pSop = (char *)pObj->pData, * pCube;
    word Truth = 0;
    int k;
    if ( Abc_SopIsExorType(pSop) )
    {
        for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
            Truth ^= p->pNodes[Dao_Fanin(p, pObj, k)->Id].Truth;
    }
    else
    {
        Abc_SopForEachCube( pSop, Abc_ObjFaninNum(pObj), pCube )
        {
            word Cube = ~(word)0;
            for ( k = 0; k < Abc_ObjFaninNum(pObj); k++ )
            {
                word Fanin = p->pNodes[Dao_Fanin(p, pObj, k)->Id].Truth;
                if ( pCube[k] == '1' )
                    Cube &= Fanin;
                else if ( pCube[k] == '0' )
                    Cube &= ~Fanin;
            }
            Truth |= Cube;
        }
    }
    return Abc_SopIsComplement(pSop) ? ~Truth : Truth;
}

/**Function*************************************************************

  Synopsis    [Builds an SOP logic network from the selected LUT cover.]

  Description [Each LUT function is evaluated on the original gates. Restores
  output aliases and copies external don't-cares when present.]

  SideEffects [Uses and then clears the input network's copy pointers.]

  SeeAlso     []

***********************************************************************/
static Abc_Ntk_t * Dao_Derive( Dao_Man_t * p )
{
    Abc_Ntk_t * pNew = Abc_NtkStartFrom( p->pNtk, ABC_NTK_LOGIC, ABC_FUNC_SOP );
    Mem_Flex_t * pSops = (Mem_Flex_t *)pNew->pManFunc;
    Vec_Int_t * vCover = Vec_IntAlloc( 64 );
    Abc_Obj_t * pObj, * pGate;
    int i, k;
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
    {
        Dao_Node_t * pNode = &p->pNodes[pObj->Id];
        Dao_Cut_t * pCut;
        if ( pNode->iSelected < 0 )
            continue;
        pCut = &pNode->pCuts[pNode->iSelected];
        pObj->pCopy = Abc_NtkCreateNode( pNew );
        Abc_ObjAssignName( pObj->pCopy, Abc_ObjName(Abc_ObjFanout0Ntk(pObj)), NULL );
        for ( k = 0; k < pCut->nLeaves; k++ )
        {
            Abc_Obj_t * pLeaf = Abc_NtkObj(p->pNtk, pCut->Leaves[k]);
            Abc_ObjAddFanin( pObj->pCopy, pLeaf->pCopy );
            p->pNodes[pLeaf->Id].Truth = s_Truths6[k];
        }
        Dao_CollectCone( p, pObj, pCut );
        Vec_PtrForEachEntry( Abc_Obj_t *, p->vCone, pGate, k )
            p->pNodes[pGate->Id].Truth = Dao_GateTruth( p, pGate );
        if ( pNode->Truth == 0 || ~pNode->Truth == 0 )
        {
            // Keep the structural pins even if the cut function is constant.
            char * pSop = Abc_SopStart( pSops, 1, pCut->nLeaves );
            pSop[pCut->nLeaves + 1] = pNode->Truth ? '1' : '0';
            pObj->pCopy->pData = pSop;
        }
        else
            pObj->pCopy->pData = Abc_SopCreateFromTruthIsop( pSops, pCut->nLeaves, &pNode->Truth, vCover );
    }
    Vec_IntFree( vCover );
    Abc_NtkForEachCo( p->pNtk, pObj, i )
    {
        Abc_Obj_t * pDriver = Dao_RawFanin( pObj, 0 );
        if ( p->pNodes[pDriver->Id].pWireDriver )
            pDriver->pCopy = p->pNodes[pDriver->Id].pWireDriver->pCopy;
    }
    Abc_NtkFinalize( p->pNtk, pNew );
    if ( p->pNtk->pExdc )
        pNew->pExdc = Abc_NtkIsNetlist(p->pNtk->pExdc) ?
            Abc_NtkToLogic(p->pNtk->pExdc) : Abc_NtkDup(p->pNtk->pExdc);
    Abc_NtkCleanCopy( p->pNtk );
    if ( Abc_NtkCheck(pNew) )
        return pNew;
    Abc_Print( -1, "daomap: mapped network failed ABC's consistency check.\n" );
    Abc_NtkDelete( pNew );
    return NULL;
}

/**Function*************************************************************

  Synopsis    [Maps a flat SOP network using three DAOmap cut-selection passes.]

  Description [Returns the new logic network or NULL when mapping fails.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static Abc_Ntk_t * Dao_Map( Abc_Ntk_t * pNtk, int K, int fVerbose )
{
    Dao_Man_t Man = {0}, * p = &Man;
    Abc_Ntk_t * pNew = NULL;
    Abc_Obj_t * pObj;
    int i, nLuts;
    if ( Abc_NtkCiNum(pNtk) == 0 && Abc_NtkCoNum(pNtk) == 0 )
    {
        Abc_Print( -1, "daomap: the network has no combinational inputs or outputs.\n" );
        return NULL;
    }
    p->pNtk = pNtk;
    p->nLutSize = K;
    p->pNodes = ABC_CALLOC( Dao_Node_t, Abc_NtkObjNumMax(pNtk) );
    p->vOrder = Abc_NtkDfsIter( pNtk, 0 );
    p->vCone = Vec_PtrAlloc( 32 );
    if ( fVerbose )
        Abc_Print( 1, "DAOmap: %d input gates, %d-input LUTs.\n", Abc_NtkNodeNum(pNtk), K );
    Dao_PrepareGraph( p );
    // The paper fixes the arrival of a PI at zero but does not specify its
    // initial area estimate in (3). Use one singleton source, distributed
    // across its fanouts like the other sources. A CI never produces a LUT.
    Abc_NtkForEachCi( pNtk, pObj, i )
        p->pNodes[pObj->Id].Area = 1.0;
    if ( Dao_Enumerate(p) )
    {
        for ( i = 0; i < 3; i++ )
        {
            nLuts = Dao_Select( p );
            if ( fVerbose )
                Abc_Print( 1, "DAOmap pass %d: %d LUTs, depth %d.\n", i + 1, nLuts, p->Depth );
        }
        pNew = Dao_Derive( p );
    }
    Vec_PtrForEachEntry( Abc_Obj_t *, p->vOrder, pObj, i )
        ABC_FREE( p->pNodes[pObj->Id].pCuts );
    Vec_PtrFree( p->vOrder );
    Vec_PtrFree( p->vCone );
    ABC_FREE( p->pNodes );
    return pNew;
}

/**Function*************************************************************

  Synopsis    [Runs DAOmap on the current SOP network or a flat BLIF file.]

  Description []

  SideEffects [Installs the mapped network after successful mapping.]

  SeeAlso     []

***********************************************************************/
int Abc_CommandDaomap( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Abc_Ntk_t * pNtk = Abc_FrameReadNtk(pAbc), * pFileNtk = NULL, * pNew;
    char * pFileName;
    int c, K = 5, fVerbose = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "K:vh")) != EOF )
    {
        switch ( c )
        {
        case 'K':
            if ( globalUtilOptarg[0] < '2' || globalUtilOptarg[0] > '0' + DAO_MAX_LUT ||
                 globalUtilOptarg[1] != 0 )
                goto usage;
            K = globalUtilOptarg[0] - '0';
            break;
        case 'v':
            fVerbose ^= 1;
            break;
        default:
            goto usage;
        }
    }
    if ( argc - globalUtilOptind > 1 )
        goto usage;
    pFileName = globalUtilOptind < argc ? argv[globalUtilOptind] : NULL;
    if ( pFileName )
    {
        // read_blif's conversion to logic inserts gates to give COs unique
        // driver names. Map the BLIF gates directly for the paper experiment.
        pNtk = pFileNtk = Io_ReadNetlist( pFileName, IO_FILE_BLIF, 1 );
        if ( pNtk == NULL )
            return 1;
    }
    if ( !pNtk || !(Abc_NtkIsSopLogic(pNtk) || Abc_NtkIsSopNetlist(pNtk)) ||
         !Abc_NtkHasOnlyLatchBoxes(pNtk) )
    {
        Abc_Print( -1, "daomap requires a flat SOP network or a flat BLIF file.\n" );
        if ( pFileNtk )
            Abc_NtkDelete( pFileNtk );
        return 1;
    }
    pNew = Dao_Map( pNtk, K, fVerbose );
    if ( pFileNtk )
        Abc_NtkDelete( pFileNtk );
    if ( pNew == NULL )
        return 1;
    Abc_FrameReplaceCurrentNetwork( pAbc, pNew );
    if ( pFileName )
        Abc_FrameClearVerifStatus( pAbc );
    return 0;

usage:
    Abc_Print( -2, "usage: daomap [-K <num>] [-vh] [file.blif]\n" );
    Abc_Print( -2, "\t            maps a flat SOP network to LUTs using three DAOmap passes\n" );
    Abc_Print( -2, "\t-K <num>  : LUT size, from 2 to %d [default = 5]\n", DAO_MAX_LUT );
    Abc_Print( -2, "\t-v        : toggle printing the LUT count and depth of each pass [default = no]\n" );
    Abc_Print( -2, "\t-h        : print the command usage\n" );
    Abc_Print( -2, "\tfile.blif : optional flat BLIF file [default = current SOP network]\n" );
    Abc_Print( -2, "\t            example: daomap -K 5 design.blif\n" );

    Abc_Print( -2, "\n" );
    Abc_Print( -2, "\t        This command reimplements DAOmap by Deming Chen and Jason Cong.\n" );
    Abc_Print( -2, "\t        \"DAOmap: A Depth-optimal Area Optimization Mapping Algorithm\n" );
    Abc_Print( -2, "\t        for FPGA Designs\", Proc. IEEE/ACM ICCAD 2004, pp. 752-759.\n" );
    Abc_Print( -2, "\t        https://doi.org/10.1109/ICCAD.2004.1382677\n" );
    Abc_Print( -2, "\t        The FPGA and Reconfigurable Computing Hall of Fame inducted\n" );
    Abc_Print( -2, "\t        this paper at IEEE FCCM on May 15, 2026.\n" );
    return 1;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////

ABC_NAMESPACE_IMPL_END
