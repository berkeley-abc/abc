#include "gtest/gtest.h"

#include "aig/aig/aig.h"

ABC_NAMESPACE_IMPL_START

// Builds an AIG where node x reaches PO 0 through a 3-node chain
// (the MFFC of PO 0's driver) and PO 1 through one node:
//
//   x    = a & b
//   y1   = x & c
//   y2   = y1 & d
//   root = y2 & e   -> PO 0
//   z    = x & f    -> PO 1
//
// Reverse levels: root 1, y2 2, y1 3, z 1, x 4.
class AigReverseLevelTest : public ::testing::Test {
 protected:
  void SetUp() override {
    p_ = Aig_ManStart(100);
    for (Aig_Obj_t*& pi : pis_) {
      pi = Aig_ObjCreateCi(p_);
    }
    x_ = Aig_And(p_, pis_[0], pis_[1]);
    y1_ = Aig_And(p_, x_, pis_[2]);
    y2_ = Aig_And(p_, y1_, pis_[3]);
    root_ = Aig_And(p_, y2_, pis_[4]);
    Aig_ObjCreateCo(p_, root_);
    z_ = Aig_And(p_, x_, pis_[5]);
    Aig_ObjCreateCo(p_, z_);
  }

  void TearDown() override {
    Aig_ManStopReverseLevels(p_);
    Aig_ManFanoutStop(p_);
    Aig_ManStop(p_);
  }

  void StartLevels() {
    Aig_ManFanoutStart(p_);
    Aig_ManStartReverseLevels(p_, 0);
    ASSERT_EQ(Aig_ManLevels(p_), 4);
    ASSERT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
    // nLevelMax + 1 - reverse level = 4 + 1 - 4
    ASSERT_EQ(Aig_ObjRequiredLevel(p_, x_), 1);
  }

  Aig_Man_t* p_ = nullptr;
  Aig_Obj_t* pis_[6] = {};
  Aig_Obj_t* x_ = nullptr;
  Aig_Obj_t* y1_ = nullptr;
  Aig_Obj_t* y2_ = nullptr;
  Aig_Obj_t* root_ = nullptr;
  Aig_Obj_t* z_ = nullptr;
};

// Replacing root with a new node deletes y1 and y2. x survives through z,
// so its reverse level must drop from 4 to 2.
TEST_F(AigReverseLevelTest, ReplaceUpdatesSurvivingFaninOfDeletedMffc) {
  StartLevels();
  Aig_Obj_t* new_root = Aig_And(p_, pis_[2], pis_[3]);
  Aig_ObjReplace(p_, root_, new_root, /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, x_), 3);
}

// Same, but the replacement is already used, so root becomes a buffer
// and the buffer is propagated to its fanout.
TEST_F(AigReverseLevelTest, ReplaceByUsedNodeUpdatesSurvivingFanin) {
  Aig_Obj_t* used = Aig_And(p_, pis_[2], pis_[3]);
  Aig_ObjCreateCo(p_, used);
  StartLevels();
  Aig_ObjReplace(p_, root_, used, /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, x_), 3);
}

// Replacing PO 0's driver with a complemented new node turns root into a
// buffer, and buffer propagation connects the PO to the new node. The new
// node (and the new node below it) must get reverse levels from the PO.
TEST_F(AigReverseLevelTest, BufferPropagationToCoSetsReverseLevelOfNewDriver) {
  StartLevels();
  Aig_Obj_t* inner = Aig_And(p_, pis_[2], pis_[3]);
  Aig_Obj_t* new_root = Aig_And(p_, inner, pis_[4]);
  Aig_ObjReplace(p_, root_, Aig_Not(new_root), /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  // nLevelMax + 1 - reverse level = 4 + 1 - 1
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, new_root), 4);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, inner), 3);
}

// Same, but root drives several POs, so buffer propagation connects each
// of them to the new node before its reverse level is updated.
TEST_F(AigReverseLevelTest, BufferPropagationToManyCosSetsReverseLevel) {
  Aig_ObjCreateCo(p_, root_);
  Aig_ObjCreateCo(p_, Aig_Not(root_));
  StartLevels();
  Aig_Obj_t* inner = Aig_And(p_, pis_[2], pis_[3]);
  Aig_Obj_t* new_root = Aig_And(p_, inner, pis_[4]);
  Aig_ObjReplace(p_, root_, Aig_Not(new_root), /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, new_root), 4);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, inner), 3);
}

// Replacing root with a new node that uses z moves z under root, so z's
// reverse level must rise from 1 to 2 (and x's goes from 4 to 3).
TEST_F(AigReverseLevelTest, ReplaceByNewNodeRaisesMovedFanin) {
  StartLevels();
  Aig_Obj_t* new_root = Aig_And(p_, z_, pis_[4]);
  Aig_ObjReplace(p_, root_, new_root, /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, z_), 3);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, x_), 2);
}

// Replacing root with y2, a node in its own MFFC, moves y2's fanins to
// root and deletes y2. y1 now feeds root directly, so its reverse level
// must drop from 3 to 2 (and x's from 4 to 3).
TEST_F(AigReverseLevelTest, ReplaceByNodeInMffcUpdatesMovedFanins) {
  StartLevels();
  ASSERT_EQ(Aig_ObjRequiredLevel(p_, y1_), 2);
  Aig_ObjReplace(p_, root_, y2_, /*fUpdateLevel=*/1);

  EXPECT_EQ(Aig_ManCheck(p_), 1);
  EXPECT_EQ(Aig_ManVerifyReverseLevel(p_), 0);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, y1_), 3);
  EXPECT_EQ(Aig_ObjRequiredLevel(p_, x_), 2);
}

ABC_NAMESPACE_IMPL_END
