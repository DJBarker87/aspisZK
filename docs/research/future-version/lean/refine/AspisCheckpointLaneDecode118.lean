import AspisCheckpointLaneRead118

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix118
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- Equal lane-image reads decode to the same complete lane state. -/
theorem checkpoint_lane_decode_equal118
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (masterC masterW : Array U8 32#usize) (idC idW bumpC bumpW : U8)
    (treeC treeW : Tree12) (empty : EmptyRoots12)
    (nonzeroC : masterC.val ≠ List.replicate 32 (0#u8))
    (nonzeroW : masterW.val ≠ List.replicate 32 (0#u8))
    (laneRangeC : idC.val < 8) (laneRangeW : idW.val < 8)
    (indexRangeC : treeC.next_leaf_index.val ≤ 2^20)
    (indexRangeW : treeW.next_leaf_index.val ≤ 2^20)
    (rootC : CanonicalWords11 treeC.root) (rootW : CanonicalWords11 treeW.root)
    (nodesC : CanonicalNodes12 treeC.frontier) (nodesW : CanonicalNodes12 treeW.frontier)
    (validC : IncrementalMerkleTreeV1.validate_with_empty_roots treeC empty = .ok (.Ok ()))
    (validW : IncrementalMerkleTreeV1.validate_with_empty_roots treeW empty = .ok (.Ok ()))
    (reads : Array.to_slice (laneBytes3 masterC idC bumpC treeC) =
      Array.to_slice (laneBytes3 masterW idW bumpW treeW)) :
    (⟨bumpC, masterC, idC, treeC⟩ : PoolV1PairForestLaneStateV1) =
      ⟨bumpW, masterW, idW, treeW⟩ := by
  have c := lane_decode3 row masterC idC bumpC treeC empty nonzeroC laneRangeC indexRangeC rootC nodesC validC
  have w := lane_decode3 row masterW idW bumpW treeW empty nonzeroW laneRangeW indexRangeW rootW nodesW validW
  rw [reads] at c
  exact core.result.Result.Ok.inj (Result.ok_injective (c.symm.trans w))

#print axioms checkpoint_lane_decode_equal118
end AspisRefine.BorrowFix118
end
