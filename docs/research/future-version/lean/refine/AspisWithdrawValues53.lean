import AspisWithdrawCoherentValues22
import AspisWithdrawTwo47
import AspisWithdrawGeneral53
import AspisPoolHashWithdrawBundle4

/-! Round 53, part 1d. The pure values of the withdrawal at a lane whose next leaf index is 2 (result afterstate index 3), with
every plain computation taken from a proved POOL-HASH theorem. `continuation_values53` is `continuation_values_final22c`
(AspisWithdrawCoherentValues22.lean:21) for old index 2 and result index 3: the validation target is
`withdrawal_result_validation47` (AspisWithdrawGeneral47.lean:66, at 2 and 3 through `checked_two_three47`) in place of the
index-1 `WithdrawalResultValidationGoal22`; the other four targets are the unchanged proved POOL-HASH theorems `next_lane4`,
`authenticated_lane4`, `result_encoding4`, `terminal_result_codec4` (bundle `proved_targets_withdraw4`). No hypothesis of the
round 22 form (`ClosedValues22c`) remains; the option-comparison row `candidateC` is the adopted `poolOptionU64Eq18`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.PoolHash4
attribute [local instance] Classical.propDecidable

theorem continuation_values53 (z : Digest12) (zc : CanonicalWords11 z) (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (master checkpoint lane deployment destination : Array U8 32#usize) (old : Lane12) (output : U8)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldMaster : old.master = master) (oldRange : old.lane_id.val < 8)
    (oldIndex : old.tree.next_leaf_index = 2#u64)
    (rootCanonical : CanonicalWords11 old.tree.root) (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok output)) :
    ∃ (result : TerminalResult18) (next : Lane12) (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    result.verified_afterstate.next_pair_index = 3#u64 ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common53 z 3#u64 master checkpoint lane deployment old output result)
        (WithdrawalValue53 z master deployment destination)) result = .ok (.Ok ()) ∧
    pair_forest.next_pair_forest_lane_v1 old result = .ok (.Ok next) ∧
    pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice resultImage) = .ok (.Ok result) := by
  obtain ⟨_,_,_,_,_,_,_,nextLane,authLane,resultEnc,terminalCodec,_⟩ := proved_targets_withdraw4
  obtain ⟨empty,emptyOk,emptyCanonical⟩ := empty_roots_success
  have frontier := empty_frontier22 empty emptyCanonical 3#u64
  let result := ResultValue53 z 3#u64 master lane output empty
  obtain ⟨valid,against⟩ := withdrawal_result_validation53 z zc 2#u64 3#u64 checked_two_three47 (by decide) (by decide) (by decide)
    candidateC master checkpoint lane deployment destination old output empty
    nonzero oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    nextLane candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue53,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (3#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zc
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  have nextPositive : 0 < next.tree.next_leaf_index.val := by
    rw [nextIndex]; change 0 < (3#u64).val; decide
  have nextShape : FrontierShape12 next.tree.next_leaf_index next.tree.frontier empty := by
    rw [nextIndex,nextFrontier]; exact frontier.2
  obtain ⟨nextImage,nextEncoded⟩ := authLane next empty emptyOk nextNonzero nextRange nextPositive nextBound nextCanonical nextNodes nextShape
  obtain ⟨resultImage,resultEncoded⟩ := resultEnc result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    terminalCodec fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms continuation_values53
end AspisRefine.BorrowFix53
end
