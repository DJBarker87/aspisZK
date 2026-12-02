import AspisWithdrawEncodingCorrection22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Only the five plain continuation computations consumed by the final
witness; the unused diagnostic invariant-loop target is excluded. -/
def ClosedValues22c : Prop :=
  WithdrawalResultValidationGoal22 ∧ NextLaneRowGoal18 ∧ AuthenticatedLanePositiveGoal22 ∧
    ResultEncodingGoal18 ∧ TerminalResultCodecGoal18

def Closed22c : Prop :=
  ClosedLoad19 ∧ ClosedMarker21 ∧ RegistryImagesGoal21 ∧ ClosedValues22c ∧ WithdrawalWireTagGoal22

theorem continuation_values_final22c (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (closed : ClosedValues22c)
    (master checkpoint lane deployment destination : Array U8 32#usize) (old : Lane12) (output : U8)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldMaster : old.master = master) (oldRange : old.lane_id.val < 8)
    (oldIndex : old.tree.next_leaf_index = 1#u64)
    (rootCanonical : CanonicalWords11 old.tree.root) (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output)) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) (fee : U32 := 0#u32) (payout : Array U8 32#usize := Array.repeat 32#usize 0#u8) (feeShape : FeeShape19 fee payout := by first | assumption | exact feeShape_zero19) :
    ∃ (result : TerminalResult18) (next : Lane12) (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common22 master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination delivery fee payout)) result = .ok (.Ok ()) ∧
    pair_forest.next_pair_forest_lane_v1 old result = .ok (.Ok next) ∧
    pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result = .ok (.Ok resultImage) ∧
    aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice resultImage) = .ok (.Ok result) := by
  obtain ⟨empty,emptyOk,emptyCanonical⟩ := empty_roots_success
  have frontier := empty_frontier22 empty emptyCanonical 2#u64
  let result := ResultValue22 master lane output empty
  obtain ⟨valid,against⟩ := closed.1 candidateC master checkpoint lane deployment destination delivery fee payout old output empty
    nonzero feeShape oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    closed.2.1 candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue22,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (2#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zero_canonical11
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  have nextPositive : 0 < next.tree.next_leaf_index.val := by
    rw [nextIndex]; change 0 < (2#u64).val; decide
  have nextShape : FrontierShape12 next.tree.next_leaf_index next.tree.frontier empty := by
    rw [nextIndex,nextFrontier]; exact frontier.2
  obtain ⟨nextImage,nextEncoded⟩ := closed.2.2.1 next empty emptyOk nextNonzero nextRange nextPositive nextBound nextCanonical nextNodes nextShape
  obtain ⟨resultImage,resultEncoded⟩ := closed.2.2.2.1 result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    closed.2.2.2.2 fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms Closed22c
#print axioms continuation_values_final22c
end AspisRefine.BorrowFix22
end
