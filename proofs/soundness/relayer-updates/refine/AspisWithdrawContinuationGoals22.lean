import AspisWithdrawLoadFacts22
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

def EmptyFrontier22 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (empty.val.take 20) (by simp)

def ResultValue22 (master lane : Array U8 32#usize) (output : U8) (empty : EmptyRoots12) : TerminalResult18 :=
  ⟨.Withdrawal,master,lane,output,ZeroDigest11,⟨2#u64,ZeroDigest11,EmptyFrontier22 empty⟩⟩

def Common22 (master checkpoint lane deployment : Array U8 32#usize) (old : Lane12)
    (output : U8) (result : TerminalResult18) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 :=
  ⟨master,checkpoint,lane,output,1#u64,ZeroDigest11,
    ⟨⟨master,deployment,old.tree.next_leaf_index,old.tree.next_leaf_index,old.tree.root,old.tree.frontier⟩,
      result.verified_afterstate⟩⟩

/-- Plain statement/result validation on canonical live-snapshot values.
The result is a defined observation candidate, with no verifier-reason claim.
C is explicit because the late-statement encoder reaches optional-U64 equality. -/
def WithdrawalResultValidationGoal22 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18 →
  ∀ (master checkpoint lane deployment destination delivery : Array U8 32#usize) (fee : U32) (payout : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12),
  (∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b) → FeeShape19 fee payout →
  old.tree.next_leaf_index = 1#u64 → CanonicalWords11 old.tree.root → CanonicalNodes12 old.tree.frontier →
  aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output) →
  empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty → CanonicalNodes12 empty →
  let result := ResultValue22 master lane output empty
  aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
  aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
    (.Withdrawal (Common22 master checkpoint lane deployment old output result)
      (WithdrawalValue19 master deployment destination delivery fee payout)) result = .ok (.Ok ())

/-- The tag is an encoder property on plain bytes, not a runtime observation. -/
def WithdrawalWireTagGoal22 : Prop :=
  ∀ (request : Request18) (pub : WithdrawalPublic18) (bytes : Array U8 388#usize),
    request.public = .Withdrawal pub →
    aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok bytes) →
    bytes.val[5]? = some (2#u8)

def ClosedContinuation22 : Prop :=
  InvariantCanonicalGoal22 ∧ RegistryImagesGoal21 ∧ WithdrawalResultValidationGoal22 ∧
  NextLaneRowGoal18 ∧ AuthenticatedLaneEncodingGoal18 ∧ ResultEncodingGoal18 ∧
  TerminalResultCodecGoal18 ∧ WithdrawalWireTagGoal22

theorem empty_frontier22 (empty : EmptyRoots12) (canonical : CanonicalNodes12 empty) (n : U64) :
    CanonicalNodes12 (EmptyFrontier22 empty) ∧ FrontierShape12 n (EmptyFrontier22 empty) empty := by
  constructor
  · intro node member
    exact canonical node (List.mem_of_mem_take (by simpa only [EmptyFrontier22,Array.make_val] using member))
  · intro i _
    simp [EmptyFrontier22,List.getElem?_take,i.isLt]

/-- Pure values and images selected before any CPI observation. Every
precursor here is an emitted computation on plain bytes/fields/integers. -/
theorem continuation_values22 (fixed : Fixed10)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (closed : ClosedContinuation22)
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
  obtain ⟨valid,against⟩ := closed.2.2.1 candidateC master checkpoint lane deployment destination delivery fee payout old output empty
    nonzero feeShape oldIndex rootCanonical nodes routed emptyOk emptyCanonical
  obtain ⟨next,nextOk,nextMaster,nextBump,nextId,nextIndex,nextRoot,nextFrontier⟩ :=
    closed.2.2.2.1 candidateC old result empty emptyOk (by rw [oldIndex]; decide)
      (by simp [result,ResultValue22,oldIndex]) frontier.2
  have nextNonzero : NonzeroBytes18 next.master := by rw [nextMaster,oldMaster]; exact nonzero _ (by simp)
  have nextRange : next.lane_id.val < 8 := by rw [nextId]; exact oldRange
  have nextBound : next.tree.next_leaf_index.val ≤ 1048576 := by rw [nextIndex]; change (2#u64).val ≤ 1048576; decide
  have nextCanonical : CanonicalWords11 next.tree.root := by rw [nextRoot]; exact zero_canonical11
  have nextNodes : CanonicalNodes12 next.tree.frontier := by rw [nextFrontier]; exact frontier.1
  obtain ⟨nextImage,nextEncoded⟩ := closed.2.2.2.2.1 next nextNonzero nextRange nextBound nextCanonical nextNodes
  obtain ⟨resultImage,resultEncoded⟩ := closed.2.2.2.2.2.1 result valid
  exact ⟨result,next,nextImage,resultImage,rfl,against,nextOk,nextEncoded,resultEncoded,
    closed.2.2.2.2.2.2.1 fixed.2.2.2.2.1 result resultImage resultEncoded⟩

#print axioms WithdrawalResultValidationGoal22
#print axioms WithdrawalWireTagGoal22
#print axioms ClosedContinuation22
#print axioms empty_frontier22
#print axioms continuation_values22
end AspisRefine.BorrowFix22
end
