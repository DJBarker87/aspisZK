import AspisWithdrawLayer2Plug22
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

def OneDigest22 : Digest12 := Array.make 8#usize [1#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32]

def BadNode22 (empty : EmptyRoots12) : Digest12 :=
  if emptyAt3 empty 0 = ZeroDigest11 then OneDigest22 else ZeroDigest11

def BadFrontier22 (empty : EmptyRoots12) : Frontier12 :=
  Array.make 20#usize (BadNode22 empty :: List.replicate 19 ZeroDigest11) (by simp)

def BadLane22 (empty : EmptyRoots12) : Lane12 :=
  ⟨0#u8,OneBytes18,0#u8,⟨2#u64,ZeroDigest11,BadFrontier22 empty⟩⟩

theorem bad_node22 (empty : EmptyRoots12) : CanonicalWords11 (BadNode22 empty) ∧ BadNode22 empty ≠ emptyAt3 empty 0 := by
  have one : OneDigest22 ≠ ZeroDigest11 := by
    intro eq
    have first := congrArg (fun a : Digest12 => a.val.head?) eq
    simp [OneDigest22,ZeroDigest11,Array.repeat_val,Array.make_val] at first
  have oneCanonical : CanonicalWords11 OneDigest22 := by
    intro x hx
    simp only [OneDigest22,Array.make_val,List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rcases hx with rfl | rfl <;> decide
  unfold BadNode22
  split
  next eq => exact ⟨oneCanonical,by rw [eq]; exact one⟩
  next ne => exact ⟨zero_canonical11,Ne.symm ne⟩

theorem bad_frontier_canonical22 (empty : EmptyRoots12) : CanonicalNodes12 (BadFrontier22 empty) := by
  intro node member
  simp only [BadFrontier22,Array.make_val,List.mem_cons,List.mem_replicate] at member
  rcases member with rfl | ⟨_,rfl⟩
  · exact (bad_node22 empty).1
  · exact zero_canonical11

/-- Only the first failed frontier cell is reduced; the remaining nineteen
cells are not visited. -/
theorem bad_frontier_rejects22 (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop0 2#u64 (BadFrontier22 empty) true 0#usize = .ok false := by
  have readEmpty := empty_read_level3 empty 0#usize (by decide)
  have readNode : Array.index_usize (BadFrontier22 empty) 0#usize = .ok (BadNode22 empty) := by
    simp [BadFrontier22,Array.index_usize,Array.make_val]
  have different := (bad_node22 empty).2
  have valsDifferent : (BadNode22 empty).val ≠ (emptyAt3 empty 0).val := by
    intro eq; apply different; apply Aeneas.Std.Array.ext; exact eq
  have compare : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (BadNode22 empty) (emptyAt3 empty 0) = .ok false := by
    rw [field_array_eq3]
    simp [valsDifferent]
  have add : Usize.wrapping_add 0#usize 1#usize = 1#usize := usize_add_eq _ _ _ (by decide)
  have castZero : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have shift : U64.wrapping_shr 2#u64 0#u32 = 2#u64 := by decide
  have step : pair_forest.encode_lane_from_authenticated_result_v1_loop0.body 2#u64 (BadFrontier22 empty) true 0#usize =
      .ok (.cont (false,1#usize)) := by
    unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0.body
    simp only [ite_true,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]
    simp [castZero,shift,readNode,emptyOk,readEmpty,compare,add,lift,bind_tc_eq]
  unfold pair_forest.encode_lane_from_authenticated_result_v1_loop0
  rw [loop.eq_1]
  dsimp only
  rw [step,bind_ok]
  dsimp only
  rw [loop.eq_1]
  simp [pair_forest.encode_lane_from_authenticated_result_v1_loop0.body]

theorem bad_lane_rejects22 (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) :
    pair_forest.encode_lane_from_authenticated_result_v1 (BadLane22 empty) =
      .ok (.Err (.Custom (UScalar.cast .U32 (read_discriminant error.PoolV1ProgramError.StateHistoryMismatch)))) := by
  have nz : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  have loopOk := bad_frontier_rejects22 empty emptyOk
  simp [pair_forest.encode_lane_from_authenticated_result_v1,BadLane22,nonzero_compare3 OneBytes18 nz,
    pair_capacity_value3,loopOk,core.convert.IntoFrom.into,
    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError,
    solana_program_error.ProgramError.Insts.CoreConvertFromPoolV1ProgramError.from,
    error.pool_v1_program_error_code,lift,bind_tc_eq]

/-- The inherited canonical-only target is false on its own positive-index
input domain. This refutes that target, not the shaped withdrawal witness. -/
theorem authenticated_lane_encoding_goal_false22 : ¬ AuthenticatedLaneEncodingGoal18 := by
  intro target
  obtain ⟨empty,emptyOk,_⟩ := empty_roots_success
  have nonzero : NonzeroBytes18 OneBytes18 := by simp [NonzeroBytes18,OneBytes18,Array.make_val]
  obtain ⟨image,encoded⟩ := target (BadLane22 empty) nonzero (by change (0#u8).val < 8; decide)
    (by change (2#u64).val ≤ 1048576; decide) zero_canonical11 (bad_frontier_canonical22 empty)
  rw [bad_lane_rejects22 empty emptyOk] at encoded
  cases Result.ok_injective encoded

/-- Corrected plain encoder target for the positive-index branch consumed
by this witness. Inactive frontier entries are explicitly linked. -/
def AuthenticatedLanePositiveGoal22 : Prop :=
  ∀ (lane : Lane12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    NonzeroBytes18 lane.master → lane.lane_id.val < 8 →
    0 < lane.tree.next_leaf_index.val → lane.tree.next_leaf_index.val ≤ 1048576 →
    CanonicalWords11 lane.tree.root → CanonicalNodes12 lane.tree.frontier →
    FrontierShape12 lane.tree.next_leaf_index lane.tree.frontier empty →
    ∃ bytes : Array U8 768#usize,
      pair_forest.encode_lane_from_authenticated_result_v1 lane = .ok (.Ok bytes)

#print axioms bad_node22
#print axioms bad_frontier_canonical22
#print axioms bad_frontier_rejects22
#print axioms bad_lane_rejects22
#print axioms authenticated_lane_encoding_goal_false22
#print axioms AuthenticatedLanePositiveGoal22
end AspisRefine.BorrowFix22
end
