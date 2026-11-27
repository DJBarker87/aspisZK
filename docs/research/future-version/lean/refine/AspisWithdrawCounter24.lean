import AspisWithdrawBytes24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem copied_unwrap24 {N : Usize} (s : Slice U8)
    (result : core.result.Result (Array U8 N) core.array.TryFromSliceError) (arr : Array U8 N)
    (copied : core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s = .ok result)
    (unwrapped : core.result.Result.unwrap core.fmt.DebugTryFromSliceError result = .ok arr) :
    arr.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at copied
  split at copied
  · have same := Result.ok_injective copied
    rw [←same] at unwrapped
    have same := Result.ok_injective unwrapped
    rw [←same]; simp only [Array.from_val]
  · have same := Result.ok_injective copied
    rw [←same] at unwrapped
    exact False.elim (fail_not_ok unwrapped)

theorem range_values24 {T : Type} (bytes out : Slice T) (start stop : Usize)
    (observed : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T)
      bytes ⟨start,stop⟩ = .ok out) : out.val = (bytes.val.drop start.val).take (stop.val-start.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at observed
  split at observed
  · have same := Result.ok_injective observed
    rw [←same]; simp only [Slice.from_val,List.slice]
  · exact False.elim (fail_not_ok observed)

theorem tail_values24 {T : Type} (bytes out : Slice T) (start : Usize)
    (observed : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
      bytes ⟨start⟩ = .ok out) : out.val = bytes.val.drop start.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at observed
  split at observed
  · have same := Result.ok_injective observed
    rw [←same]; simp only [Slice.drop,Slice.from_val]
  · exact False.elim (fail_not_ok observed)

/-- The entry counter is read symbolically; the frontier loop stays opaque. -/
theorem invariant_counter24 (bytes : Slice U8) (master : solana_pubkey.Pubkey)
    (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master id bump = .ok (.Ok lane)) :
    lane.tree.next_leaf_index.val = littleEndian1 ((bytes.val.drop 88).take 8) := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    have converted := Result.ok_injective
      (show lift (core.num.U64.from_le_bytes _) = .ok _ by assumption)
    rw [←converted,u64_from_bytes24]
    congr 1
    have arrayValue := copied_unwrap24 (N := 8#usize) _ _ _ (by assumption) (by assumption)
    have sliceValue := range_values24 _ _ (8#usize) (16#usize) (by assumption)
    have treeValue := tail_values24 bytes _ aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES (by assumption)
    rw [arrayValue,sliceValue,treeValue]
    simp only [List.drop_drop,aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES,UScalar.ofNatCore_val_eq,Nat.reduceAdd,Nat.reduceSub]

#print axioms copied_unwrap24
#print axioms range_values24
#print axioms tail_values24
#print axioms invariant_counter24
end AspisRefine.BorrowFix24
end
