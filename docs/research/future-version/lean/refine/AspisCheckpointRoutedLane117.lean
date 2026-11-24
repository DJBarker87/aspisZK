import AspisCheckpointSelectedLane94
import AspisPoolHashLaneDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix117
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash3 AspisRefine.PoolHash59
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_routed_lane117
    (lanes : Array LaneState59 8#usize) (routed : U8)
    (range : routed.val < 8)
    (order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from
      (lanes.val[i.val]'(by simp)).lane_id = UScalar.ofNat i.val (by scalar_tac))
    (nul : AspisRefine.BorrowFix12.Digest12)
    (route : pool_v1_pair_forest_output_lane_v1 nul = .ok (.Ok routed)) :
    ∃ i : Fin 8, i.val = routed.val ∧
      (lanes.val[i.val]'(by simp)).lane_id = routed ∧
      pool_v1_pair_forest_output_lane_v1 nul =
        .ok (.Ok (lanes.val[i.val]'(by simp)).lane_id) := by
  let i : Fin 8 := ⟨routed.val, range⟩
  have h := order i
  have hid : (lanes.val[i.val]'(by simp)).lane_id = routed := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg (fun x : Usize => x.val) h
    simp only [core.convert.num.FromUsizeU8.from] at hv
    scalar_tac
  exact ⟨i, rfl, hid, by simpa [hid] using route⟩

#print axioms checkpoint_routed_lane117
end AspisRefine.BorrowFix117
end
