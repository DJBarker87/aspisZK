import AspisVaultWriteFacts6

set_option linter.unusedSimpArgs false
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2

theorem small_add (x y : Usize) (h : x.val + y.val ≤ 65535) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have size : 65535 < UScalar.size UScalarTy.Usize := UScalar.hSize 65535#usize
  omega

theorem ordered_sub (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
  have bound := x.hBounds
  have ybound := y.hBounds
  have sum : x.val + (2 ^ UScalarTy.Usize.numBits - y.val) =
      (x.val - y.val) + 2 ^ UScalarTy.Usize.numBits := by omega
  rw [sum,Nat.add_mod]
  have small : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := by omega
  simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt small]

/-- The source's add/sub index calculation is identity on all nine slots;
both wrapping operations are proved not to wrap, without PlatformWord64. -/
theorem initialize_index (slot : Usize) (bound : slot.val < 9) :
    pair_forest.initialize_created_account_index_v1 slot = .ok slot := by
  unfold pair_forest.initialize_created_account_index_v1
  split
  · rename_i zero
    subst slot
    unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX
    rfl
  · simp only [Aeneas.Std.lift,bind_tc_eq,bind_ok]
    congr 1
    apply UScalar.val_eq_imp
    unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
    have add : (Usize.wrapping_add 1#usize slot).val =
        1 + slot.val := small_add _ _ (by scalar_tac)
    rw [ordered_sub _ _ (by rw [add]; scalar_tac),add]
    scalar_tac

theorem initialize_lane_index (lane slot : Usize) (bound : lane.val < 8)
    (next : slot.val = lane.val + 1) :
    Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane = slot := by
  apply UScalar.val_eq_imp
  unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX
  rw [small_add _ _ (by scalar_tac)]
  scalar_tac

#print axioms initialize_lane_index
#print axioms small_add
#print axioms ordered_sub
#print axioms initialize_index
end AspisRefine.Pool.VaultConfig.Write6
