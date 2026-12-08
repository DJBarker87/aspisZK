import R2LAttemptExtraColumns
import R2LAttemptExtraMatrixInvariant

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

def extraComponent (x : aspis_core.field.QM31) (r : Nat) : aspis_core.field.M31 :=
  if r = 0 then x.c0.a else if r = 1 then x.c0.b else if r = 2 then x.c1.a else x.c1.b

/-- Four ordered source writes fill exactly one component column. -/
theorem extra_column_cell_readback
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (x : aspis_core.field.QM31) (col : Usize) (hc : col.val < 5)
    (r k : Nat) (hr : r < 4) :
    ((extraColumnCell matrix x col)[r]!)[k]! =
      if k = col.val then extraComponent x r else (matrix[r]!)[k]! := by
  interval_cases r <;>
    simp only [extraColumnCell, extraComponent, guard_set_read,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      show (4#usize).val = 4 from rfl, show (5#usize).val = 5 from rfl,
      hc, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false]

/-- Readback invariant for an arbitrary construction suffix. -/
theorem extra_columns_model_readback (platform : I1.PlatformWord64)
    (columns : Array aspis_core.field.QM31 5#usize) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (budget : col.val+fuel ≤ 5) (r k : Nat) (hr : r < 4) :
    ((extraColumnsModel columns fuel matrix col)[r]!)[k]! =
      if col.val ≤ k ∧ k < col.val+fuel then extraComponent columns[k]! r else (matrix[r]!)[k]! := by
  induction fuel generalizing matrix col with
  | zero => simp only [extraColumnsModel, Nat.add_zero, show ¬(col.val ≤ k ∧ k < col.val) by omega, ite_false]
  | succ fuel ih =>
    have hc : col.val < 5 := by omega
    have next : (Usize.wrapping_add col 1#usize).val = col.val+1 := by
      simpa only [show (1#usize).val = 1 from rfl] using
        I2.wrap_add_small platform col 1#usize (by change col.val+1 < 65536; omega)
    simp only [extraColumnsModel, show col < 5#usize from hc, ite_true]
    rw [ih _ _ (by rw [next]; omega), next, extra_column_cell_readback matrix _ col hc r k hr]
    by_cases same : k = col.val
    · subst k
      simp only [show ¬col.val+1 ≤ col.val by omega, false_and, ite_false,
        le_refl, show col.val < col.val+(fuel+1) by omega, and_self, ite_true]
    · by_cases inside : col.val+1 ≤ k ∧ k < col.val+1+fuel
      · have old : col.val ≤ k ∧ k < col.val+(fuel+1) := by omega
        simp only [inside, old, same, ite_true, ite_false]
      · have old : ¬(col.val ≤ k ∧ k < col.val+(fuel+1)) := by omega
        simp only [inside, old, same, ite_false]

/-- All five columns are the exact four QM31 components, independently of the
initial matrix. The source loop is used via its previously compiled equation. -/
theorem extra_mask_columns_complete (platform : I1.PlatformWord64)
    (columns : Array aspis_core.field.QM31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) :
    ∃ out, prover.extra_mask_full_rank_loop0 columns matrix 0#usize = ok out ∧
      ∀ r k : Nat, r < 4 → k < 5 → (out[r]!)[k]! = extraComponent columns[k]! r := by
  refine ⟨extraColumnsModel columns 5 matrix 0#usize, extra_mask_columns_loop_spec platform columns matrix 0#usize, ?_⟩
  intro r k hr hk
  simpa only [show (0#usize).val = 0 from rfl, Nat.zero_add, Nat.zero_le,
    hk, and_self, ite_true] using extra_columns_model_readback platform columns 5 matrix 0#usize (by decide) r k hr

/-- The initialization supplies the canonicality invariant whenever each
input QM31 component is canonical. This premise is a reached-data obligation. -/
theorem extra_mask_columns_canonical (platform : I1.PlatformWord64)
    (columns : Array aspis_core.field.QM31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (canonical : ∀ k r : Nat, k < 5 → r < 4 → CanonM31 (extraComponent columns[k]! r)) :
    ∃ out, prover.extra_mask_full_rank_loop0 columns matrix 0#usize = ok out ∧
      extraMatrixCanonical out := by
  obtain ⟨out, hout, post⟩ := extra_mask_columns_complete platform columns matrix
  refine ⟨out, hout, ?_⟩
  intro r k hr hk
  rw [post r k hr hk]
  exact canonical k r hk hr

#print axioms extra_column_cell_readback
#print axioms extra_columns_model_readback
#print axioms extra_mask_columns_complete
#print axioms extra_mask_columns_canonical
end PTOP.R2L
end
