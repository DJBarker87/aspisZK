import R2LAttemptExtraCells

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- One abstract coordinate write, used only after a proved source equation. -/
def extraRowWrite (f : Nat → aspis_core.field.M31 → aspis_core.field.M31)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize) :=
  row.set j (f j.val row[j.val]!)

/-- Bounded interval writer with an explicit invariant excluding truncation. -/
def extraRowModel (f : Nat → aspis_core.field.M31 → aspis_core.field.M31) :
    Nat → Array aspis_core.field.M31 5#usize → Usize →
      Array aspis_core.field.M31 5#usize
  | 0, row, _ => row
  | fuel+1, row, j =>
    if j < 5#usize then extraRowModel f fuel (extraRowWrite f row j)
      (Usize.wrapping_add j 1#usize)
    else row

/-- The symbolic writer changes each requested coordinate exactly once. -/
theorem extra_row_model_readback (platform : I1.PlatformWord64)
    (f : Nat → aspis_core.field.M31 → aspis_core.field.M31) (fuel : Nat)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize)
    (budget : 5 ≤ j.val + fuel) :
    ∀ k : Nat, k < 5 → (extraRowModel f fuel row j)[k]! =
      if j.val ≤ k then f k row[k]! else row[k]! := by
  induction fuel generalizing row j with
  | zero =>
    intro k hk
    have outside : ¬j.val ≤ k := by omega
    simp only [extraRowModel, outside, ite_false]
  | succ fuel ih =>
    by_cases hj : j < 5#usize
    · have next : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform j 1#usize
            (by change j.val+1 < 65536; change j.val < 5 at hj; omega)
      have budget1 : 5 ≤ (Usize.wrapping_add j 1#usize).val + fuel := by rw [next]; omega
      intro k hk
      have read := ih (extraRowWrite f row j) (Usize.wrapping_add j 1#usize) budget1 k hk
      simp only [extraRowModel, hj, ite_true]
      by_cases same : k = j.val
      · subst k
        have outside : ¬(Usize.wrapping_add j 1#usize).val ≤ j.val := by rw [next]; omega
        rw [if_neg outside] at read
        simp only [extraRowWrite] at read
        rw [Array.getElem!_Nat_set_eq row j j.val _
          ⟨rfl, by simpa only [Array.length, Array.property,
            show (5#usize).val = 5 from rfl] using hk⟩] at read
        simpa only [extraRowWrite, le_refl, ite_true] using read
      · have frame := Array.getElem!_Nat_set_ne row j k (f j.val row[j.val]!) (Ne.symm same)
        have interval : (Usize.wrapping_add j 1#usize).val ≤ k ↔ j.val ≤ k := by rw [next]; omega
        simpa only [extraRowWrite, frame, interval] using read
    · intro k hk
      have outside : ¬j.val ≤ k := by change ¬j.val < 5 at hj; omega
      simp only [extraRowModel, hj, outside, ite_false]

/-- Full source normalization step: a valid write always returns and an
arbitrary start past the row ends immediately. -/
theorem extra_mask_normalize_body_spec (inverse : aspis_core.field.M31)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize) :
    prover.extra_mask_normalize_row_loop.body inverse row j =
      if j < 5#usize then
        ok (.cont (extraRowWrite (fun _ x => guardProductWord x inverse) row j,
          Usize.wrapping_add j 1#usize))
      else ok (.done row) := by
  by_cases hj : j < 5#usize
  · have hi : j.val < 5 := hj
    simp only [prover.extra_mask_normalize_row_loop.body, hj, ite_true,
      extra_mask_scale_cell_spec, hi, extraRowWrite, lift, bind_ok]
  · simp only [prover.extra_mask_normalize_row_loop.body, hj, ite_false]

/-- Full elimination step retains the exact raw-word subtraction convention. -/
theorem extra_mask_eliminate_body_spec
    (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize) :
    prover.extra_mask_eliminate_row_loop.body pivot factor row j =
      if j < 5#usize then
        ok (.cont (extraRowWrite
          (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) row j,
          Usize.wrapping_add j 1#usize))
      else ok (.done row) := by
  by_cases hj : j < 5#usize
  · have hi : j.val < 5 := hj
    simp only [prover.extra_mask_eliminate_row_loop.body, hj, ite_true,
      extra_mask_subtract_cell_spec, hi, extraRowWrite, lift, bind_ok]
  · simp only [prover.extra_mask_eliminate_row_loop.body, hj, ite_false]

#print axioms extra_row_model_readback
#print axioms extra_mask_normalize_body_spec
#print axioms extra_mask_eliminate_body_spec
end PTOP.R2L
end
