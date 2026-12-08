import R2LAttemptExtraRowModel

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Exactly one source iteration; the recursive source call remains named. -/
theorem extra_mask_normalize_loop_step (row : Array aspis_core.field.M31 5#usize)
    (inverse : aspis_core.field.M31) (j : Usize) :
    prover.extra_mask_normalize_row_loop row inverse j = (do
      let flow ← prover.extra_mask_normalize_row_loop.body inverse row j
      match flow with
      | .cont next => prover.extra_mask_normalize_row_loop next.1 inverse next.2
      | .done out => ok out) := by
  unfold prover.extra_mask_normalize_row_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_normalize_row_loop.body inverse row j >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

/-- A symbolic fuel invariant proves returningness for every start, with
no concrete five-cell execution and no omitted failure branch. -/
theorem extra_mask_normalize_loop_fuel (platform : I1.PlatformWord64)
    (inverse : aspis_core.field.M31) (fuel : Nat)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize)
    (budget : 5 ≤ j.val + fuel) :
    prover.extra_mask_normalize_row_loop row inverse j =
      ok (extraRowModel (fun _ x => guardProductWord x inverse) fuel row j) := by
  induction fuel generalizing row j with
  | zero =>
    have stop : ¬j < 5#usize := by change ¬j.val < 5; omega
    rw [extra_mask_normalize_loop_step]
    simp only [extra_mask_normalize_body_spec, extraRowModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_normalize_loop_step]
    by_cases hj : j < 5#usize
    · have next : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform j 1#usize
            (by change j.val+1 < 65536; change j.val < 5 at hj; omega)
      have budget1 : 5 ≤ (Usize.wrapping_add j 1#usize).val + fuel := by rw [next]; omega
      simp only [extra_mask_normalize_body_spec, extraRowModel, hj, ite_true, bind_ok]
      exact ih _ _ budget1
    · simp only [extra_mask_normalize_body_spec, extraRowModel, hj, ite_false, bind_ok]

/-- Complete full-result source loop equation, including starts beyond the end. -/
theorem extra_mask_normalize_loop_spec (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (inverse : aspis_core.field.M31) (j : Usize) :
    prover.extra_mask_normalize_row_loop row inverse j =
      ok (extraRowModel (fun _ x => guardProductWord x inverse) (5-j.val) row j) := by
  exact extra_mask_normalize_loop_fuel platform inverse (5-j.val) row j (by omega)

/-- Complete wrapper result, attached to the exact emitted loop. -/
theorem extra_mask_normalize_row_spec (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (inverse : aspis_core.field.M31) (col : Usize) :
    prover.extra_mask_normalize_row row inverse col =
      ok (extraRowModel (fun _ x => guardProductWord x inverse) (5-col.val) row col) := by
  exact extra_mask_normalize_loop_spec platform row inverse col

/-- All changed coordinates and all untouched coordinates of the source result. -/
theorem extra_mask_normalize_row_readback (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (inverse : aspis_core.field.M31) (col : Usize) :
    ∃ out, prover.extra_mask_normalize_row row inverse col = ok out ∧
      ∀ k : Nat, k < 5 → out[k]! =
        if col.val ≤ k then (fun _ x => guardProductWord x inverse) k row[k]! else row[k]! := by
  refine ⟨_, extra_mask_normalize_row_spec platform row inverse col, ?_⟩
  exact extra_row_model_readback platform (fun _ x => guardProductWord x inverse) (5-col.val) row col (by omega)

#print axioms extra_mask_normalize_loop_step
#print axioms extra_mask_normalize_loop_fuel
#print axioms extra_mask_normalize_loop_spec
#print axioms extra_mask_normalize_row_spec
#print axioms extra_mask_normalize_row_readback

/-- Exactly one source iteration; the recursive source call remains named. -/
theorem extra_mask_eliminate_loop_step (row : Array aspis_core.field.M31 5#usize)
    (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31) (j : Usize) :
    prover.extra_mask_eliminate_row_loop row pivot factor j = (do
      let flow ← prover.extra_mask_eliminate_row_loop.body pivot factor row j
      match flow with
      | .cont next => prover.extra_mask_eliminate_row_loop next.1 pivot factor next.2
      | .done out => ok out) := by
  unfold prover.extra_mask_eliminate_row_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_eliminate_row_loop.body pivot factor row j >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

/-- A symbolic fuel invariant proves returningness for every start, with
no concrete five-cell execution and no omitted failure branch. -/
theorem extra_mask_eliminate_loop_fuel (platform : I1.PlatformWord64)
    (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31) (fuel : Nat)
    (row : Array aspis_core.field.M31 5#usize) (j : Usize)
    (budget : 5 ≤ j.val + fuel) :
    prover.extra_mask_eliminate_row_loop row pivot factor j =
      ok (extraRowModel (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) fuel row j) := by
  induction fuel generalizing row j with
  | zero =>
    have stop : ¬j < 5#usize := by change ¬j.val < 5; omega
    rw [extra_mask_eliminate_loop_step]
    simp only [extra_mask_eliminate_body_spec, extraRowModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_eliminate_loop_step]
    by_cases hj : j < 5#usize
    · have next : (Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform j 1#usize
            (by change j.val+1 < 65536; change j.val < 5 at hj; omega)
      have budget1 : 5 ≤ (Usize.wrapping_add j 1#usize).val + fuel := by rw [next]; omega
      simp only [extra_mask_eliminate_body_spec, extraRowModel, hj, ite_true, bind_ok]
      exact ih _ _ budget1
    · simp only [extra_mask_eliminate_body_spec, extraRowModel, hj, ite_false, bind_ok]

/-- Complete full-result source loop equation, including starts beyond the end. -/
theorem extra_mask_eliminate_loop_spec (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31) (j : Usize) :
    prover.extra_mask_eliminate_row_loop row pivot factor j =
      ok (extraRowModel (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) (5-j.val) row j) := by
  exact extra_mask_eliminate_loop_fuel platform pivot factor (5-j.val) row j (by omega)

/-- Complete wrapper result, attached to the exact emitted loop. -/
theorem extra_mask_eliminate_row_spec (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31) (col : Usize) :
    prover.extra_mask_eliminate_row row pivot factor col =
      ok (extraRowModel (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) (5-col.val) row col) := by
  exact extra_mask_eliminate_loop_spec platform row pivot factor col

/-- All changed coordinates and all untouched coordinates of the source result. -/
theorem extra_mask_eliminate_row_readback (platform : I1.PlatformWord64)
    (row : Array aspis_core.field.M31 5#usize) (pivot : Array aspis_core.field.M31 5#usize) (factor : aspis_core.field.M31) (col : Usize) :
    ∃ out, prover.extra_mask_eliminate_row row pivot factor col = ok out ∧
      ∀ k : Nat, k < 5 → out[k]! =
        if col.val ≤ k then (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) k row[k]! else row[k]! := by
  refine ⟨_, extra_mask_eliminate_row_spec platform row pivot factor col, ?_⟩
  exact extra_row_model_readback platform (fun k x => guardDifferenceWord x (guardProductWord factor pivot[k]!)) (5-col.val) row col (by omega)

#print axioms extra_mask_eliminate_loop_step
#print axioms extra_mask_eliminate_loop_fuel
#print axioms extra_mask_eliminate_loop_spec
#print axioms extra_mask_eliminate_row_spec
#print axioms extra_mask_eliminate_row_readback

end PTOP.R2L
end
