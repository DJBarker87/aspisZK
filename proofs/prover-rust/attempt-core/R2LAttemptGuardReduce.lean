import R2LAttemptGuardCells
import PathFrame

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- One exact elimination-loop step, including bounds failure and the stopped
case. Raw noncanonical inputs retain wrapping subtraction semantics. -/
theorem guard_reduce_body_spec (pivot : Array aspis_core.field.M31 112#usize)
    (factor : aspis_core.field.M31) (n : Usize)
    (column : Array aspis_core.field.M31 112#usize) (i : Usize) :
    prover.guard_reduce_column_loop.body pivot factor n column i =
      if i < n then
        if i.val < 112 then
          ok (.cont (column.set i (guardDifferenceWord column[i.val]!
            (guardProductWord factor pivot[i.val]!)), Usize.wrapping_add i 1#usize))
        else fail .arrayOutOfBounds
      else ok (.done column) := by
  by_cases h : i < n
  · simp only [prover.guard_reduce_column_loop.body, h, ite_true, guard_subtract_cell_spec]
    by_cases hi : i.val < 112 <;>
      simp only [hi, ite_true, ite_false, lift, bind_tc_eq, bind_ok, bind_fail]
  · simp only [prover.guard_reduce_column_loop.body, h, ite_false]

/-- Bounded symbolic interval writer. Fuel exhaustion records the actual
array-bound failure; the theorem below proves that fuel cannot truncate a
valid source write. This is not substituted for the emitted loop by definition. -/
def guardReduceModel (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n : Usize) :
    Nat → Array aspis_core.field.M31 112#usize → Usize →
      Result (Array aspis_core.field.M31 112#usize)
  | 0, column, i => if i < n then fail .arrayOutOfBounds else ok column
  | fuel+1, column, i =>
    if i < n then
      if i.val < 112 then
        guardReduceModel pivot factor n fuel
          (column.set i (guardDifferenceWord column[i.val]! (guardProductWord factor pivot[i.val]!)))
          (Usize.wrapping_add i 1#usize)
      else fail .arrayOutOfBounds
    else ok column

/-- Unfold exactly one source iteration, keeping the recursive call named. -/
theorem guard_reduce_loop_step (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n i : Usize) :
    prover.guard_reduce_column_loop column pivot factor n i = (do
      let flow ← prover.guard_reduce_column_loop.body pivot factor n column i
      match flow with
      | .cont next => prover.guard_reduce_column_loop next.1 pivot factor n next.2
      | .done out => ok out) := by
  unfold prover.guard_reduce_column_loop
  rw [loop.eq_1]
  apply congrArg (fun f => prover.guard_reduce_column_loop.body pivot factor n column i >>= f)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

/-- Full source equation, with an invariant that no legitimate array write is
removed by the finite fuel. The only platform premise is the named word-width row. -/
theorem guard_reduce_loop_fuel (platform : I1.PlatformWord64)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n : Usize) (fuel : Nat)
    (column : Array aspis_core.field.M31 112#usize) (i : Usize)
    (budget : 112 ≤ i.val + fuel) :
    prover.guard_reduce_column_loop column pivot factor n i =
      guardReduceModel pivot factor n fuel column i := by
  induction fuel generalizing column i with
  | zero =>
    have hi : ¬i.val < 112 := by omega
    rw [guard_reduce_loop_step]
    by_cases h : i < n <;>
      simp only [guard_reduce_body_spec, guardReduceModel, h, hi,
        ite_true, ite_false, bind_ok, bind_fail]
  | succ fuel ih =>
    rw [guard_reduce_loop_step]
    by_cases h : i < n
    · by_cases hi : i.val < 112
      · have next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform i 1#usize (by change i.val + 1 < 65536; omega)
        have budget1 : 112 ≤ (Usize.wrapping_add i 1#usize).val + fuel := by
          rw [next]
          omega
        simp only [guard_reduce_body_spec, guardReduceModel, h, hi,
          ite_true, bind_ok]
        exact ih _ _ budget1
      · simp only [guard_reduce_body_spec, guardReduceModel, h, hi,
          ite_true, ite_false, bind_fail]
    · simp only [guard_reduce_body_spec, guardReduceModel, h, ite_false, bind_ok]

/-- Every bound and every starting index, including n>112 and i>n. -/
theorem guard_reduce_loop_spec (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n i : Usize) :
    prover.guard_reduce_column_loop column pivot factor n i =
      guardReduceModel pivot factor n (112-i.val) column i := by
  exact guard_reduce_loop_fuel platform pivot factor n (112-i.val) column i (by omega)

/-- The public elimination wrapper uses the same arbitrary start and bound. -/
theorem guard_reduce_column_spec (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (p n : Usize) :
    prover.guard_reduce_column column pivot factor p n =
      guardReduceModel pivot factor n (112-p.val) column p := by
  exact guard_reduce_loop_spec platform column pivot factor n p

/-- Coordinate semantics for a bounded elimination interval. Every requested
coordinate is eliminated once, and every other coordinate is unchanged. -/
theorem guard_reduce_model_readback (platform : I1.PlatformWord64)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n : Usize) (fuel : Nat)
    (column : Array aspis_core.field.M31 112#usize) (i : Usize)
    (budget : 112 ≤ i.val + fuel) (bound : n.val ≤ 112) :
    ∃ out, guardReduceModel pivot factor n fuel column i = ok out ∧
      ∀ j, j < 112 → out[j]! =
        if i.val ≤ j ∧ j < n.val then guardDifferenceWord column[j]! (guardProductWord factor pivot[j]!) else column[j]! := by
  induction fuel generalizing column i with
  | zero =>
    have stop : ¬i < n := by change ¬i.val < n.val; omega
    refine ⟨column, by simp only [guardReduceModel, stop, ite_false], ?_⟩
    intro j hj
    have outside : ¬(i.val ≤ j ∧ j < n.val) := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases h : i < n
    · have hi : i.val < 112 := by change i.val < n.val at h; omega
      have next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform i 1#usize (by change i.val+1 < 65536; omega)
      have budget1 : 112 ≤ (Usize.wrapping_add i 1#usize).val + fuel := by rw [next]; omega
      obtain ⟨out, hout, post⟩ := ih
        (column.set i (guardDifferenceWord column[i.val]! (guardProductWord factor pivot[i.val]!)))
        (Usize.wrapping_add i 1#usize) budget1
      refine ⟨out, by simpa only [guardReduceModel, h, hi, ite_true] using hout, ?_⟩
      intro j hj
      have read := post j hj
      by_cases same : j = i.val
      · subst j
        have outside : ¬((Usize.wrapping_add i 1#usize).val ≤ i.val ∧ i.val < n.val) := by
          rw [next]; omega
        have inside : i.val ≤ i.val ∧ i.val < n.val := ⟨le_refl _, h⟩
        rw [if_neg outside] at read
        rw [Array.getElem!_Nat_set_eq column i i.val _ ⟨rfl, by simpa only [Array.length, Array.property, show (112#usize).val = 112 from rfl] using hi⟩] at read
        simpa only [if_pos inside] using read
      · have frame := Array.getElem!_Nat_set_ne column i j
          (guardDifferenceWord column[i.val]! (guardProductWord factor pivot[i.val]!)) (Ne.symm same)
        have interval : ((Usize.wrapping_add i 1#usize).val ≤ j ∧ j < n.val) ↔
            (i.val ≤ j ∧ j < n.val) := by rw [next]; omega
        simpa only [frame, interval] using read
    · refine ⟨column, by simp only [guardReduceModel, h, ite_false], ?_⟩
      intro j hj
      have outside : ¬(i.val ≤ j ∧ j < n.val) := by change ¬i.val < n.val at h; omega
      rw [if_neg outside]

/-- Source totality plus exact readback, not merely a reached successful run. -/
theorem guard_reduce_column_readback (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (p n : Usize) (bound : n.val ≤ 112) :
    ∃ out, prover.guard_reduce_column column pivot factor p n = ok out ∧
      ∀ j, j < 112 → out[j]! =
        if p.val ≤ j ∧ j < n.val then guardDifferenceWord column[j]! (guardProductWord factor pivot[j]!) else column[j]! := by
  rw [guard_reduce_column_spec platform]
  exact guard_reduce_model_readback platform pivot factor n (112-p.val) column p (by omega) bound

/-- An interval that actually crosses the array end fails at the first
out-of-range write; no fuel choice suppresses that source failure. -/
theorem guard_reduce_model_failure (platform : I1.PlatformWord64)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (n : Usize) (fuel : Nat)
    (column : Array aspis_core.field.M31 112#usize) (i : Usize)
    (budget : 112 ≤ i.val + fuel) (runs : i < n) (over : 112 < n.val) :
    guardReduceModel pivot factor n fuel column i = fail .arrayOutOfBounds := by
  induction fuel generalizing column i with
  | zero => simp only [guardReduceModel, runs, ite_true]
  | succ fuel ih =>
    by_cases hi : i.val < 112
    · have next : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform i 1#usize (by change i.val+1 < 65536; omega)
      have budget1 : 112 ≤ (Usize.wrapping_add i 1#usize).val + fuel := by rw [next]; omega
      have runs1 : Usize.wrapping_add i 1#usize < n := by change _ < n.val; rw [next]; omega
      simp only [guardReduceModel, runs, hi, ite_true]
      exact ih _ _ budget1 runs1
    · simp only [guardReduceModel, runs, hi, ite_true, ite_false]

/-- Every bounds failure of the wrapper is classified explicitly. -/
theorem guard_reduce_column_failure (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (p n : Usize) (runs : p < n) (over : 112 < n.val) :
    prover.guard_reduce_column column pivot factor p n = fail .arrayOutOfBounds := by
  rw [guard_reduce_column_spec platform]
  exact guard_reduce_model_failure platform pivot factor n (112-p.val) column p (by omega) runs over

/-- An empty interval returns its input, even if both indices exceed 112. -/
theorem guard_reduce_column_stopped (platform : I1.PlatformWord64)
    (column : Array aspis_core.field.M31 112#usize)
    (pivot : Array aspis_core.field.M31 112#usize) (factor : aspis_core.field.M31) (p n : Usize) (stop : ¬p < n) :
    prover.guard_reduce_column column pivot factor p n = ok column := by
  rw [guard_reduce_column_spec platform]
  cases (112-p.val) <;> simp only [guardReduceModel, stop, ite_false]

#print axioms guard_reduce_column_spec
#print axioms guard_reduce_model_readback
#print axioms guard_reduce_column_readback
#print axioms guard_reduce_model_failure
#print axioms guard_reduce_column_failure
#print axioms guard_reduce_column_stopped
#print axioms guard_reduce_loop_spec
#print axioms guard_reduce_loop_fuel
#print axioms guard_reduce_body_spec
end PTOP.R2L
end
