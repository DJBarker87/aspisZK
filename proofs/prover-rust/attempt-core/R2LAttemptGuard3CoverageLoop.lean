import R2LAttemptGuard3Coverage

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Finite control model, justified below against the exact emitted loop.
At zero fuel a still-running source must already have left the column. -/
def guard3CoverageModel (matrix : Guard3Matrix) (limit : Usize) :
    Nat → Guard3Column → Usize → Result Guard3Column
  | 0, column, p => if p < limit then fail .arrayOutOfBounds else ok column
  | fuel+1, column, p =>
    if p < limit then do
      let out ← guard3CoverageStep column matrix p
      guard3CoverageModel matrix limit fuel out (Usize.wrapping_add p 1#usize)
    else ok column

theorem guard3_coverage_loop_step (column : Guard3Column) (matrix : Guard3Matrix) (limit p : Usize) :
    prover.guard3.coverage_reduce_loop column matrix limit p = (do
      let flow ← prover.guard3.coverage_reduce_loop.body matrix limit column p
      match flow with
      | .cont next => prover.guard3.coverage_reduce_loop next.1 matrix limit next.2
      | .done out => ok out) := by
  unfold prover.guard3.coverage_reduce_loop
  rw [loop.eq_1]
  apply congrArg (fun g => prover.guard3.coverage_reduce_loop.body matrix limit column p >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

theorem guard3_coverage_loop_fuel (platform : I1.PlatformWord64)
    (matrix : Guard3Matrix) (limit : Usize) (fuel : Nat)
    (column : Guard3Column) (p : Usize) (budget : 1344 ≤ p.val+fuel) :
    prover.guard3.coverage_reduce_loop column matrix limit p =
      guard3CoverageModel matrix limit fuel column p := by
  induction fuel generalizing column p with
  | zero =>
    have outside : ¬p.val < 1344 := by omega
    rw [guard3_coverage_loop_step]
    by_cases runs : p < limit <;>
      simp only [guard3_coverage_body_spec platform, guard3CoverageModel, runs, ite_true, ite_false,
        guard3CoverageStep, outside, bind_ok, bind_fail]
  | succ fuel ih =>
    rw [guard3_coverage_loop_step]
    by_cases runs : p < limit
    · by_cases hp : p.val < 1344
      · have next : (Usize.wrapping_add p 1#usize).val = p.val+1 := by
          simpa only [show (1#usize).val = 1 from rfl] using
            I2.wrap_add_small platform p 1#usize (by change p.val+1 < 65536; omega)
        simp only [guard3_coverage_body_spec platform, guard3CoverageModel, runs, ite_true,
          Std.bind_assoc, bind_ok]
        apply congrArg (fun g => guard3CoverageStep column matrix p >>= g)
        funext out
        exact ih _ _ (by rw [next]; omega)
      · simp only [guard3_coverage_body_spec platform, guard3CoverageModel, runs, ite_true,
          guard3CoverageStep, hp, ite_false, bind_fail]
    · simp only [guard3_coverage_body_spec platform, guard3CoverageModel, runs, ite_false, bind_ok]

theorem guard3_coverage_loop_spec (platform : I1.PlatformWord64)
    (column : Guard3Column) (matrix : Guard3Matrix) (limit p : Usize) :
    prover.guard3.coverage_reduce_loop column matrix limit p =
      guard3CoverageModel matrix limit (1344-p.val) column p := by
  exact guard3_coverage_loop_fuel platform matrix limit _ column p (by omega)

theorem guard3_coverage_reduce_spec (platform : I1.PlatformWord64)
    (column : Guard3Column) (matrix : Guard3Matrix) (limit : Usize) :
    prover.guard3.coverage_reduce column matrix limit =
      guard3CoverageModel matrix limit 1344 column 0#usize := by
  exact guard3_coverage_loop_spec platform column matrix limit 0#usize

/-- Every normal pivot-matrix index is total, including a zero factor. -/
theorem guard3_coverage_step_total (platform : I1.PlatformWord64)
    (column : Guard3Column) (matrix : Guard3Matrix) (p : Usize) (bound : p.val < 1272) :
    ∃ out, guard3CoverageStep column matrix p = ok out := by
  have hp : p.val < 1344 := by omega
  simp only [guard3CoverageStep, hp, bound, ite_true]
  split
  · exact ⟨column, rfl⟩
  · obtain ⟨out, hout, _⟩ := guard3_reduce_pivot_readback platform column matrix[p.val]!
      (column[(guardBlock p).val]!)[(guardOffset p).val]! p
    exact ⟨out, (guard3_reduce_pivot_spec platform column matrix[p.val]!
      (column[(guardBlock p).val]!)[(guardOffset p).val]! p).symm.trans hout⟩

theorem guard3_coverage_model_total (platform : I1.PlatformWord64)
    (matrix : Guard3Matrix) (limit : Usize) (fuel : Nat)
    (column : Guard3Column) (p : Usize)
    (budget : 1344 ≤ p.val+fuel) (bound : limit.val ≤ 1272) :
    ∃ out, guard3CoverageModel matrix limit fuel column p = ok out := by
  induction fuel generalizing column p with
  | zero =>
    have stop : ¬p < limit := by change ¬p.val < limit.val; omega
    exact ⟨column, by simp only [guard3CoverageModel, stop, ite_false]⟩
  | succ fuel ih =>
    by_cases runs : p < limit
    · have hp : p.val < 1272 := by change p.val < limit.val at runs; omega
      have next : (Usize.wrapping_add p 1#usize).val = p.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform p 1#usize (by change p.val+1 < 65536; omega)
      obtain ⟨mid, hmid⟩ := guard3_coverage_step_total platform column matrix p hp
      obtain ⟨out, hout⟩ := ih mid (Usize.wrapping_add p 1#usize) (by rw [next]; omega)
      exact ⟨out, by simpa only [guard3CoverageModel, runs, ite_true, hmid, bind_ok] using hout⟩
    · exact ⟨column, by simp only [guard3CoverageModel, runs, ite_false]⟩

/-- Total source coverage reduction for any raw matrix when limit≤1272.
The separate full-result equation above retains every invalid-limit failure. -/
theorem guard3_coverage_reduce_total (platform : I1.PlatformWord64)
    (column : Guard3Column) (matrix : Guard3Matrix) (limit : Usize) (bound : limit.val ≤ 1272) :
    ∃ out, prover.guard3.coverage_reduce column matrix limit = ok out := by
  rw [guard3_coverage_reduce_spec platform]
  exact guard3_coverage_model_total platform matrix limit _ column 0#usize (by decide) bound

#print axioms guard3_coverage_loop_step
#print axioms guard3_coverage_loop_fuel
#print axioms guard3_coverage_loop_spec
#print axioms guard3_coverage_reduce_spec
#print axioms guard3_coverage_step_total
#print axioms guard3_coverage_model_total
#print axioms guard3_coverage_reduce_total
end PTOP.R2L
end
