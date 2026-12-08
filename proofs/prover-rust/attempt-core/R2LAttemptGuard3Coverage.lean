import R2LAttemptGuard3ReducePost

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem guard_m31_ne_raw (a b : aspis_core.field.M31) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
  exact ⟨fun h => congrArg (fun x : U32 => x.val) h, UScalar.eq_of_val_eq⟩

/-- The larger coverage column stores twelve complete blocks, even though the
pivot matrix stores only 1272 columns. Those two bounds must remain separate. -/
theorem guard3_coverage_block_bound (p : Usize) :
    (guardBlock p).val < 12 ↔ p.val < 1344 := by
  rw [(guard_block_spec p).2]
  omega

abbrev Guard3Column := Array (Array aspis_core.field.M31 112#usize) 12#usize
abbrev Guard3Matrix := Array Guard3Column 1272#usize

/-- A complete raw operational step: zero entries skip the matrix read, while
nonzero entries beyond its 1272 columns fail. The column bound is 1344. -/
def guard3CoverageStep (column : Guard3Column) (matrix : Guard3Matrix) (p : Usize) :
    Result Guard3Column :=
  if p.val < 1344 then
    let factor := (column[(guardBlock p).val]!)[(guardOffset p).val]!
    if factor = aspis_core.field.M31.ZERO then ok column
    else if p.val < 1272 then
      guard3ReducePivotModel matrix[p.val]! factor p (12-(guardBlock p).val) column (guardBlock p)
    else fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

theorem guard3_coverage_body_spec (platform : I1.PlatformWord64)
    (matrix : Guard3Matrix) (limit : Usize) (column : Guard3Column) (p : Usize) :
    prover.guard3.coverage_reduce_loop.body matrix limit column p =
      if p < limit then do
        let out ← guard3CoverageStep column matrix p
        ok (ControlFlow.cont (out, Usize.wrapping_add p 1#usize))
      else ok (ControlFlow.done column) := by
  by_cases runs : p < limit
  · simp only [prover.guard3.coverage_reduce_loop.body, runs, ite_true,
      (guard_block_spec p).1, guard_offset_eq, bind_ok]
    by_cases hp : p.val < 1344
    · have blockBound : (guardBlock p).val < 12 := (guard3_coverage_block_bound p).2 hp
      rw [I2.idx_ok29 column (guardBlock p) blockBound, bind_ok,
        I2.idx_ok29 column[(guardBlock p).val]! (guardOffset p) (guard_offset_bound p), bind_ok,
        guard_m31_ne_raw, bind_ok]
      simp only [guard3CoverageStep, hp, ite_true]
      by_cases zero : (column[(guardBlock p).val]!)[(guardOffset p).val]! = aspis_core.field.M31.ZERO
      · simp only [ne_eq, zero, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true, bind_ok, lift]
      · simp only [ne_eq, zero, not_false_eq_true, decide_true, ite_true, ite_false]
        by_cases hm : p.val < 1272
        · simp only [hm, ite_true]
          rw [I2.idx_ok29 matrix p hm, bind_ok, guard3_reduce_pivot_spec platform]
          apply congrArg (fun g => guard3ReducePivotModel matrix[p.val]!
            (column[(guardBlock p).val]!)[(guardOffset p).val]! p (12-(guardBlock p).val) column (guardBlock p) >>= g)
          funext out
          simp only [lift, bind_ok]
        · simp only [hm, ite_false]
          rw [guard_index_invalid matrix p (by change 1272 ≤ p.val; omega), bind_fail]
          simp only [bind_tc_eq, bind_fail]
    · have outside : 12 ≤ (guardBlock p).val := by
        have h := guard3_coverage_block_bound p
        omega
      rw [guard_index_invalid column (guardBlock p) outside, bind_fail]
      simp only [guard3CoverageStep, hp, ite_false, bind_fail]
  · simp only [prover.guard3.coverage_reduce_loop.body, runs, ite_false]

#print axioms guard_m31_ne_raw
#print axioms guard3_coverage_block_bound
#print axioms guard3_coverage_body_spec
end PTOP.R2L
end
