import R2LAttemptCInactive

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- One multilinear factor in the emitted bit order. The arbitrary U32 shift
keeps its native wrapping subtraction; no canonical field interpretation is used. -/
def coverageAtValue (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize)
    (v : aspis_core.field.QM31) (i : Usize) (shift : U32) : Result aspis_core.field.QM31 := do
  let bit := Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize
  let factor ← if bit = 0#usize then
    aspis_core.field.QM31.sub aspis_core.field.QM31.ONE alpha[i.val]!
    else ok alpha[i.val]!
  aspis_core.field.QM31.mul v factor

theorem guard3_coverage_at_body_spec (alpha : Array aspis_core.field.QM31 10#usize)
    (row : Usize) (v : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_at_loop.body alpha row v i shift =
      (if i < 10#usize then do
        let next ← coverageAtValue alpha row v i shift
        ok (ControlFlow.cont (next, Usize.wrapping_add i 1#usize, U32.wrapping_sub shift 1#u32))
      else ok (ControlFlow.done v)) := by
  by_cases entered : i < 10#usize
  · simp only [prover.guard3.coverage_at_loop.body, coverageAtValue,
      entered, ite_true, lift, bind_ok, Std.bind_assoc]
    split <;> rw [I2.idx_ok29 alpha i entered, bind_ok]
  · simp only [prover.guard3.coverage_at_loop.body, entered, ite_false]

def coverageAtModel (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize) :
    Nat → aspis_core.field.QM31 → Usize → U32 → Result aspis_core.field.QM31
  | 0, v, _, _ => ok v
  | fuel+1, v, i, shift =>
    if i < 10#usize then do
      let next ← coverageAtValue alpha row v i shift
      coverageAtModel alpha row fuel next (Usize.wrapping_add i 1#usize) (U32.wrapping_sub shift 1#u32)
    else ok v

theorem guard3_coverage_at_loop_step (alpha : Array aspis_core.field.QM31 10#usize)
    (row : Usize) (v : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_at_loop alpha row v i shift = (do
      let flow ← prover.guard3.coverage_at_loop.body alpha row v i shift
      match flow with
      | .done out => ok out
      | .cont (next, j, s) => prover.guard3.coverage_at_loop alpha row next j s) := by
  unfold prover.guard3.coverage_at_loop
  rw [loop.eq_1]
  apply congrArg (fun f => prover.guard3.coverage_at_loop.body alpha row v i shift >>= f)
  funext flow
  cases flow with
  | done out => rfl
  | cont next => rcases next with ⟨_, _, _⟩; rfl

theorem guard3_coverage_at_loop_fuel (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize) (fuel : Nat)
    (v : aspis_core.field.QM31) (i : Usize) (shift : U32) (budget : 10 ≤ i.val + fuel) :
    prover.guard3.coverage_at_loop alpha row v i shift = coverageAtModel alpha row fuel v i shift := by
  induction fuel generalizing v i shift with
  | zero =>
    have stop : ¬i < 10#usize := by change ¬i.val < 10; omega
    rw [guard3_coverage_at_loop_step]
    simp only [guard3_coverage_at_body_spec, coverageAtModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [guard3_coverage_at_loop_step]
    by_cases entered : i < 10#usize
    · rw [guard3_coverage_at_body_spec, if_pos entered, coverageAtModel, if_pos entered]
      simp only [Std.bind_assoc, bind_ok]
      apply congrArg (fun f => coverageAtValue alpha row v i shift >>= f)
      funext next
      apply ih
      have inc : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform i 1#usize
            (by change i.val + 1 < 65536; change i.val < 10 at entered; omega)
      rw [inc]; omega
    · simp only [guard3_coverage_at_body_spec, coverageAtModel, entered, ite_false, bind_ok]

theorem guard3_coverage_at_loop_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize)
    (v : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_at_loop alpha row v i shift =
      coverageAtModel alpha row (10-i.val) v i shift := by
  exact guard3_coverage_at_loop_fuel platform alpha row _ v i shift (by omega)

theorem guard3_coverage_at_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (row : Usize) :
    prover.guard3.coverage_at alpha row =
      coverageAtModel alpha row 10 aspis_core.field.QM31.ONE 0#usize 10#u32 := by
  exact guard3_coverage_at_loop_spec platform alpha row aspis_core.field.QM31.ONE 0#usize 10#u32

#print axioms guard3_coverage_at_body_spec
#print axioms guard3_coverage_at_loop_step
#print axioms guard3_coverage_at_loop_fuel
#print axioms guard3_coverage_at_loop_spec
#print axioms guard3_coverage_at_spec
end PTOP.R2L.C
end
