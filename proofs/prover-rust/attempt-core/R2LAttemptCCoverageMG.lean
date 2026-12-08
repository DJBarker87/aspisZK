import R2LAttemptCCoverageD

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
abbrev CoveragePolynomial := Array aspis_core.field.QM31 28#usize

theorem coverage_polynomial_add_one (polynomial : CoveragePolynomial) :
    (do
      let q ← Array.index_usize polynomial 0#usize
      let q1 ← aspis_core.field.QM31.add q aspis_core.field.QM31.ONE
      Array.update polynomial 0#usize q1) = (do
      let q1 ← aspis_core.field.QM31.add polynomial[0]! aspis_core.field.QM31.ONE
      ok (polynomial.set 0#usize q1)) := by
  simp only [I2.idx_ok29 polynomial 0#usize (by decide), bind_tc_eq, bind_ok]
  apply congrArg (fun f => aspis_core.field.QM31.add polynomial[0]! aspis_core.field.QM31.ONE >>= f)
  funext q1
  exact guard_update_ok polynomial 0#usize q1 (by decide)

/-- One round, with the original polynomial, bit and prefix order. The bit
uses the native wrapping shift even for malformed incoming shift values. -/
def coverageMGAction (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row exponent : Usize) (tower : aspis_core.field.QM31)
    (raw : SemanticCells) (pref : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    Result (SemanticCells × aspis_core.field.QM31) := do
  let q ← prover.guard3.coverage_linear alpha lane row i
  let m ← prover.guard3.coverage_weight lane i
  let polynomial ← prover.guard3.coverage_power
    ((Array.repeat 28#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE)
    q m exponent
  let polynomial1 ← if lane = 27#usize then do
    let constant ← aspis_core.field.QM31.add polynomial[0]! aspis_core.field.QM31.ONE
    ok (polynomial.set 0#usize constant)
    else ok polynomial
  let bit := Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize
  let coefficient ← aspis_core.field.QM31.mul pref tower
  let raw1 ← prover.guard3.coverage_round raw polynomial1 coefficient bit i exponent
  let factor ← if bit = 0#usize then
    aspis_core.field.QM31.sub aspis_core.field.QM31.ONE alpha[i.val]!
    else ok alpha[i.val]!
  let pref1 ← aspis_core.field.QM31.mul pref factor
  ok (raw1, pref1)

theorem guard3_coverage_mg_body_spec
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row exponent : Usize)
    (tower : aspis_core.field.QM31) (raw : SemanticCells)
    (pref : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_mg_semantics_loop.body alpha lane row exponent tower raw pref i shift =
      if i.val < 10 then do
        let (raw1,pref1) ← coverageMGAction alpha lane row exponent tower raw pref i shift
        ok (ControlFlow.cont (raw1,pref1,Usize.wrapping_add i 1#usize,U32.wrapping_sub shift 1#u32))
      else ok (ControlFlow.done raw) := by
  by_cases entered : i < 10#usize
  · simp only [prover.guard3.coverage_mg_semantics_loop.body, coverageMGAction,
      entered, show i.val < 10 from entered, ite_true, lift, bind_ok]
    rw [guard_update_ok (Array.repeat 28#usize aspis_core.field.QM31.ZERO)
      0#usize aspis_core.field.QM31.ONE (by decide), bind_ok]
    simp only [I2.idx_ok29 alpha i entered, bind_ok, Std.bind_assoc]
    apply congrArg (fun f => prover.guard3.coverage_linear alpha lane row i >>= f)
    funext q
    apply congrArg (fun f => prover.guard3.coverage_weight lane i >>= f)
    funext m
    apply congrArg (fun f => prover.guard3.coverage_power
      ((Array.repeat 28#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE)
      q m exponent >>= f)
    funext polynomial
    by_cases special : lane = 27#usize
    · simp only [special, ite_true]
      rw [I2.idx_ok29 polynomial 0#usize (by decide), bind_ok]
      simp only [Std.bind_assoc, bind_ok]
      apply congrArg (fun f => aspis_core.field.QM31.add polynomial[0]! aspis_core.field.QM31.ONE >>= f)
      funext value
      rw [guard_update_ok polynomial 0#usize value (by decide), bind_ok]
      rfl
    · simp only [special, ite_false, bind_ok]
      rfl
  · simp only [prover.guard3.coverage_mg_semantics_loop.body,
      entered, show ¬i.val < 10 from entered, ite_false]

def coverageMGModel (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row exponent : Usize) (tower : aspis_core.field.QM31) :
    Nat → SemanticCells → aspis_core.field.QM31 → Usize → U32 → Result SemanticCells
  | 0, raw, _, _, _ => ok raw
  | fuel+1, raw, pref, i, shift =>
    if i.val < 10 then do
      let (raw1,pref1) ← coverageMGAction alpha lane row exponent tower raw pref i shift
      coverageMGModel alpha lane row exponent tower fuel raw1 pref1
        (Usize.wrapping_add i 1#usize) (U32.wrapping_sub shift 1#u32)
    else ok raw

theorem coverage_mg_loop_step (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row exponent : Usize) (tower : aspis_core.field.QM31) (raw : SemanticCells)
    (pref : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_mg_semantics_loop raw alpha lane row exponent tower pref i shift =
      if i.val < 10 then do
        let (raw1,pref1) ← coverageMGAction alpha lane row exponent tower raw pref i shift
        prover.guard3.coverage_mg_semantics_loop raw1 alpha lane row exponent tower pref1
          (Usize.wrapping_add i 1#usize) (U32.wrapping_sub shift 1#u32)
      else ok raw := by
  unfold prover.guard3.coverage_mg_semantics_loop
  rw [loop.eq_1]
  dsimp! only
  rw [guard3_coverage_mg_body_spec]
  split
  · simp only [Std.bind_assoc]
    apply congrArg (fun f => coverageMGAction alpha lane row exponent tower raw pref i shift >>= f)
    funext pair
    rcases pair with ⟨raw1,pref1⟩
    dsimp! only
    rw [bind_ok]
  · simp only [bind_ok]

theorem coverage_mg_loop_fuel (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row exponent : Usize)
    (tower : aspis_core.field.QM31) (fuel : Nat) (raw : SemanticCells)
    (pref : aspis_core.field.QM31) (i : Usize) (shift : U32) (budget : 10 ≤ i.val + fuel) :
    prover.guard3.coverage_mg_semantics_loop raw alpha lane row exponent tower pref i shift =
      coverageMGModel alpha lane row exponent tower fuel raw pref i shift := by
  induction fuel generalizing raw pref i shift with
  | zero =>
    rw [coverage_mg_loop_step]
    simp only [coverageMGModel, show ¬i.val < 10 from by omega, ite_false]
  | succ fuel ih =>
    rw [coverage_mg_loop_step, coverageMGModel]
    by_cases entered : i.val < 10
    · simp only [entered, ite_true]
      apply congrArg (fun f => coverageMGAction alpha lane row exponent tower raw pref i shift >>= f)
      funext pair
      apply ih
      rw [indexed_usize_progress platform 10 (by decide) i entered]
      omega
    · simp only [entered, ite_false]

theorem guard3_coverage_mg_loop_spec (platform : I1.PlatformWord64)
    (raw : SemanticCells) (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row exponent : Usize) (tower pref : aspis_core.field.QM31) (i : Usize) (shift : U32) :
    prover.guard3.coverage_mg_semantics_loop raw alpha lane row exponent tower pref i shift =
      coverageMGModel alpha lane row exponent tower (10-i.val) raw pref i shift := by
  exact coverage_mg_loop_fuel platform alpha lane row exponent tower _ raw pref i shift (by omega)

/-- Arbitrary lanes keep exponent-table bounds and tower-construction errors.
No restriction to the twelve caller lanes is silently adopted. -/
theorem guard3_coverage_mg_spec (platform : I1.PlatformWord64)
    (raw : SemanticCells) (alpha : Array aspis_core.field.QM31 10#usize) (lane row : Usize) :
    prover.guard3.coverage_mg_semantics raw alpha lane row = (do
      let exponent ← if lane = 27#usize then ok 26#usize else
        Array.index_usize (Array.make 10#usize [1#usize,3#usize,5#usize,7#usize,9#usize,
          11#usize,15#usize,17#usize,19#usize,21#usize]) (Usize.wrapping_sub lane 16#usize)
      let tower ← if lane = 27#usize then ok aspis_core.field.QM31.ONE else do
        let beta ← Usize.wrapping_sub lane 16#usize % 4#usize
        aspis_core.state_only_hiding.state_only_mask_tower_basis beta
      let initial ← prover.guard3.coverage_initial lane row exponent
      let value ← aspis_core.field.QM31.mul initial tower
      coverageMGModel alpha lane row exponent tower 10 (raw.set 0#usize value)
        aspis_core.field.QM31.ONE 0#usize 10#u32) := by
  unfold prover.guard3.coverage_mg_semantics
  simp only [lift, bind_ok, guard3_coverage_mg_loop_spec platform]
  congr 1
  funext exponent
  congr 1
  funext tower
  congr 1
  funext initial
  congr 1
  funext value
  rw [guard_update_ok raw 0#usize value (by decide), bind_ok]
  rfl

#print axioms coverage_polynomial_add_one
#print axioms guard3_coverage_mg_body_spec
#print axioms coverage_mg_loop_step
#print axioms coverage_mg_loop_fuel
#print axioms guard3_coverage_mg_loop_spec
#print axioms guard3_coverage_mg_spec
end PTOP.R2L.C
end
