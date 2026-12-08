import R2LAttemptCIndexed
import R2LAttemptGuardCells

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Inhabited aspis_core.field.QM31 :=
  ⟨aspis_core.field.QM31.ZERO⟩

abbrev CoveragePoly := Array aspis_core.field.QM31 28#usize
abbrev CoverageRawVec := Array aspis_core.field.QM31 271#usize

theorem guard3_coverage_weight_spec (lane i : Usize) :
    prover.guard3.coverage_weight lane i =
      let i1 := Usize.wrapping_mul 22#usize i
      let i2 := Usize.wrapping_add 3#usize i1
      let i3 := if lane = 27#usize
        then Usize.wrapping_mul 16#usize (Usize.wrapping_add 17#usize (Usize.wrapping_mul 8#usize i))
        else 0#usize
      ok (UScalar.cast .U32 (Usize.wrapping_add i2 i3)) := by
  unfold prover.guard3.coverage_weight
  by_cases h : lane = 27#usize
  · simp only [h, ite_true, lift, bind_ok]
  · simp only [h, ite_false, lift, bind_ok]

def coverageRoundAction (polynomial : CoveragePoly) (scale : aspis_core.field.QM31)
    (bit i exponent : Usize) (raw : CoverageRawVec) (k : Usize) : Result CoverageRawVec := do
  let direct ← if bit = 0#usize then
    if k <= exponent then Array.index_usize polynomial k else ok aspis_core.field.QM31.ZERO
    else ok aspis_core.field.QM31.ZERO
  let shifted ← if bit = 0#usize then do
    let q ← Array.index_usize polynomial (Usize.wrapping_sub k 1#usize)
    aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO q
    else Array.index_usize polynomial (Usize.wrapping_sub k 1#usize)
  let q ← aspis_core.field.QM31.add direct shifted
  let q1 ← aspis_core.field.QM31.mul scale q
  let i2 := Usize.wrapping_mul 27#usize i
  let i3 := Usize.wrapping_add 1#usize i2
  let i4 := Usize.wrapping_add i3 k
  let i5 := Usize.wrapping_sub i4 1#usize
  Array.update raw i5 q1

theorem guard3_coverage_round_body_spec (polynomial : CoveragePoly)
    (scale : aspis_core.field.QM31) (bit i exponent : Usize)
    (raw : CoverageRawVec) (k : Usize) :
    prover.guard3.coverage_round_loop.body polynomial scale bit i exponent raw k =
      indexedStep ((Usize.wrapping_add exponent 1#usize).val + 1)
        (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (coverageRoundAction polynomial scale bit i exponent) raw k := by
  unfold prover.guard3.coverage_round_loop.body
  simp only [lift, bind_ok]
  by_cases entered : k <= Usize.wrapping_add exponent 1#usize
  · have hlt : k.val < (Usize.wrapping_add exponent 1#usize).val + 1 := by
      have hle : k.val ≤ (Usize.wrapping_add exponent 1#usize).val := entered
      omega
    simp only [indexedStep, coverageRoundAction, entered, hlt, ite_true,
      Std.bind_assoc]
  · have hge : ¬k.val < (Usize.wrapping_add exponent 1#usize).val + 1 := by
      have hgt : ¬k.val ≤ (Usize.wrapping_add exponent 1#usize).val := entered
      omega
    simp only [indexedStep, entered, hge, ite_false]

theorem guard3_coverage_round_loop_spec (platform : I1.PlatformWord64)
    (raw : CoverageRawVec) (polynomial : CoveragePoly)
    (scale : aspis_core.field.QM31) (bit i exponent : Usize)
    (hexp : exponent.val < 65534) (k : Usize) :
    prover.guard3.coverage_round_loop raw polynomial scale bit i exponent k =
      indexedModel ((Usize.wrapping_add exponent 1#usize).val + 1)
        (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (coverageRoundAction polynomial scale bit i exponent)
        ((Usize.wrapping_add exponent 1#usize).val + 1 - k.val) raw k := by
  unfold prover.guard3.coverage_round_loop
  simp only [guard3_coverage_round_body_spec]
  have hsmall : (Usize.wrapping_add exponent 1#usize).val + 1 ≤ 65535 := by
    have h1 : (Usize.wrapping_add exponent 1#usize).val = exponent.val + 1 := by
      simpa only [show (1#usize).val = 1 from rfl] using
        I2.wrap_add_small platform exponent 1#usize (by change exponent.val + 1 < 65536; omega)
    omega
  exact indexed_loop_spec ((Usize.wrapping_add exponent 1#usize).val + 1)
    (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
    (coverageRoundAction polynomial scale bit i exponent)
    (indexed_usize_progress platform _ hsmall) raw k

theorem guard3_coverage_round_spec (platform : I1.PlatformWord64)
    (raw : CoverageRawVec) (polynomial : CoveragePoly)
    (scale : aspis_core.field.QM31) (bit i exponent : Usize)
    (hexp : exponent.val < 65534) :
    prover.guard3.coverage_round raw polynomial scale bit i exponent =
      indexedModel ((Usize.wrapping_add exponent 1#usize).val + 1)
        (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (coverageRoundAction polynomial scale bit i exponent)
        (Usize.wrapping_add exponent 1#usize).val raw 1#usize := by
  exact guard3_coverage_round_loop_spec platform raw polynomial scale bit i exponent hexp 1#usize

theorem guard3_coverage_power_cell_spec (polynomial : CoveragePoly)
    (a : aspis_core.field.QM31) (b : aspis_core.field.M31) (k : Usize) :
    prover.guard3.coverage_power_cell polynomial a b k = (do
      let shifted ← if k = 0#usize then ok aspis_core.field.QM31.ZERO
        else do
          let q ← Array.index_usize polynomial (Usize.wrapping_sub k 1#usize)
          aspis_core.field.QM31.mul_m31 q b
      let q ← Array.index_usize polynomial k
      let q1 ← aspis_core.field.QM31.mul q a
      let q2 ← aspis_core.field.QM31.add q1 shifted
      Array.update polynomial k q2) := by
  unfold prover.guard3.coverage_power_cell
  by_cases h : k = 0#usize
  · simp only [h, ite_true, lift, bind_ok]
  · simp only [h, ite_false, lift, bind_ok]

theorem guard3_coverage_power_step_body_spec
    (a : aspis_core.field.QM31) (b : aspis_core.field.M31)
    (polynomial : CoveragePoly) (k : Usize) :
    prover.guard3.coverage_power_step_loop.body a b polynomial k =
      if 0 < k.val then do
        let k1 := Usize.wrapping_sub k 1#usize
        let polynomial1 ← prover.guard3.coverage_power_cell polynomial a b k1
        ok (ControlFlow.cont (polynomial1, k1))
      else ok (ControlFlow.done polynomial) := by
  by_cases entered : k > 0#usize
  · simp only [prover.guard3.coverage_power_step_loop.body, entered,
      show 0 < k.val from entered, ite_true, lift, bind_ok]
  · simp only [prover.guard3.coverage_power_step_loop.body, entered,
      show ¬0 < k.val from entered, ite_false]

def coveragePowerStepModel (a : aspis_core.field.QM31) (b : aspis_core.field.M31) :
    Nat → CoveragePoly → Usize → Result CoveragePoly
  | 0, polynomial, _ => ok polynomial
  | fuel + 1, polynomial, k =>
    if 0 < k.val then do
      let k1 := Usize.wrapping_sub k 1#usize
      let polynomial1 ← prover.guard3.coverage_power_cell polynomial a b k1
      coveragePowerStepModel a b fuel polynomial1 k1
    else ok polynomial

theorem coverage_power_step_loop_step
    (a : aspis_core.field.QM31) (b : aspis_core.field.M31)
    (polynomial : CoveragePoly) (k : Usize) :
    prover.guard3.coverage_power_step_loop polynomial a b k =
      if 0 < k.val then do
        let k1 := Usize.wrapping_sub k 1#usize
        let polynomial1 ← prover.guard3.coverage_power_cell polynomial a b k1
        prover.guard3.coverage_power_step_loop polynomial1 a b k1
      else ok polynomial := by
  unfold prover.guard3.coverage_power_step_loop
  rw [loop.eq_1]
  dsimp only
  rw [guard3_coverage_power_step_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1
    funext polynomial1
    rw [bind_ok]
  · simp only [bind_ok]

theorem coverage_power_step_loop_fuel (platform : I1.PlatformWord64)
    (a : aspis_core.field.QM31) (b : aspis_core.field.M31)
    (fuel : Nat) (polynomial : CoveragePoly) (k : Usize) (budget : k.val ≤ fuel) :
    prover.guard3.coverage_power_step_loop polynomial a b k =
      coveragePowerStepModel a b fuel polynomial k := by
  induction fuel generalizing polynomial k with
  | zero =>
    rw [coverage_power_step_loop_step]
    simp only [coveragePowerStepModel, show ¬0 < k.val from by omega, ite_false]
  | succ fuel ih =>
    rw [coverage_power_step_loop_step, coveragePowerStepModel]
    by_cases entered : 0 < k.val
    · simp only [entered, ite_true]
      congr 1
      funext polynomial1
      have hsub : (Usize.wrapping_sub k 1#usize).val = k.val - 1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_sub_small platform k 1#usize (by change 1 ≤ k.val; omega)
      apply ih
      omega
    · simp only [entered, ite_false]

theorem guard3_coverage_power_step_loop_spec (platform : I1.PlatformWord64)
    (polynomial : CoveragePoly) (a : aspis_core.field.QM31) (b : aspis_core.field.M31) (k : Usize) :
    prover.guard3.coverage_power_step_loop polynomial a b k =
      coveragePowerStepModel a b k.val polynomial k := by
  exact coverage_power_step_loop_fuel platform a b _ polynomial k (by omega)

theorem guard3_coverage_power_step_spec (platform : I1.PlatformWord64)
    (polynomial : CoveragePoly) (a : aspis_core.field.QM31) (b : aspis_core.field.M31) (d : Usize) :
    prover.guard3.coverage_power_step polynomial a b d =
      let k := Usize.wrapping_add d 2#usize
      coveragePowerStepModel a b k.val polynomial k := by
  unfold prover.guard3.coverage_power_step
  simp only [lift, bind_ok]
  exact guard3_coverage_power_step_loop_spec platform polynomial a b (Usize.wrapping_add d 2#usize)

theorem guard3_coverage_power_body_spec (platform : I1.PlatformWord64)
    (a : aspis_core.field.QM31) (b : aspis_core.field.M31) (exponent : Usize)
    (polynomial : CoveragePoly) (d : Usize) :
    prover.guard3.coverage_power_loop.body a b exponent polynomial d =
      indexedStep exponent.val (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (fun p i =>
          let k := Usize.wrapping_add i 2#usize
          coveragePowerStepModel a b k.val p k)
        polynomial d := by
  by_cases entered : d < exponent
  · simp only [prover.guard3.coverage_power_loop.body, indexedStep,
      entered, show d.val < exponent.val from entered, ite_true, lift, bind_ok]
    rw [guard3_coverage_power_step_spec platform]
  · simp only [prover.guard3.coverage_power_loop.body, indexedStep,
      entered, show ¬d.val < exponent.val from entered, ite_false]

theorem guard3_coverage_power_loop_spec (platform : I1.PlatformWord64)
    (polynomial : CoveragePoly) (a : aspis_core.field.QM31) (b : aspis_core.field.M31)
    (exponent : Usize) (hexp : exponent.val ≤ 65535) (d : Usize) :
    prover.guard3.coverage_power_loop polynomial a b exponent d =
      indexedModel exponent.val (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (fun p i =>
          let k := Usize.wrapping_add i 2#usize
          coveragePowerStepModel a b k.val p k)
        (exponent.val - d.val) polynomial d := by
  unfold prover.guard3.coverage_power_loop
  simp only [guard3_coverage_power_body_spec platform]
  exact indexed_loop_spec exponent.val (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
    _ (indexed_usize_progress platform exponent.val hexp) polynomial d

theorem guard3_coverage_power_spec (platform : I1.PlatformWord64)
    (polynomial : CoveragePoly) (a : aspis_core.field.QM31) (b : aspis_core.field.M31)
    (exponent : Usize) (hexp : exponent.val ≤ 65535) :
    prover.guard3.coverage_power polynomial a b exponent =
      indexedModel exponent.val (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (fun p i =>
          let k := Usize.wrapping_add i 2#usize
          coveragePowerStepModel a b k.val p k)
        exponent.val polynomial 0#usize := by
  exact guard3_coverage_power_loop_spec platform polynomial a b exponent hexp 0#usize

def coverageInitialAction (lane row : Usize) (v : aspis_core.field.M31) (shift1 : U32)
    (j : Usize) : Result aspis_core.field.M31 := do
  let i := Usize.wrapping_shr row shift1
  let i1 := i &&& 1#usize
  if i1 != 0#usize then do
    let m ← prover.guard3.coverage_weight lane j
    aspis_core.field.M31.add v m
  else ok v

theorem guard3_coverage_initial_body_spec (lane row : Usize)
    (v : aspis_core.field.M31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_initial_loop.body lane row v j shift =
      if j.val < 10 then do
        let shift1 := U32.wrapping_sub shift 1#u32
        let v1 ← coverageInitialAction lane row v shift1 j
        ok (ControlFlow.cont (v1, Usize.wrapping_add j 1#usize, shift1))
      else ok (ControlFlow.done v) := by
  by_cases entered : j < 10#usize
  · simp only [prover.guard3.coverage_initial_loop.body, coverageInitialAction,
      entered, show j.val < 10 from entered, ite_true, lift, bind_ok]
  · simp only [prover.guard3.coverage_initial_loop.body,
      entered, show ¬j.val < 10 from entered, ite_false]

def coverageInitialModel (lane row : Usize) :
    Nat → aspis_core.field.M31 → Usize → U32 → Result aspis_core.field.M31
  | 0, v, _, _ => ok v
  | fuel + 1, v, j, shift =>
    if j.val < 10 then do
      let shift1 := U32.wrapping_sub shift 1#u32
      let v1 ← coverageInitialAction lane row v shift1 j
      coverageInitialModel lane row fuel v1 (Usize.wrapping_add j 1#usize) shift1
    else ok v

theorem coverage_initial_loop_step (lane row : Usize)
    (v : aspis_core.field.M31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_initial_loop lane row v j shift =
      if j.val < 10 then do
        let shift1 := U32.wrapping_sub shift 1#u32
        let v1 ← coverageInitialAction lane row v shift1 j
        prover.guard3.coverage_initial_loop lane row v1 (Usize.wrapping_add j 1#usize) shift1
      else ok v := by
  unfold prover.guard3.coverage_initial_loop
  rw [loop.eq_1]
  dsimp only
  rw [guard3_coverage_initial_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1
    funext v1
    rw [bind_ok]
  · simp only [bind_ok]

theorem coverage_initial_loop_fuel (platform : I1.PlatformWord64) (lane row : Usize)
    (fuel : Nat) (v : aspis_core.field.M31) (j : Usize) (shift : U32)
    (budget : 10 ≤ j.val + fuel) :
    prover.guard3.coverage_initial_loop lane row v j shift =
      coverageInitialModel lane row fuel v j shift := by
  induction fuel generalizing v j shift with
  | zero =>
    rw [coverage_initial_loop_step]
    simp only [coverageInitialModel, show ¬j.val < 10 from by omega, ite_false]
  | succ fuel ih =>
    rw [coverage_initial_loop_step, coverageInitialModel]
    by_cases entered : j.val < 10
    · simp only [entered, ite_true]
      congr 1
      funext v1
      apply ih
      rw [indexed_usize_progress platform 10 (by decide) j entered]
      omega
    · simp only [entered, ite_false]

theorem guard3_coverage_initial_loop_spec (platform : I1.PlatformWord64)
    (lane row : Usize) (v : aspis_core.field.M31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_initial_loop lane row v j shift =
      coverageInitialModel lane row (10 - j.val) v j shift := by
  exact coverage_initial_loop_fuel platform lane row _ v j shift (by omega)

theorem guard3_coverage_initial_spec (platform : I1.PlatformWord64)
    (lane row exponent : Usize) :
    prover.guard3.coverage_initial lane row exponent = (do
      let v ← coverageInitialModel lane row 10 aspis_core.field.M31.ZERO 0#usize 10#u32
      let m ← aspis_core.field.M31.pow v (UScalar.cast .U64 exponent)
      let z ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m
      if lane = 27#usize then aspis_core.field.QM31.add z aspis_core.field.QM31.ONE else ok z) := by
  unfold prover.guard3.coverage_initial
  rw [guard3_coverage_initial_loop_spec platform]
  simp only [lift, bind_ok]
  rfl

def coverageLinearAction (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row round : Usize) (v : aspis_core.field.QM31) (shift1 : U32) (j : Usize) :
    Result aspis_core.field.QM31 := do
  if j < round then do
    let m ← prover.guard3.coverage_weight lane j
    let q1 ← aspis_core.field.QM31.mul_m31 alpha[j.val]! m
    aspis_core.field.QM31.add v q1
  else if j > round then do
    let i := Usize.wrapping_shr row shift1
    let i1 := i &&& 1#usize
    if i1 != 0#usize then do
      let m ← prover.guard3.coverage_weight lane j
      let q ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 m
      aspis_core.field.QM31.add v q
    else ok v
  else ok v

theorem guard3_coverage_linear_body_spec (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row round : Usize) (v : aspis_core.field.QM31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_linear_loop.body alpha lane row round v j shift =
      if j.val < 10 then do
        let shift1 := U32.wrapping_sub shift 1#u32
        let v1 ← coverageLinearAction alpha lane row round v shift1 j
        ok (ControlFlow.cont (v1, Usize.wrapping_add j 1#usize, shift1))
      else ok (ControlFlow.done v) := by
  by_cases entered : j < 10#usize
  · simp only [prover.guard3.coverage_linear_loop.body, coverageLinearAction,
      entered, show j.val < 10 from entered, ite_true, lift, bind_ok]
    by_cases hjr : j < round
    · simp only [hjr, ite_true]
      rw [I2.idx_ok29 alpha j entered, bind_ok]
    · simp only [hjr, ite_false]
  · simp only [prover.guard3.coverage_linear_loop.body,
      entered, show ¬j.val < 10 from entered, ite_false]

def coverageLinearModel (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row round : Usize) :
    Nat → aspis_core.field.QM31 → Usize → U32 → Result aspis_core.field.QM31
  | 0, v, _, _ => ok v
  | fuel + 1, v, j, shift =>
    if j.val < 10 then do
      let shift1 := U32.wrapping_sub shift 1#u32
      let v1 ← coverageLinearAction alpha lane row round v shift1 j
      coverageLinearModel alpha lane row round fuel v1 (Usize.wrapping_add j 1#usize) shift1
    else ok v

theorem coverage_linear_loop_step (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row round : Usize) (v : aspis_core.field.QM31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_linear_loop alpha lane row round v j shift =
      if j.val < 10 then do
        let shift1 := U32.wrapping_sub shift 1#u32
        let v1 ← coverageLinearAction alpha lane row round v shift1 j
        prover.guard3.coverage_linear_loop alpha lane row round v1 (Usize.wrapping_add j 1#usize) shift1
      else ok v := by
  unfold prover.guard3.coverage_linear_loop
  rw [loop.eq_1]
  dsimp only
  rw [guard3_coverage_linear_body_spec]
  split
  · simp only [Std.bind_assoc]
    congr 1
    funext v1
    rw [bind_ok]
  · simp only [bind_ok]

theorem coverage_linear_loop_fuel (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row round : Usize)
    (fuel : Nat) (v : aspis_core.field.QM31) (j : Usize) (shift : U32)
    (budget : 10 ≤ j.val + fuel) :
    prover.guard3.coverage_linear_loop alpha lane row round v j shift =
      coverageLinearModel alpha lane row round fuel v j shift := by
  induction fuel generalizing v j shift with
  | zero =>
    rw [coverage_linear_loop_step]
    simp only [coverageLinearModel, show ¬j.val < 10 from by omega, ite_false]
  | succ fuel ih =>
    rw [coverage_linear_loop_step, coverageLinearModel]
    by_cases entered : j.val < 10
    · simp only [entered, ite_true]
      congr 1
      funext v1
      apply ih
      rw [indexed_usize_progress platform 10 (by decide) j entered]
      omega
    · simp only [entered, ite_false]

theorem guard3_coverage_linear_loop_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row round : Usize)
    (v : aspis_core.field.QM31) (j : Usize) (shift : U32) :
    prover.guard3.coverage_linear_loop alpha lane row round v j shift =
      coverageLinearModel alpha lane row round (10 - j.val) v j shift := by
  exact coverage_linear_loop_fuel platform alpha lane row round _ v j shift (by omega)

theorem guard3_coverage_linear_spec (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row round : Usize) :
    prover.guard3.coverage_linear alpha lane row round =
      coverageLinearModel alpha lane row round 10 aspis_core.field.QM31.ZERO 0#usize 10#u32 := by
  exact guard3_coverage_linear_loop_spec platform alpha lane row round
    aspis_core.field.QM31.ZERO 0#usize 10#u32

#print axioms guard3_coverage_weight_spec
#print axioms guard3_coverage_round_body_spec
#print axioms guard3_coverage_round_loop_spec
#print axioms guard3_coverage_round_spec
#print axioms guard3_coverage_power_cell_spec
#print axioms guard3_coverage_power_step_body_spec
#print axioms guard3_coverage_power_step_loop_spec
#print axioms guard3_coverage_power_step_spec
#print axioms guard3_coverage_power_body_spec
#print axioms guard3_coverage_power_loop_spec
#print axioms guard3_coverage_power_spec
#print axioms guard3_coverage_initial_body_spec
#print axioms guard3_coverage_initial_loop_spec
#print axioms guard3_coverage_initial_spec
#print axioms guard3_coverage_linear_body_spec
#print axioms guard3_coverage_linear_loop_spec
#print axioms guard3_coverage_linear_spec
end PTOP.R2L.C
end
