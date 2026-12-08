import R2LAttemptCCoverageMG

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
abbrev CoveragePoints := Array (Array aspis_core.field.QM31 10#usize) 3#usize

def coverageClaimValue (alpha : Array aspis_core.field.QM31 10#usize)
    (points : CoveragePoints) (row j : Usize) : Result aspis_core.field.QM31 :=
  if j.val < 3 then prover.guard3.coverage_at points[j.val]! row
  else prover.guard3.coverage_extra alpha row

/-- The D lane omits only the fourth value. Balancing is evaluated before
multiplication by beta and before the four ordered limb writes. -/
def coverageClaimsAction (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row : Usize) (balance : Bool) (beta : aspis_core.field.QM31)
    (points : CoveragePoints) (offset : Usize) (column : CoverageColumn) (j : Usize) :
    Result CoverageColumn :=
  if lane = 28#usize ∧ ¬ j.val < 3 then ok column else do
    let value ← coverageClaimValue alpha points row j
    let value1 ← if balance then do
      let dep ← coverageClaimValue alpha points 0#usize j
      aspis_core.field.QM31.sub value dep
      else ok value
    let address := Usize.wrapping_add offset (Usize.wrapping_mul 4#usize j)
    let v ← aspis_core.field.QM31.mul value1 beta
    let c1 ← coverageWrite column address v.c0.a
    let c2 ← coverageWrite c1 (Usize.wrapping_add address 1#usize) v.c0.b
    let c3 ← coverageWrite c2 (Usize.wrapping_add address 2#usize) v.c1.a
    coverageWrite c3 (Usize.wrapping_add address 3#usize) v.c1.b

theorem guard3_coverage_claims_body_spec
    (alpha : Array aspis_core.field.QM31 10#usize) (lane row : Usize)
    (balance : Bool) (beta : aspis_core.field.QM31) (points : CoveragePoints)
    (offset : Usize) (column : CoverageColumn) (j : Usize) :
    prover.guard3.coverage_claims_loop.body alpha lane row balance beta points offset column j =
      indexedStep 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageClaimsAction alpha lane row balance beta points offset) column j := by
  by_cases entered : j < 4#usize
  · by_cases d : lane = 28#usize <;> by_cases point : j < 3#usize
    all_goals simp only [prover.guard3.coverage_claims_loop.body, indexedStep,
      coverageClaimsAction, coverageClaimValue, entered, show j.val < 4 from entered,
      d, point, show (j.val < 3) = (j < 3#usize) from rfl, bne_iff_ne, ne_eq,
      not_true_eq_false, not_false_eq_true, and_self, true_and, false_and,
      ite_true, ite_false, lift, bind_ok, guard3_coverage_set_spec, Std.bind_assoc]
    all_goals try simp only [I2.idx_ok29 points j point, bind_ok, Std.bind_assoc]
  · simp only [prover.guard3.coverage_claims_loop.body, indexedStep,
      entered, show ¬j.val < 4 from entered, ite_false]

theorem guard3_coverage_claims_loop_spec (platform : I1.PlatformWord64)
    (column : CoverageColumn) (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row : Usize) (balance : Bool) (beta : aspis_core.field.QM31)
    (points : CoveragePoints) (offset j : Usize) :
    prover.guard3.coverage_claims_loop column alpha lane row balance beta points offset j =
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageClaimsAction alpha lane row balance beta points offset) (4-j.val) column j := by
  unfold prover.guard3.coverage_claims_loop
  simp only [guard3_coverage_claims_body_spec]
  exact indexed_loop_spec 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (coverageClaimsAction alpha lane row balance beta points offset)
    (indexed_usize_progress platform 4 (by decide)) column j

theorem guard3_coverage_claims_spec (platform : I1.PlatformWord64)
    (column : CoverageColumn) (alpha : Array aspis_core.field.QM31 10#usize)
    (lane row : Usize) (balance : Bool) (beta : aspis_core.field.QM31) :
    prover.guard3.coverage_claims column alpha lane row balance beta = (do
      let points ← aspis_core.state_only_prefix.r0.statement_points alpha
      let laneOffset := if lane < 26#usize then Usize.wrapping_sub lane 16#usize
        else Usize.wrapping_sub lane 17#usize
      let offset := Usize.wrapping_add 1084#usize (Usize.wrapping_mul 16#usize laneOffset)
      indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageClaimsAction alpha lane row balance beta points offset) 4 column 0#usize) := by
  simp only [prover.guard3.coverage_claims, result_ite_ok, lift, bind_ok,
    guard3_coverage_claims_loop_spec platform]
  rfl

#print axioms guard3_coverage_claims_body_spec
#print axioms guard3_coverage_claims_loop_spec
#print axioms guard3_coverage_claims_spec
end PTOP.R2L.C
end
