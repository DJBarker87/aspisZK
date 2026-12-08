import R2LMaterialMaskRejectionLoop

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Four ordered field samplers. A later coordinate is never requested after an
error; all rejected candidates, external failures and final states are retained. -/
def maskSampleQM31 {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) :=
  sampleThen (rejectMaskM31 dg 16 self) fun a s1 =>
  sampleThen (rejectMaskM31 dg 16 s1) fun b s2 =>
  sampleThen (rejectMaskM31 dg 16 s2) fun c s3 =>
  sampleThen (rejectMaskM31 dg 16 s3) fun d s4 =>
    ok (core.result.Result.Ok ({c0 := {a := a, b := b}, c1 := {a := c, b := d}} :
      aspis_core.field.QM31), s4)

/-- Complete equation for the exact emitted qm31, with no success assumption. -/
theorem mask_qm31 {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) :
    SeedExpander.qm31 dg self = maskSampleQM31 dg self := by
  unfold SeedExpander.qm31 maskSampleQM31
  simp only [mask_m31, sampleThen_match, bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind (rejectMaskM31 dg 16 self) k)
  funext pair
  rcases pair with ⟨r, st1⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectMaskM31 dg 16 st1) k)
  funext pair
  rcases pair with ⟨r, st2⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectMaskM31 dg 16 st2) k)
  funext pair
  rcases pair with ⟨r, st3⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (rejectMaskM31 dg 16 st3) k)
  funext pair
  rcases pair with ⟨r, st4⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, aspis_core.field.CM31.new, uncurry_apply_pair]
  all_goals first | rfl | skip

#print axioms mask_qm31
end PTOP.R2L.Material
end
