import R2LMaterialSampleG

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Exact body, including the unchanged accumulated vector on a sampler error.
The wrapping increment is retained until the loop invariant rules out wrap. -/
theorem mask_m31_body {H : Type} (dg : aspis_core.digest.Digest32 H)
    (count index : Usize) (self : SeedExpander H)
    (values : alloc.vec.Vec aspis_core.field.M31) :
    sample_m31_into_loop.body dg count self values index =
      fillStep (rejectMaskM31 dg 16) count self values index := by
  unfold sample_m31_into_loop.body fillStep
  split <;> simp only [mask_m31, bind_tc_eq]
  · apply congrArg (fun k => Aeneas.Std.bind (rejectMaskM31 dg 16 self) k)
    funext pair
    rcases pair with ⟨r, next⟩
    simp only [uncurry_apply_pair]
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, lift]

#print axioms mask_m31_body
end PTOP.R2L.Material
end
