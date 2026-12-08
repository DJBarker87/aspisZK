import R2LMaterialMaskSeed

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

def sampleCells {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (count : Usize) := do
  let (r, next, values) ← fillValues (rejectMaskM31 dg 16) count.val self
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 count)
  match r with
  | .Ok _ => ok (core.result.Result.Ok values, next)
  | .Err error => ok (core.result.Result.Err error, next)

/-- All-outcome relation-free cell sampler for any count, without fixture
numerals, allocation-success or sampler-success hypotheses. -/
theorem sample_cells {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (count : Usize) :
    sample_mask_cells dg self count = sampleCells dg self count := by
  unfold sample_mask_cells sampleCells
  simp only [mask_m31_into, bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext triple
  rcases triple with ⟨r, next, values⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

#print axioms sample_cells
end PTOP.R2L.Material
end
