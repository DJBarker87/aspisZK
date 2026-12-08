import R2LMaterialM31Balance

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def sampleColumn {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) := do
  let (r, next, values) ← fillValues (rejectMaskM31 dg 16) 1024 self
    (alloc.vec.Vec.with_capacity aspis_core.field.M31 1024#usize)
  match r with
  | .Err error => ok (core.result.Result.Err error, next)
  | .Ok _ => do
    let (slice, giveBack) := alloc.vec.Vec.deref_mut values
    let (r1, balanced) ← balanceM31Table slice dependent active
    match r1 with
    | .Ok _ => ok (core.result.Result.Ok (giveBack balanced), next)
    | .Err error => ok (core.result.Result.Err error, next)

/-- All-outcome column sampler equation: sample 1024 field values in order, then
balance the selected coordinate, retaining checked failures and vector return. -/
theorem sample_column {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :
    sample_mask_column dg self active dependent = sampleColumn dg self active dependent := by
  unfold sample_mask_column sampleColumn
  simp only [trace_rows platform, bind_tc_eq, bind_ok, mask_m31_into]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext triple
  rcases triple with ⟨r, next, values⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, lift, balance_m31 platform]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, balanced⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, alloc.vec.Vec.deref_mut]

#print axioms sample_column
end PTOP.R2L.Material
end
