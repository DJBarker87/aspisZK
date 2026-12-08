import R2LMaterialBalance

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Finite sampler followed by checked balancing. Both Rust errors retain the
state at the last sampler read; outer failures and the vector give-back remain. -/
def samplePadding {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : SeedExpander H) (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :=
  sampleThen (paddingValues dg active dependent 1024 self
    (alloc.vec.Vec.with_capacity aspis_core.field.QM31 1024#usize) 0#usize) fun values next => do
    let (slice, giveBack) := alloc.vec.Vec.deref_mut values
    let (r, balanced) ← balanceTable slice dependent active
    match r with
    | .Ok _ => ok (core.result.Result.Ok (giveBack balanced), next)
    | .Err error => ok (core.result.Result.Err error, next)

theorem sample_padding {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :
    sample_mask_h1_padding dg self active dependent = samplePadding dg self active dependent := by
  unfold sample_mask_h1_padding samplePadding
  simp only [trace_rows platform, bind_tc_eq, bind_ok,
    padding_from platform dg active dependent 1024 _ _ 0#usize (by simp), sampleThen_match]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, next⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, lift, balance_qm31 platform]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, balanced⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

#print axioms sample_padding
end PTOP.R2L.Material
end
