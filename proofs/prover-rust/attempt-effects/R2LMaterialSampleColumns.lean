import R2LMaterialSampleColumn

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Ten columns are sampled in source order, stopping at the first Rust error
and preserving that sampler state. No allocation or returningness law is used. -/
def sampleColumns {H : Type} (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :=
  sampleThen (sampleColumn dg self active dependent) fun v0 st1 =>
  sampleThen (sampleColumn dg st1 active dependent) fun v1 st2 =>
  sampleThen (sampleColumn dg st2 active dependent) fun v2 st3 =>
  sampleThen (sampleColumn dg st3 active dependent) fun v3 st4 =>
  sampleThen (sampleColumn dg st4 active dependent) fun v4 st5 =>
  sampleThen (sampleColumn dg st5 active dependent) fun v5 st6 =>
  sampleThen (sampleColumn dg st6 active dependent) fun v6 st7 =>
  sampleThen (sampleColumn dg st7 active dependent) fun v7 st8 =>
  sampleThen (sampleColumn dg st8 active dependent) fun v8 st9 =>
  sampleThen (sampleColumn dg st9 active dependent) fun v9 st10 =>
  ok (core.result.Result.Ok (Aeneas.Std.Array.make 10#usize [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]), st10)

theorem sample_columns {H : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (self : SeedExpander H)
    (active : Aeneas.Std.Array Bool 1024#usize) (dependent : Usize) :
    sample_mask_columns dg self active dependent = sampleColumns dg self active dependent := by
  unfold sample_mask_columns sampleColumns
  simp only [sample_column platform, sampleThen_match, bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg self active dependent) k)
  funext pair
  rcases pair with ⟨r, st1⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st1 active dependent) k)
  funext pair
  rcases pair with ⟨r, st2⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st2 active dependent) k)
  funext pair
  rcases pair with ⟨r, st3⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st3 active dependent) k)
  funext pair
  rcases pair with ⟨r, st4⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st4 active dependent) k)
  funext pair
  rcases pair with ⟨r, st5⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st5 active dependent) k)
  funext pair
  rcases pair with ⟨r, st6⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st6 active dependent) k)
  funext pair
  rcases pair with ⟨r, st7⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st7 active dependent) k)
  funext pair
  rcases pair with ⟨r, st8⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st8 active dependent) k)
  funext pair
  rcases pair with ⟨r, st9⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind (sampleColumn dg st9 active dependent) k)
  funext pair
  rcases pair with ⟨r, st10⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, uncurry_apply_pair]
  all_goals first | rfl | skip

#print axioms sample_columns
end PTOP.R2L.Material
end
