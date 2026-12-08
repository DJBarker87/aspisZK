import R2LMaterialKeep

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Complete generic layout builder in finite sampler form. Reservation is
first, so every later Rust error retains its updated nonce store. Active-row
expectation, digest/library failures and all allocation outcomes remain. -/
def buildMaterial {H S : Type} (dg : aspis_core.digest.Digest32 H)
    (ns : StateOnlyMaskNonceStore S) (hash : H) (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Aeneas.Std.Array U8 32#usize) (store : S)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Aeneas.Std.Array Bool 1024#usize) :
    Result ((core.result.Result StateOnlyMaskMaterial StateOnlyMaskBuildError) × S) := do
  let (reserved, stored) ← ns.reserve store context.statement_digest context.mask_nonce
  if reserved then do
    let seed ← derive_state_only_mask_seed_from_entropy_ref dg hash binding context entropy
    tryKept seed stored fun bytes => do
      let expander ← SeedExpander.new dg hash bytes
      let dependent ← materialFirst active
      sampleKept (sampleCells dg expander (Slice.len cells)) stored fun c1 s1 =>
      sampleKept (sampleColumns dg s1 active dependent) stored fun columns s2 =>
      sampleKept (sampleG dg s2 active dependent) stored fun g s3 =>
      sampleKept (samplePadding dg s3 active dependent) stored fun padding _ =>
        ok (.Ok ({c1 := c1, mask_only_c1 := columns, g := g, h1_padding := padding, mask_nonce := context.mask_nonce} : StateOnlyMaskMaterial), stored)
  else ok (.Err .ReusedMaskNonce, stored)

/-- Exact emitted generic material builder; only the source row-count platform
premise is needed. This specializes directly to CoreHarness digest/nonceStore. -/
theorem build_material {H S : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (ns : StateOnlyMaskNonceStore S) (hash : H)
    (binding : Aeneas.Std.Array U8 32#usize)
    (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Aeneas.Std.Array U8 32#usize) (store : S)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Aeneas.Std.Array Bool 1024#usize) :
    build_mask_material_for_layout dg ns hash binding context entropy store cells active =
      buildMaterial dg ns hash binding context entropy store cells active := by
  unfold build_mask_material_for_layout buildMaterial
  simp only [sample_cells, sample_columns platform, sample_g platform,
    sample_padding platform, material_first platform, tryKept_match, sampleKept_match, bind_tc_eq]
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨reserved, stored⟩
  simp only [uncurry_apply_pair]
  cases reserved <;> simp only [Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext seedResult
  cases seedResult <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext expander
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext dependent
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, s1⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, s2⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, s3⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip
  apply congrArg (fun k => Aeneas.Std.bind _ k)
  funext pair
  rcases pair with ⟨r, s4⟩
  simp only [uncurry_apply_pair]
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  all_goals first | rfl | skip

#print axioms build_material
end PTOP.R2L.Material
end
