import AspisCampaignReachedSemantic
import AspisDigPreparedCausalState

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

abbrev OpeningOut := aspis_core.field.wide_exact.WideExact ×
  aspis_core.field.wide_exact.WideExact × aspis_core.field.wide_exact.WideExact ×
  aspis_core.field.wide_exact.WideExact × Transcript.T

def openingPrefix (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View) : Result OpeningOut := do
  let a ← r1_wire.SemanticTranscript.impl.state inst sem.transcript
  let t ← transcript.Transcript.new inst () a v.variant
  let (gamma,t1) ← transcript.Transcript.scalar inst t 27#u8 v.y1 true
  let a1 ← aspis_core.field.wide_exact.WideExact.to_le_bytes v.inactive
  let s ← lift (Array.to_slice a1)
  let (kappa,t2) ← transcript.Transcript.scalar inst t1 28#u8 s false
  let (alpha0,t3) ← transcript.Transcript.scalar inst t2 29#u8 v.round0 false
  let (alpha1,t4) ← verifier.second_alpha inst t3 v
  .ok (gamma,kappa,alpha0,alpha1,t4)

/-- Exact source continuation beginning with query/rho, deliberately uninterpreted here. -/
def afterOpening (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (o : OpeningOut) : Result PrepareOut := do
  let (gamma,kappa,alpha0,we,t4) := o
  let i ← aspis_r1_cost_probe.transport.Variant.folds v.variant
  if i = 2#usize
  then
    let (r, t5) ← transcript.Transcript.queries inst t4 31#u8 v.final_message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← lift (Std.U8.wrapping_add 31#u8 1#u8)
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (rho, t6) ← transcript.Transcript.scalar_k inst t5 i1 s1
      let g1 ← aspis_r1_cost_probe.weights.powers 29#usize gamma
      let r1 ← aspis_r1_cost_probe.verifier.prepared_claim inst sem v.y1 v.inactive g1 kappa
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        .ok (core.result.Result.Ok { variant := v.variant, roots := sem.roots, gamma, kappa, alpha := (Array.make 2#usize [ alpha0, we ]), rho, queries := val, semantic_alpha := sem.alpha, z := sem.z, claim := val1, state := t6.state }, g1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
        .ok (r2, g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
      .ok (r1, g)
  else
    let (r, t5) ← transcript.Transcript.queries inst t4 30#u8 v.final_message
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← lift (Std.U8.wrapping_add 30#u8 1#u8)
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let (rho, t6) ← transcript.Transcript.scalar_k inst t5 i1 s1
      let g1 ← aspis_r1_cost_probe.weights.powers 29#usize gamma
      let r1 ← aspis_r1_cost_probe.verifier.prepared_claim inst sem v.y1 v.inactive g1 kappa
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        .ok (core.result.Result.Ok { variant := v.variant, roots := sem.roots, gamma, kappa, alpha := (Array.make 2#usize [ alpha0, we ]), rho, queries := val, semantic_alpha := sem.alpha, z := sem.z, claim := val1, state := t6.state }, g1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
        .ok (r2, g1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual aspis_r1_cost_probe.verifier.Prepared (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual
      .ok (r1, g)

/-- Every Prepared outcome factors at the end of the four opening scalars.
This equality retains the actual query/rho continuation without covering it. -/
theorem prepared_opening_cut (inst : aspis_core.digest.Digest32 Unit)
    (sem : r1_semantic.Verified Unit) (v : verifier.View)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) :
    verifier.Prepared.new inst sem v () g =
      (openingPrefix inst sem v >>= afterOpening inst sem v g) := by
  unfold verifier.Prepared.new openingPrefix afterOpening
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.bind_assoc,uncurry]
  apply congrArg (Aeneas.Std.bind _)
  funext a
  apply congrArg (Aeneas.Std.bind _)
  funext t
  apply congrArg (Aeneas.Std.bind _)
  funext pair2
  rcases pair2 with ⟨gamma,t1⟩
  apply congrArg (Aeneas.Std.bind _)
  funext a1
  apply congrArg (Aeneas.Std.bind _)
  funext s
  apply congrArg (Aeneas.Std.bind _)
  funext pair5
  rcases pair5 with ⟨kappa,t2⟩
  apply congrArg (Aeneas.Std.bind _)
  funext pair6
  rcases pair6 with ⟨alpha0,t3⟩
  apply congrArg (Aeneas.Std.bind _)
  funext pair7
  rcases pair7 with ⟨alpha1,t4⟩
  rfl

#print axioms prepared_opening_cut
end AspisCampaign.SemanticCode
end
