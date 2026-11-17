import AspisCampaignSemanticValidated

/-! Exact all-outcome source reification. Pure source operations remain literal
Result computations; digest sites reuse the pinned transcript reification. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind

def circleValidated
  (self : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
  (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
  DigCode ((core.result.Result aspis_core.circle.SecureCirclePoint
    aspis_r1_cost_probe.r1_wire.Error) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
  := do
  let row ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row record)
  match row with
  | 25#uscalar =>
    let s ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed record)
    let (r, self1) ← SemanticTranscript.sample_block_validated self row s
    let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let scp ← .ofResult (aspis_r1_cost_probe.sampler.circle_sample val
          aspis_core.r0_transcript.CircleRow.First)
      .done (core.result.Result.Ok scp, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.circle.SecureCirclePoint (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r1, self1)
  | 26#uscalar =>
    let s ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed record)
    let (r, self1) ← SemanticTranscript.sample_block_validated self row s
    let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let scp ← .ofResult (aspis_r1_cost_probe.sampler.circle_sample val
          aspis_core.r0_transcript.CircleRow.Second)
      .done (core.result.Result.Ok scp, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.circle.SecureCirclePoint (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r1, self1)
  | _ =>
    .done (core.result.Result.Err aspis_r1_cost_probe.r1_wire.Error.InvalidRow,
      self)

theorem circleValidated_source (D : aspis_core.digest.Digest32 Unit)
    (self : SemanticTranscript.T) (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
    (circleValidated self record).run D =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated D self record := by
  simp only [circleValidated, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
    aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,
    aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed,
    Bind.bind, DigCode.run_bind, DigCode.run_ofResult, bind_ok, bind_tc_eq, uncurry]
  split <;> simp_all only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
    SemanticTranscript.sample_block_source, bind_ok, DigCode.run, uncurry]
  all_goals first | rfl | {
    apply congrArg (Aeneas.Std.bind _)
    funext p
    rcases p with ⟨r,t⟩
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
      Bind.bind, DigCode.run_bind, DigCode.run_ofResult, bind_ok, bind_tc_eq,
      DigCode.run, uncurry] }

#check @circleValidated_source
#print axioms circleValidated_source
end AspisCampaign.SemanticCode
end
