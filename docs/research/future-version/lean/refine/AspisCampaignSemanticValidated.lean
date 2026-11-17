import AspisDigSamplingSource
import AspisDigSemantic

/-! Exact all-outcome source reification. Pure source operations remain literal
Result computations; digest sites reuse the pinned transcript reification. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
local instance : Monad DigCode where
  pure := .done
  bind := DigCode.bind
local instance {α : Type} : Coe (Result α) (DigCode α) := ⟨DigCode.ofResult⟩

def semanticValidated
  (self : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
  (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
  DigCode ((core.result.Result aspis_core.field.QM31
    aspis_r1_cost_probe.r1_wire.Error) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
  := do
  let row ← aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row record
  if row > 24#u8
  then
    ok (core.result.Result.Err aspis_r1_cost_probe.r1_wire.Error.InvalidRow,
      self)
  else
    let s ← aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed record
    let (r, self1) ←
      SemanticTranscript.sample_block_validated self row s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let q ← aspis_r1_cost_probe.sampler.qm31_sample val
      ok (core.result.Result.Ok q, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.field.QM31 (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual
      ok (r1, self1)

theorem semanticValidated_source (D : aspis_core.digest.Digest32 Unit)
    (self : SemanticTranscript.T) (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
    (semanticValidated self record).run D =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated D self record := by
  simp only [semanticValidated, Bind.bind, DigCode.run_bind, DigCode.run_ofResult,
    SemanticTranscript.sample_block_source,
    aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated]

#check @semanticValidated_source
#print axioms semanticValidated_source
end AspisCampaign.SemanticCode
end
