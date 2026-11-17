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

/-- The interpreter distributes over source branches without executing them. -/
theorem run_ite {α : Type} (D : aspis_core.digest.Digest32 Unit)
    (p : Prop) [Decidable p] (x y : DigCode α) :
    DigCode.run D (if p then x else y) =
      if p then DigCode.run D x else DigCode.run D y := by split <;> rfl

theorem run_controlFlow {α β γ : Type} (D : aspis_core.digest.Digest32 Unit)
    (c : core.ops.control_flow.ControlFlow α β)
    (f : β → DigCode γ) (g : α → DigCode γ) :
    DigCode.run D (match c with | .Continue x => f x | .Break e => g e) =
      match c with | .Continue x => DigCode.run D (f x) | .Break e => DigCode.run D (g e) := by
  cases c <;> rfl

theorem run_pair {α β γ : Type} (D : aspis_core.digest.Digest32 Unit)
    (p : α × β) (f : α → β → DigCode γ) :
    DigCode.run D (match p with | (a,b) => f a b) =
      match p with | (a,b) => DigCode.run D (f a b) := by cases p; rfl

def semanticValidated
  (self : aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
  (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
  DigCode ((core.result.Result aspis_core.field.QM31
    aspis_r1_cost_probe.r1_wire.Error) ×
    (aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit))
  := do
  let row ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row record)
  if row > 24#u8
  then
    .done (core.result.Result.Err aspis_r1_cost_probe.r1_wire.Error.InvalidRow,
      self)
  else
    let s ← .ofResult (aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed record)
    let (r, self1) ← SemanticTranscript.sample_block_validated self row s
    let cf ← .ofResult (core.result.Result.Insts.CoreOpsTry.branch r)
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let q ← .ofResult (aspis_r1_cost_probe.sampler.qm31_sample val)
      .done (core.result.Result.Ok q, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← .ofResult (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          aspis_core.field.QM31 (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual)
      .done (r1, self1)

theorem semanticValidated_source (D : aspis_core.digest.Digest32 Unit)
    (self : SemanticTranscript.T) (record : aspis_r1_cost_probe.r1_wire.ValidatedRecord) :
    (semanticValidated self record).run D =
      aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated D self record := by
  unfold semanticValidated aspis_r1_cost_probe.r1_wire.SemanticTranscript.semantic_validated
  simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run, run_ite, SemanticTranscript.sample_block_source, bind_tc_eq]
  apply congrArg (Aeneas.Std.bind _)
  funext row
  repeat' first
    | rfl
    | (apply congrArg (Aeneas.Std.bind _); funext x; simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run, run_ite, SemanticTranscript.sample_block_source, bind_tc_eq])
    | (split <;> simp only [Bind.bind, DigCode.run_bind, DigCode.run_ofResult, DigCode.run, run_ite, SemanticTranscript.sample_block_source, bind_tc_eq])

#print axioms run_ite
#print axioms run_controlFlow
#print axioms run_pair
#check @semanticValidated_source
#print axioms semanticValidated_source
end AspisCampaign.SemanticCode
end
