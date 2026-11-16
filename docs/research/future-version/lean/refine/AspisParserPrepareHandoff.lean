import AspisParserPrepareFactor
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- The exact remaining cryptographic continuation after Prefix.parse.
Its result is Verified H, not the parsed Prefix. -/
def semanticAfterPrefix {H : Type} (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (p : r1_wire.Prefix) :
    Result (core.result.Result (r1_semantic.Verified H) r1_wire.Error) := do
  let r1 ←
    aspis_r1_cost_probe.r1_semantic.public_transcript
      inst «public» hash p.c1_root
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, val1) ←
      aspis_r1_cost_probe.r1_wire.begin inst p val
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue val2 =>
      aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved
        inst «public» p val1 val2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (aspis_r1_cost_probe.r1_semantic.Verified H) (core.convert.FromSame
        aspis_r1_cost_probe.r1_wire.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_semantic.Verified H) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual

/-- Exact hand-off at Prefix.parse, with every later failure retained. -/
theorem verify_unobserved_prefix_factor {H : Type}
    (inst : aspis_core.digest.Digest32 H)
    («public» : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) :
    r1_semantic.verify_unobserved inst «public» bytes hash =
      (do
        let r ← r1_wire.Prefix.parse bytes
        match r with
        | .Ok p => semanticAfterPrefix inst «public» hash p
        | .Err e => .ok (.Err e)) := by
  unfold r1_semantic.verify_unobserved
  generalize r1_wire.Prefix.parse bytes = parsed
  apply congrArg (fun k => parsed >>= k)
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,semanticAfterPrefix] <;> rfl

#print axioms verify_unobserved_prefix_factor
end
end AspisRefine.Parser
