import AspisAcceptanceStages
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe
noncomputable section

/-- Literal final stage: claims serialization, lambda, final_rounds,
equality tables, final-message evaluation, weights, query weights and comparison.
Every early return and outer abort is retained. No model FinalCheck is assumed. -/
def finalSumcheckStages
  {H : Type _} (inst : aspis_core.digest.Digest32 H)
  (p : aspis_r1_cost_probe.verifier.Prepared) (final_message : Slice Std.U8)
  (claim : aspis_core.field.wide_exact.WideExact)
  (rhs2 : aspis_core.field.wide_exact.WideExact)
  (geometry : aspis_r1_cost_probe.verifier.QueryGeometry)
  (certificate : Slice Std.U8) (hash : H)
  (hook : aspis_r1_cost_probe.verifier.candidate.one_tx.Hook) :
  Result (core.result.Result Unit aspis_r1_cost_probe.verifier.Error)
  := do
  let t ←
    aspis_r1_cost_probe.transcript.Transcript.resume
      inst hash p.state
  let a ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs2
  let s ← lift (Array.to_slice a)
  let (lambda, t1) ←
    aspis_r1_cost_probe.transcript.Transcript.scalar_k
      inst t
      aspis_r1_cost_probe.verifier.candidate.one_tx.ROW_CLAIMS s
  let we ← aspis_core.field.wide_exact.WideExact.mul_qm31 rhs2 lambda
  let we1 ← aspis_core.field.wide_exact.WideExact.add claim we
  let (r, _) ←
    aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds
      inst t1 certificate we1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (current, r1) := val
    aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
      (aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 1#u8)
    let (eq, digits) ←
      aspis_r1_cost_probe.verifier.candidate.one_tx.equality_tables r1
    aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
      (aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 2#u8)
    let r2 ←
      aspis_r1_cost_probe.verifier.candidate.one_tx.final_message_at
        final_message eq
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
        (aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 3#u8)
      let r3 ←
        aspis_r1_cost_probe.weights.Weights.new p.variant p.semantic_alpha p.z
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice
            aspis_core.field.wide_exact.WideExact)) p.alpha
            { «end» := 2#usize }
        let r4 ←
          aspis_r1_cost_probe.weights.Weights.mle_at val2 s1 p.kappa eq digits
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
            (aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 4#u8)
          let r5 ←
            aspis_r1_cost_probe.verifier.candidate.one_tx.query_weight_mle_pairs
              p geometry r1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            aspis_r1_cost_probe.verifier.candidate.one_tx.Hook.note hook
              (aspis_r1_cost_probe.verifier.Phase.QueryPart 5#usize 5#u8)
            let q ← aspis_core.field.QM31.mul val4 lambda
            let we2 ← aspis_core.field.wide_exact.WideExact.from_qm31 q
            let combined ← aspis_core.field.wide_exact.WideExact.add val3 we2
            let we3 ← aspis_core.field.wide_exact.WideExact.mul val1 combined
            let b ←
              core.cmp.PartialEq.ne.trait_default
                aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
                we3 current
            if b
            then
              .ok (core.result.Result.Err
                aspis_r1_cost_probe.verifier.Error.Relation)
            else .ok (core.result.Result.Ok ())
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame aspis_r1_cost_probe.verifier.Error) residual


/-- Whole-domain final-stage factorisation; no arithmetic helper is reduced. -/
theorem final_sumcheck_stages {H : Type} (inst : aspis_core.digest.Digest32 H)
    (p : verifier.Prepared) (final_message certificate : Slice U8)
    (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : verifier.QueryGeometry) (hash : H)
    (hook : verifier.candidate.one_tx.Hook) :
    verifier.candidate.one_tx.final_sumcheck_checks inst p final_message claim rhs2
      geometry certificate hash hook =
    finalSumcheckStages inst p final_message claim rhs2 geometry certificate hash hook := by
  rfl

#print axioms final_sumcheck_stages
end
end AspisRefine.Parser
