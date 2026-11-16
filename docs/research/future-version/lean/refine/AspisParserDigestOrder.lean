import AspisParserExpandedValidation

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- The unchanged emitted continuation after Prefix.parse. Its first
transcript operation is public_transcript, before begin and verify_finish. -/
noncomputable def afterPrefix {H : Type} (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (parsed : core.result.Result r1_wire.Prefix r1_wire.Error) :
    Result (core.result.Result (r1_semantic.Verified H) r1_wire.Error) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch parsed
  match cf with
  | core.ops.control_flow.ControlFlow.Continue p =>
    let r1 ←
      aspis_r1_cost_probe.r1_semantic.public_transcript
        digest pub hash p.c1_root
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r2, val1) ←
        aspis_r1_cost_probe.r1_wire.begin digest p val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved
          digest pub p val1 val2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (aspis_r1_cost_probe.r1_semantic.Verified H) (core.convert.FromSame
          aspis_r1_cost_probe.r1_wire.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (aspis_r1_cost_probe.r1_semantic.Verified H) (core.convert.FromSame
        aspis_r1_cost_probe.r1_wire.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (aspis_r1_cost_probe.r1_semantic.Verified H) (core.convert.FromSame
      aspis_r1_cost_probe.r1_wire.Error) residual

/-- An equality of the pinned bind structure: all transcript/digest work is
inside the continuation of Prefix.parse, for every input and digest instance. -/
theorem verify_unobserved_parse_first {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) :
    r1_semantic.verify_unobserved digest pub bytes hash =
      Aeneas.Std.bind (r1_wire.Prefix.parse bytes) (afterPrefix digest pub hash) := by
  rfl

/-- A wire rejection returns before the continuation's first digest call. -/
theorem verify_unobserved_parse_error {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) (e : r1_wire.Error)
    (h : r1_wire.Prefix.parse bytes = .ok (.Err e)) :
    r1_semantic.verify_unobserved digest pub bytes hash = .ok (.Err e) := by
  rw [verify_unobserved_parse_first, h]
  simp [afterPrefix, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-- Acceptance of the semantic verifier requires a successful Prefix.parse.
No transcript or digest contract is used to exclude the wire-error branch. -/
theorem verify_unobserved_success_has_prefix {H : Type}
    (digest : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : H) (verified : r1_semantic.Verified H)
    (h : r1_semantic.verify_unobserved digest pub bytes hash = .ok (.Ok verified)) :
    ∃ p, r1_wire.Prefix.parse bytes = .ok (.Ok p) := by
  rw [verify_unobserved_parse_first,bind_eq_ok_iff] at h
  obtain ⟨parsed,hp,hk⟩ := h
  cases parsed with
  | Ok p => exact ⟨p,hp⟩
  | Err e =>
    simp [afterPrefix,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hk

#print axioms verify_unobserved_success_has_prefix

#print axioms verify_unobserved_parse_first
#print axioms verify_unobserved_parse_error
end AspisRefine.Parser
