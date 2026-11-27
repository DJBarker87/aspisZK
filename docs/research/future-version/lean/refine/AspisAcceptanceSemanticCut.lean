import AspisAcceptanceNativeCuts
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
noncomputable section

/-- Extract the actual semantic result and Prepared.new call from the reached
Prefix continuation, preserving the native Verified value. -/
theorem prepare_prefix_success {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (gin gout : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (source : verifier.View × r1_wire.Prefix) (p : verifier.Prepared)
    (h : PackedContinuationAccepts inst pub hash hook gin source p gout) :
    ∃ sem, semanticAfterPrefix inst pub hash source.2 = .ok (.Ok sem) ∧
      verifier.Prepared.new inst sem source.1 hash gin = .ok (.Ok p,gout) := by
  unfold PackedContinuationAccepts preparePackedAfterPrefix at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
      verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok sem =>
    refine ⟨sem,hr,?_⟩
    simpa only [core.result.Result.map_err,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      verifier.candidate.one_tx.Hook.note] using h

/-- Prefix.parse equality turns the cut's semantic producer into the exact
verify_unobserved call from prepare_packed. -/
theorem prefix_semantic_call {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hash : H) (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified H)
    (hp : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2))
    (hs : semanticAfterPrefix inst pub hash source.2 = .ok (.Ok sem)) :
    r1_semantic.verify_unobserved inst pub source.1.semantic hash = .ok (.Ok sem) := by
  rw [verify_unobserved_prefix_factor,hp]
  simpa only [bind_ok] using hs

#print axioms prepare_prefix_success
#print axioms prefix_semantic_call
end
end AspisRefine.Parser
