import AspisPreparedValues
import AspisJoinInterface

/-! Root retention through the pinned semantic and prepared constructors. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe

theorem semantic_finish_roots {T : Type} (digest : aspis_core.digest.Digest32 T)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (pref : r1_wire.Prefix) (t : r1_wire.SemanticTranscript T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges) (sem : r1_semantic.Verified T)
    (h : r1_semantic.verify_finish_unobserved digest pub pref t challenges = .ok (.Ok sem)) :
    ∃ payload root,
      r1_wire.Prefix.payload pref 2#u8 = .ok (.Ok payload) ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root) ∧
      sem.roots = Array.make 2#usize [pref.c1_root,root] := by
  unfold r1_semantic.verify_finish_unobserved at h
  repeat' first
    | (rw [Parser.bind_eq_ok_iff] at h; obtain ⟨v,hv,h⟩ := h)
    | (simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.result.Result.map_err,core.result.Result.unwrap,core.convert.FromSame,
        bind_tc_eq,uncurry,
        bind_ok,reduceCtorEq,Result.ok.injEq] at h)
    | (dsimp only at h)
    | split at h
  all_goals
    first
    | contradiction
    | (rename_i payloadResult payloadEq flow payload branchEq arrayResult arrayEq
       cases payloadResult with
       | Err e => simp only [Result.ok.injEq,reduceCtorEq] at branchEq
       | Ok payload' =>
         have ep : payload' = payload := by
           simpa only [Result.ok.injEq,core.ops.control_flow.ControlFlow.Continue.injEq] using branchEq
         subst payload'
         cases arrayResult with
         | Err e => simp at hv
         | Ok root =>
           have er : root = v := by simpa only [Result.ok.injEq] using hv
           subst root
           cases h
           exact ⟨payload,v,payloadEq,arrayEq,rfl⟩)

/-- The outer semantic call reaches the same successful finish operation;
parsing/public/begin failures cannot yield the supplied Verified value. -/
theorem semantic_call_roots {T : Type} (digest : aspis_core.digest.Digest32 T)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (bytes : Slice U8) (hash : T) (pref : r1_wire.Prefix) (sem : r1_semantic.Verified T)
    (hp : r1_wire.Prefix.parse bytes = .ok (.Ok pref))
    (h : r1_semantic.verify_unobserved digest pub bytes hash = .ok (.Ok sem)) :
    ∃ payload root,
      r1_wire.Prefix.payload pref 2#u8 = .ok (.Ok payload) ∧
      core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root) ∧
      sem.roots = Array.make 2#usize [pref.c1_root,root] := by
  rw [Parser.verify_unobserved_prefix_factor,hp] at h
  simp only [bind_ok] at h
  unfold Parser.semanticAfterPrefix at h
  rw [Parser.bind_eq_ok_iff] at h
  obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok t =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    rw [Parser.bind_eq_ok_iff] at h
    obtain ⟨⟨r,t1⟩,hb,h⟩ := h
    simp only [uncurry] at h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok challenges =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      exact semantic_finish_roots digest pub pref t1 challenges sem h

/-- Prepared.new retains the semantic verifier's root array exactly, on both
fold-count branches and every successful arithmetic continuation. -/
theorem prepared_new_roots {T : Type} (digest : aspis_core.digest.Digest32 T)
    (sem : r1_semantic.Verified T) (v : verifier.View) (hash : T)
    (gin gout : Array aspis_core.field.wide_exact.WideExact 29#usize)
    (p : verifier.Prepared)
    (h : verifier.Prepared.new digest sem v hash gin = .ok (.Ok p,gout)) :
    p.roots = sem.roots := by
  rw [Relation.prepared_new_split,Parser.bind_eq_ok_iff] at h
  obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err e => simp at h
  | Ok s =>
    unfold Relation.preparedFinish at h
    rw [Parser.bind_eq_ok_iff] at h
    obtain ⟨g,hg,h⟩ := h
    rw [Parser.bind_eq_ok_iff] at h
    obtain ⟨r,hr,h⟩ := h
    cases r with
    | Err e => simp at h
    | Ok claim =>
      have he := Result.ok_injective h
      have hp := core.result.Result.Ok.inj (Prod.mk.inj he).1
      subst p
      rfl

#print axioms semantic_call_roots
#print axioms semantic_finish_roots
#print axioms prepared_new_roots
end AspisRefine.Merkle
end
