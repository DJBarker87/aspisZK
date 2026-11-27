import AspisAcceptanceParserCut
import AspisAcceptanceFinalStages

/-! Successful native calls reached after the parser cut. No model facts. -/
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
noncomputable section

/-- The actual arguments and returned values at every remaining source cut. -/
def NativeTail {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (p : verifier.Prepared) : Prop :=
  ∃ geometry openings sums v a0 claim0 a1 claim1 certificate,
    verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geometry) ∧
    (∃ i j, compact.OFF_OPENINGS = .ok i ∧ compact.OFF_NODES = .ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proof { start := i, «end» := j } = .ok openings) ∧
    verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g geometry hook = .ok (.Ok sums) ∧
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact sums.lhs1 sums.rhs1 = .ok false ∧
    verifier.candidate.one_tx.relation_view proof = .ok (.Ok v) ∧
    Array.index_usize p.alpha 0#usize = .ok a0 ∧
    verifier.finish_relation_round v.round0 a0 p.claim 0#usize = .ok (.Ok claim0) ∧
    Array.index_usize p.alpha 1#usize = .ok a1 ∧
    verifier.finish_relation_round v.round1 a1 claim0 1#usize = .ok (.Ok claim1) ∧
    (∃ i, verifier.candidate.one_tx.format.OFF_CERTIFICATE = .ok i ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        proof { start := i } = .ok certificate) ∧
    verifier.candidate.one_tx.final_sumcheck_checks inst p v.final_message claim1 sums.rhs2
      geometry certificate hash hook = .ok (.Ok ()) ∧
    joinMerkle inst pub proof hash hook p = .ok (.Ok ())

/-- Success of the exact factored continuation supplies its reached calls.
All Err and outer abort branches are eliminated by the success antecedent. -/
theorem native_tail_of_success {H : Type} (inst : aspis_core.digest.Digest32 H)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (proof : Slice U8) (hash : H) (hook : verifier.candidate.one_tx.Hook)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (p : verifier.Prepared)
    (h : joinGeometry inst pub proof hash hook g p = .ok (.Ok ())) :
    NativeTail inst pub proof hash hook g p := by
  unfold joinGeometry at h
  simp only [verifier.candidate.one_tx.Hook.note, bind_ok] at h
  rw [bind_eq_ok_iff] at h
  obtain ⟨rg,hg,h⟩ := h
  cases rg with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok geometry =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    unfold joinFolds at h
    rw [bind_eq_ok_iff] at h
    obtain ⟨i,hi,h⟩ := h
    rw [bind_eq_ok_iff] at h
    obtain ⟨j,hj,h⟩ := h
    rw [bind_eq_ok_iff] at h
    obtain ⟨openings,ho,h⟩ := h
    rw [bind_eq_ok_iff] at h
    obtain ⟨rs,hs,h⟩ := h
    cases rs with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok sums =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      unfold joinFoldTest at h
      rw [bind_eq_ok_iff] at h
      obtain ⟨b,hb,h⟩ := h
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [bind_eq_ok_iff] at h
        obtain ⟨rv,hv,h⟩ := h
        cases rv with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          unfold joinRelation0 at h
          rw [bind_eq_ok_iff] at h
          obtain ⟨a0,ha0,h⟩ := h
          rw [bind_eq_ok_iff] at h
          obtain ⟨rc0,hc0,h⟩ := h
          cases rc0 with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok claim0 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            unfold joinRelation1 at h
            rw [bind_eq_ok_iff] at h
            obtain ⟨a1,ha1,h⟩ := h
            rw [bind_eq_ok_iff] at h
            obtain ⟨rc1,hc1,h⟩ := h
            cases rc1 with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
            | Ok claim1 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              unfold joinFinal at h
              simp only [verifier.candidate.one_tx.Hook.note, bind_ok] at h
              rw [bind_eq_ok_iff] at h
              obtain ⟨off,hoff,h⟩ := h
              rw [bind_eq_ok_iff] at h
              obtain ⟨cert,hcert,h⟩ := h
              rw [bind_eq_ok_iff] at h
              obtain ⟨rf,hf,h⟩ := h
              cases rf with
              | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
              | Ok u =>
                cases u
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
                refine ⟨geometry,openings,sums,v,a0,claim0,a1,claim1,cert,
                  hg,?_,hs,hb,hv,ha0,hc0,ha1,hc1,?_,hf,h⟩
                · exact ⟨i,j,hi,hj,ho⟩
                · exact ⟨off,hoff,hcert⟩

#print axioms native_tail_of_success
end
end AspisRefine.Parser
