import E2EHarvestRichGeometryFork
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

def finalFork (H K : Oracle) (pub : Join.Public) (proof : Slice U8)
    (p : verifier.Prepared) (g : PrepareWeights) (geometry : verifier.QueryGeometry) : Prop :=
  ∃ openings sums v a0 claim0 a1 claim1 certificate,
    (∃ i j, compact.OFF_OPENINGS = .ok i ∧ compact.OFF_NODES = .ok j ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proof { start := i, «end» := j } = .ok openings) ∧
    verifier.candidate.one_tx.fold_sums openings p.queries p.rho p.alpha g geometry .NONE = .ok (.Ok sums) ∧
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

    let checks := fun L : Oracle => verifier.candidate.one_tx.final_sumcheck_checks
      (dig L) p v.final_message claim1 sums.rhs2 geometry certificate () .NONE
    checks H ≠ checks K ∨
      (checks H = .ok (.Ok ()) ∧ checks K = .ok (.Ok ()) ∧
        joinMerkle (dig H) pub proof () .NONE p ≠ joinMerkle (dig K) pub proof () .NONE p)

theorem final_fork (H K : Oracle) (pub : Join.Public) (proof : Slice U8)
    (p : verifier.Prepared) (g : PrepareWeights) (geometry : verifier.QueryGeometry)
    (ne : joinFolds (dig H) pub proof () .NONE g p geometry ≠
      joinFolds (dig K) pub proof () .NONE g p geometry) : finalFork H K pub proof p g geometry := by
  unfold joinFolds at ne
  obtain ⟨i,hi,ne⟩ := fork_bind ne
  obtain ⟨j,hj,ne⟩ := fork_bind ne
  obtain ⟨op,hop,ne⟩ := fork_bind ne
  obtain ⟨result,hfold,ne⟩ := fork_bind ne
  cases result with
  | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
  | Ok sums =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,joinFoldTest] at ne
    obtain ⟨b,hb,ne⟩ := fork_bind ne
    cases b with
    | true => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ne
      obtain ⟨view,hv,ne⟩ := fork_bind ne
      cases view with
      | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
      | Ok v =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,joinRelation0] at ne
        obtain ⟨a0,ha0,ne⟩ := fork_bind ne
        obtain ⟨r0,h0,ne⟩ := fork_bind ne
        cases r0 with
        | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
        | Ok c0 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,joinRelation1] at ne
          obtain ⟨a1,ha1,ne⟩ := fork_bind ne
          obtain ⟨r1,h1,ne⟩ := fork_bind ne
          cases r1 with
          | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
          | Ok c1 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,joinFinal,
              verifier.candidate.one_tx.Hook.note] at ne
            obtain ⟨off,hoff,ne⟩ := fork_bind ne
            obtain ⟨cert,hcert,ne⟩ := fork_bind ne
            refine ⟨op,sums,v,a0,c0,a1,c1,cert,⟨i,j,hi,hj,hop⟩,hfold,hb,hv,ha0,h0,ha1,h1,
              ⟨off,hoff,hcert⟩,?_⟩
            intro checks
            by_cases eq : checks H = checks K
            · unfold checks at eq
              rw [eq] at ne
              obtain ⟨r,hr,ne⟩ := fork_bind ne
              cases r with
              | Err _ => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false,ite_true] at ne
              | Ok u =>
                cases u
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ne
                exact .inr ⟨eq.trans hr,hr,ne⟩
            · exact .inl eq

#print axioms final_fork

end AspisE2E.PortH.G1.Labelled
