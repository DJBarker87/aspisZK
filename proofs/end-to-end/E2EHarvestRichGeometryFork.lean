import E2EHarvestRichSharedSemantic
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

theorem fork_bind {A B : Type} {r : Result A} {f g : A → Result B}
    (ne : Aeneas.Std.bind r f ≠ Aeneas.Std.bind r g) :
    ∃ x, r = .ok x ∧ f x ≠ g x := by
  rcases AspisE2E.PoolCostF.result_trichotomy r with ⟨x,h⟩ | ⟨e,h⟩ | h
  · rw [h,bind_ok,bind_ok] at ne
    exact ⟨x,h,ne⟩
  · rw [h,bind_fail,bind_fail] at ne
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false] at ne
  · rw [h,bind_div,bind_div] at ne
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false] at ne

abbrev zeroWeights : PrepareWeights := Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO

theorem geometry_fork (H K : Oracle) (pub : Join.Public) (proof : Slice U8)
    (admit : PackedCallerAdmitted proof)
    (same : ∀ hook scratch, verifier.candidate.one_tx.prepare_packed (dig K) pub proof () hook scratch =
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook scratch)
    (ne : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () ≠
      verifier.candidate.one_tx.verify_unobserved (dig K) pub proof ()) :
    ∃ p g geo,
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE zeroWeights = .ok (.Ok p,g) ∧
      verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geo) ∧
      joinFolds (dig H) pub proof () .NONE g p geo ≠ joinFolds (dig K) pub proof () .NONE g p geo := by
  simp only [verifier.candidate.one_tx.verify_unobserved,verify_hooked_stages,verifyHookedStages,
    joinScan,joinPrepare,admit.1,admit.2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    verifier.candidate.one_tx.Hook.note,same] at ne
  obtain ⟨⟨r,g⟩,hp,ne⟩ := fork_bind ne
  cases r with
  | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false] at ne
  | Ok p =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,joinGeometry,
      verifier.candidate.one_tx.Hook.note,bind_tc_eq] at ne
    obtain ⟨result,hg,ne⟩ := fork_bind ne
    cases result with
    | Err e => simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_eq,ne_eq,not_true_eq_false] at ne
    | Ok geo =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at ne
      exact ⟨p,g,geo,hp,hg,ne⟩

#print axioms geometry_fork

end AspisE2E.PortH.G1.Labelled
