import E2EHarvestRichFinishEquation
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


theorem late_admitted (H : Oracle) (c : EntryContext) (s : Statement)
    (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s,pub,proof))) (late : earlyFeedback c = none) :
    PackedCallerAdmitted proof := by
  have go : earlyVerifierStop proof = none := by
    cases h : earlyVerifierStop proof with
    | none => rfl
    | some raw =>
      have impossible := earlyFeedback_of_stopped H c s pub proof input raw h
      rw [late] at impossible
      cases impossible
  unfold earlyVerifierStop at go
  rcases AspisE2E.PoolCostF.result_trichotomy
    (verifier.candidate.one_tx.parse_packed_shape proof) with ⟨result, shape⟩ | ⟨_, fail⟩ | div
  · cases result with
    | Err _ => simp only [shape, Result.match.ok, Option.some_ne_none] at go
    | Ok unit =>
      cases unit
      simp only [shape, Result.match.ok] at go
      rcases AspisE2E.PoolCostF.result_trichotomy
        (verifier.candidate.canonical_scan proof) with ⟨result, scan⟩ | ⟨_, fail⟩ | div
      · cases result with
        | Err _ => simp only [scan, Result.match.ok, Option.some_ne_none] at go
        | Ok unit => cases unit; exact ⟨shape,scan⟩
      · simp only [fail, Result.match.fail, Option.some_ne_none] at go
      · simp only [div, Result.match.div, Option.some_ne_none] at go
  · simp only [fail, Result.match.fail, Option.some_ne_none] at go
  · simp only [div, Result.match.div, Option.some_ne_none] at go

/-- Every returned semantic error uses the same outer error tag, even
when the precise inner failures differ. The logger need not return. -/
theorem semantic_rejection (H : Oracle) (pub : Join.Public) (proof : Slice U8)
    (admit : PackedCallerAdmitted proof) (v : verifier.View)
    (cut : ∀ (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
        preparePackedView (dig H) pub () hook g v)
    (rejected : ∃ err, r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Err err)) :
    verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () = .ok (.Err verifier.Error.Semantic) := by
  obtain ⟨err,run⟩ := rejected
  unfold verifier.candidate.one_tx.verify_unobserved verifier.candidate.one_tx.verify_hooked
  simp only [admit.1, admit.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    verifier.candidate.one_tx.Hook.note]
  rw [cut]
  unfold preparePackedView
  simp only [run, uncurry, bind_tc_eq, bind_ok, core.result.Result.map_err,
    verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

#print axioms late_admitted
#print axioms semantic_rejection
end AspisE2E.PortH.G1.Labelled
