import E2EPortHG1MorningLabelledPreciseGap
import E2EHarvestRichStrictFrames
import E2EPortHG1MorningPreDigest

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

private abbrev scratch :=
  aspis_core.r0.heap.filled core.marker.CopyU8 14759#usize 0#u8

private theorem early_continue (proof : Slice U8) (noneEarly : earlyVerifierStop proof = none) :
    PackedCallerAdmitted proof ∧ ∃ bytes, scratch = .ok (.Ok bytes) := by
  unfold earlyVerifierStop at noneEarly
  rcases AspisE2E.PoolCostF.result_trichotomy
    (verifier.candidate.one_tx.parse_packed_shape proof) with ⟨result, shape⟩ | ⟨_, fail⟩ | div
  · cases result with
    | Err _ => simp only [shape, Result.match.ok, Option.some_ne_none] at noneEarly
    | Ok unit =>
      cases unit
      simp only [shape, Result.match.ok] at noneEarly
      rcases AspisE2E.PoolCostF.result_trichotomy
        (verifier.candidate.canonical_scan proof) with ⟨result, scan⟩ | ⟨_, fail⟩ | div
      · cases result with
        | Err _ => simp only [scan, Result.match.ok, Option.some_ne_none] at noneEarly
        | Ok unit =>
          cases unit
          simp only [scan, Result.match.ok] at noneEarly
          rcases AspisE2E.PoolCostF.result_trichotomy scratch with ⟨result, allocated⟩ | ⟨_, fail⟩ | div
          · cases result with
            | Err _ => simp only [allocated, Result.match.ok, Option.some_ne_none] at noneEarly
            | Ok bytes => exact ⟨⟨shape, scan⟩, bytes, allocated⟩
          · simp only [fail, Result.match.fail, Option.some_ne_none] at noneEarly
          · simp only [div, Result.match.div, Option.some_ne_none] at noneEarly
      · simp only [fail, Result.match.fail, Option.some_ne_none] at noneEarly
      · simp only [div, Result.match.div, Option.some_ne_none] at noneEarly
  · simp only [fail, Result.match.fail, Option.some_ne_none] at noneEarly
  · simp only [div, Result.match.div, Option.some_ne_none] at noneEarly

private theorem actualView_preDigest_constant (pub : Join.Public) (proof : Slice U8)
    (admit : PackedCallerAdmitted proof) (view : verifier.View)
    (cut : ∀ (H : Oracle) (pub : Join.Public) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
        preparePackedView (dig H) pub () hook g view)
    (status : Result Unit) (stopped : preDigestStop pub view = some status) (H : Oracle) :
    verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
      Aeneas.Std.bind status (fun _ => .ok (.Err verifier.Error.Semantic)) := by
  unfold verifier.candidate.one_tx.verify_unobserved verifier.candidate.one_tx.verify_hooked
  simp only [admit.1, admit.2, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    verifier.candidate.one_tx.Hook.note]
  rw [cut H pub _ _, preparePackedView_preDigestStop H pub view _ _ status stopped]
  rcases AspisE2E.PoolCostF.result_trichotomy status with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · simp only [Aeneas.Std.uncurry, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · simp only [bind_fail]
  · simp only [bind_div]

private theorem equal_raw_feedback (H K : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (same : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
      verifier.candidate.one_tx.verify_unobserved (dig K) pub proof ()) :
    translatedFeedback H c = translatedFeedback K c := by
  simp only [translatedFeedback, observed, entry_afterInputs, input, afterInputs, captureFinish,
    finish_control, bind_ok, same]

/-- A real negative symbol fork reaches the concrete source View from
scratch expansion, and its actual parser/serializer prefix continues.
The proof uses the View itself from the emitted prepare equation. -/
theorem negative_fork_passes_actual_preDigest
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (negative : rustVerdict H c = false)
    (noneEarly : earlyFeedback c = none)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false) :
    ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8) (view : verifier.View),
      callerInputs c = .ok (.Ok (s, pub, proof)) ∧
      view.semantic.val.length = 13831 ∧ preDigestStop pub view = none ∧
      (∀ p, r1_wire.Prefix.parse view.semantic = .ok (.Ok p) → packedParsePath proof (view,p)) ∧
      ∀ (H : Oracle) (pub : Join.Public) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
        verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
          preparePackedView (dig H) pub () hook g view := by
  obtain ⟨⟨⟨s, pub, proof⟩, input⟩, _⟩ :=
    negative_gap_requires_outer_stop D d ContractAny H c log negative gap
  have noEarlyStop : earlyVerifierStop proof = none := by
    cases selected : earlyVerifierStop proof with
    | none => rfl
    | some raw =>
      have stopped := earlyFeedback_of_stopped H c s pub proof input raw selected
      rw [noneEarly] at stopped
      cases stopped
  obtain ⟨admit, scratchBytes, allocated⟩ := early_continue proof noEarlyStop
  obtain ⟨view, length, path, buffer⟩ := scratch_with_parse proof admit scratchBytes allocated
  have cut : ∀ (H : Oracle) (pub : Join.Public) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
      verifier.candidate.one_tx.prepare_packed (dig H) pub proof () hook g =
        preparePackedView (dig H) pub () hook g view := by
    intro G other hook g
    unfold scratch at allocated
    rw [prepare_packed_stages, allocated]
    simpa only [bind_ok] using buffer g (preparePackedView (dig G) other () hook g)
  refine ⟨s, pub, proof, view, input, length, ?_, path, cut⟩
  cases early : preDigestStop pub view with
  | none => rfl
  | some stopped =>
    let K : Oracle := OracleProgramReplay.oracleOf log
    have h := actualView_preDigest_constant pub proof admit view cut stopped early H
    have k := actualView_preDigest_constant pub proof admit view cut stopped early K
    have same := equal_raw_feedback H K c s pub proof input (h.trans k.symm)
    have bit : decide (encodeFeedback (translatedFeedback H c) = 1) = false := by
      simpa only [(sourceFeedbackProgram_exact H c).1, negative] using
        sourceFeedbackProgram_verdict D d ContractAny H c
    exact False.elim (gap (by simp only [sourceLabel, Bool.false_eq_true, ite_false,
      (replayFeedbackProgram_exact K c).1, ← same, ite_eq_right (of_decide_eq_false bit), K]))

private abbrev publicLen (bytes : alloc.vec.Vec U8) :=
  core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len (alloc.vec.Vec.deref bytes))

/-- Convert the exact pre-digest classifier's continuing branch to
successful emitted operations, and obtain the actual transcript
initialization for every oracle on those same inputs. -/
theorem preDigest_none_initializes_transcript (pub : Join.Public) (view : verifier.View)
    (passed : preDigestStop pub view = none) :
    ∃ parsed bytes size,
      r1_wire.Prefix.parse view.semantic = .ok (.Ok parsed) ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub = .ok (.Ok bytes) ∧
      publicLen bytes = .ok (.Ok size) ∧
      ∀ H : Oracle, ∃ transcript, r1_semantic.public_transcript (dig H) pub () parsed.c1_root =
        .ok (.Ok transcript) := by
  unfold preDigestStop at passed
  rcases AspisE2E.PoolCostF.result_trichotomy (r1_wire.Prefix.parse view.semantic) with
    ⟨result, prefixRun⟩ | ⟨_, fail⟩ | div
  · cases result with
    | Err _ => simp only [prefixRun, Result.match.ok, Option.some_ne_none] at passed
    | Ok parsed =>
      simp only [prefixRun, Result.match.ok] at passed
      rcases AspisE2E.PoolCostF.result_trichotomy
        (aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub) with
        ⟨result, serialize⟩ | ⟨_, fail⟩ | div
      · cases result with
        | Err _ => simp only [serialize, Result.match.ok, Option.some_ne_none] at passed
        | Ok bytes =>
          simp only [serialize, Result.match.ok] at passed
          rcases AspisE2E.PoolCostF.result_trichotomy (publicLen bytes) with
            ⟨result, cast⟩ | ⟨_, fail⟩ | div
          · cases result with
            | Err _ => simp only [cast, Result.match.ok, Option.some_ne_none] at passed
            | Ok size =>
              refine ⟨parsed, bytes, size, prefixRun, serialize, cast, ?_⟩
              intro H
              unfold r1_semantic.public_transcript
              simp only [serialize, bind_ok, core.result.Result.map_err,
                core.result.Result.Insts.CoreOpsTry.branch]
              unfold r1_wire.SemanticTranscript.new
              dsimp only
              simp only [publicLen] at cast
              simp only [cast, bind_ok, core.result.Result.map_err,
                core.result.Result.Insts.CoreOpsTry.branch, lift, dig_total]
              exact ⟨_, rfl⟩
          · simp only [fail, Result.match.fail, Option.some_ne_none] at passed
          · simp only [div, Result.match.div, Option.some_ne_none] at passed
      · simp only [fail, Result.match.fail, Option.some_ne_none] at passed
      · simp only [div, Result.match.div, Option.some_ne_none] at passed
  · simp only [fail, Result.match.fail, Option.some_ne_none] at passed
  · simp only [div, Result.match.div, Option.some_ne_none] at passed

#print axioms negative_fork_passes_actual_preDigest
#print axioms preDigest_none_initializes_transcript
end AspisE2E.PortH.G1.Labelled
