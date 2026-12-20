import E2EHarvestRichFinishSuccess
import E2EHarvestRichPassed
import E2EHarvestRichSemanticReject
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



def finishReached (pub : Join.Public) (v : verifier.View) (p : r1_wire.Prefix) (K : Oracle) : Prop :=
  ∃ initial challenges out,
    r1_semantic.public_transcript (dig K) pub () p.c1_root = .ok (.Ok initial) ∧
    r1_wire.begin (dig K) p initial = .ok (.Ok challenges,out) ∧ out.next_row = 15#u8 ∧
    AspisRefine.Messages.sumcheckPassed K p out ∧ terminalPassed K pub p out challenges ∧
    r1_semantic.verify_unobserved (dig K) pub v.semantic () =
      r1_semantic.verify_finish_unobserved (dig K) pub p out challenges ∧
    ∃ sem, r1_semantic.verify_finish_unobserved (dig K) pub p out challenges = .ok (.Ok sem)

def semanticFrontier (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix),
    callerInputs c = .ok (.Ok (s,pub,proof)) ∧ PackedCallerAdmitted proof ∧
    v.semantic.val.length = 13831 ∧ preDigestStop pub v = none ∧
    (∀ (K : Oracle) (hook : verifier.candidate.one_tx.Hook) (g : PrepareWeights),
      verifier.candidate.one_tx.prepare_packed (dig K) pub proof () hook g =
        preparePackedView (dig K) pub () hook g v) ∧
    r1_wire.Prefix.parse v.semantic = .ok (.Ok p) ∧ packedParsePath proof (v,p) ∧ StrictFrames p ∧ AspisRefine.Messages.claimsReady p ∧
    (finishReached pub v p H ∨ finishReached pub v p (OracleProgramReplay.oracleOf log))

/-- If both finishes return semantic errors, their possibly different
inner codes are normalized to the very same diagnostic invocation. -/
theorem gap_reaches_finish
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (box : AspisBlitzRustClean.ClaimsBoxOK)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (negative : rustVerdict H c = false) (late : earlyFeedback c = none)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false) :
    semanticFrontier H c log := by
  obtain ⟨s,pub,proof,v,input,length,passed,path,cut⟩ :=
    negative_fork_passes_actual_preDigest D d contract H c log negative late gap
  have admit := late_admitted H c s pub proof input late
  obtain ⟨p,parsed,run⟩ := semantic_finish_equation pub v passed
  have strict := path_strict proof v p (path p parsed)
  refine ⟨s,pub,proof,v,p,input,admit,length,passed,fun K => cut K pub,parsed,path p parsed,strict,AspisRefine.Messages.claims_ready p strict box,?_⟩
  have rejected (K : Oracle) (no : ¬ finishReached pub v p K) :
      verifier.candidate.one_tx.verify_unobserved (dig K) pub proof () = .ok (.Err verifier.Error.Semantic) := by
    obtain ⟨init,chs,out,ready,start,at15,eq⟩ := run K
    apply semantic_rejection K pub proof admit v (cut K pub)
    rw [eq]
    by_contra notRejected
    have reached := AspisRefine.Messages.rounds_required K pub p strict out at15 chs notRejected
    have term := terminal_required K pub p init out chs (caller_pre c s pub proof input) start
      reached (AspisRefine.Messages.claims_ready p strict box) notRejected
    have success := finish_success K pub p out chs strict reached
      (AspisRefine.Messages.claims_ready p strict box) term notRejected
    exact no ⟨init,chs,out,ready,start,at15,reached,term,eq,success⟩
  by_contra fail
  let K := OracleProgramReplay.oracleOf log
  have same := (rejected H (fun h => fail (.inl h))).trans
    (rejected K (fun h => fail (.inr h))).symm
  have reply : translatedFeedback H c = translatedFeedback K c := by
    simp only [translatedFeedback, observed, entry_afterInputs, input, afterInputs, captureFinish,
      finish_control, bind_ok, same]
  have bit : decide (encodeFeedback (translatedFeedback H c) = 1) = false := by
    simpa only [(sourceFeedbackProgram_exact H c).1, negative] using
      sourceFeedbackProgram_verdict D d contract H c
  exact gap (by simp only [sourceLabel, Bool.false_eq_true, ite_false,
    (replayFeedbackProgram_exact K c).1, ← reply, ite_eq_right (of_decide_eq_false bit), K])

#print axioms gap_reaches_finish
end AspisE2E.PortH.G1.Labelled
