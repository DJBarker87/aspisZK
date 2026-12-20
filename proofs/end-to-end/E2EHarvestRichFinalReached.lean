import E2EHarvestRichFinalFork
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

def finalReached (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  let K := OracleProgramReplay.oracleOf log
  ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix)
      (sem : r1_semantic.Verified Unit), ∃ prepared g geo,
    callerInputs c = .ok (.Ok (s,pub,proof)) ∧ packedParsePath proof (v,p) ∧
    r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Ok sem) ∧
    r1_semantic.verify_unobserved (dig K) pub v.semantic () = .ok (.Ok sem) ∧
    verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE zeroWeights = .ok (.Ok prepared,g) ∧
    verifier.candidate.one_tx.prepare_packed (dig K) pub proof () .NONE zeroWeights = .ok (.Ok prepared,g) ∧
    verifier.QueryGeometry.for_range prepared.queries 0#usize compact.QUERIES = .ok (.Ok geo) ∧
    finalFork H K pub proof prepared g geo

theorem gap_reaches_final (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (negative : rustVerdict H c = false) (late : earlyFeedback c = none)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false)
    (front : semanticFrontier H c log) (raw : matchedRaw H c log)
    (prep : matchedPreparation H c log) : finalReached H c log := by
  let K := OracleProgramReplay.oracleOf log
  obtain ⟨s,pub,proof,v,p,sem,input,path,h,k,prepared⟩ := confirm_preparation H c log front raw prep
  have diff : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () ≠
      verifier.candidate.one_tx.verify_unobserved (dig K) pub proof () := by
    intro same
    have reply : translatedFeedback H c = translatedFeedback K c := by
      simp only [translatedFeedback, observed, entry_afterInputs, input, afterInputs, captureFinish,
        finish_control, bind_ok, same]
    have bit : decide (encodeFeedback (translatedFeedback H c) = 1) = false := by
      simpa only [(sourceFeedbackProgram_exact H c).1, negative] using
        sourceFeedbackProgram_verdict D d contract H c
    exact gap (by simp only [sourceLabel, Bool.false_eq_true, ite_false,
      (replayFeedbackProgram_exact K c).1, ← reply, ite_eq_right (of_decide_eq_false bit), K])
  obtain ⟨pr,g,geo,run,hg,fold⟩ := geometry_fork H K pub proof (late_admitted H c s pub proof input late)
    prepared diff
  exact ⟨s,pub,proof,v,p,sem,pr,g,geo,input,path,h,k,run,(prepared _ _).trans run,hg,
    final_fork H K pub proof pr g geo fold⟩

#print axioms gap_reaches_final

end AspisE2E.PortH.G1.Labelled
