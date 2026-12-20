import E2EPortHG1MorningLabelledBound
import E2EPortHG1MorningDiagnosticReturn

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open FS FS2 AspisRefine AspisRefine.Stage2 AspisR1 OraclePortStoredExperimentC4
open AspisBlitzRustConvW5 AspisBlitzRustCampW2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisE2E.PortH.Night
open AspisE2E.PortH.G1.ReplyCut AspisE2E.PortH.G1.ReplyBit

/-- An unsuccessful caller-input conversion fixes the actual feedback
before the source consults its oracle. -/
theorem preflight_feedback_constant (H K : Oracle) (c : EntryContext)
    (blocked : ¬ ∃ inputs, callerInputs c = .ok (.Ok inputs)) :
    translatedFeedback H c = translatedFeedback K c := by
  rcases AspisE2E.PoolCostF.result_trichotomy (callerInputs c) with
    ⟨out, returned⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Ok inputs => exact False.elim (blocked ⟨inputs, returned⟩)
    | Err _ =>
      simp only [translatedFeedback, observed, entry_afterInputs, returned, afterInputs, bind_ok]
  · simp only [translatedFeedback, observed, entry_afterInputs, failed, afterInputs, bind_fail]
  · simp only [translatedFeedback, observed, entry_afterInputs, diverged, afterInputs, bind_div]

/-- When both charged verdicts reject, a feedback mismatch passes
preflight and at least one original or completed execution has an outer
stop. The completion uses exactly the original prefix table. -/
theorem negative_gap_requires_outer_stop
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (negative : rustVerdict H c = false)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false) :
    (∃ inputs, callerInputs c = .ok (.Ok inputs)) ∧
    (translatedFeedback H c = .div ∨ (∃ e, translatedFeedback H c = .fail e) ∨
      translatedFeedback (OracleProgramReplay.oracleOf log) c = .div ∨
      ∃ e, translatedFeedback (OracleProgramReplay.oracleOf log) c = .fail e) := by
  have bit : decide (encodeFeedback (translatedFeedback H c) = 1) = false := by
    simpa only [(sourceFeedbackProgram_exact H c).1, negative] using
      sourceFeedbackProgram_verdict D d ContractAny H c
  have actualNegative := of_decide_eq_false bit
  let K : Oracle := OracleProgramReplay.oracleOf log
  have label : sourceLabel c log false =
      if encodeFeedback (translatedFeedback K c) = 1 then 0
      else encodeFeedback (translatedFeedback K c) := by
    simp only [sourceLabel, Bool.false_eq_true, ite_false, (replayFeedbackProgram_exact K c).1, K]
  refine ⟨?_, ?_⟩
  · by_contra blocked
    have same := preflight_feedback_constant H K c blocked
    exact gap (by rw [label, ← same, ite_eq_right actualNegative])
  · rcases AspisE2E.PoolCostF.result_trichotomy (translatedFeedback H c) with
      ⟨value, returned⟩ | ⟨err, failed⟩ | diverged
    · cases value with
      | true =>
        exact False.elim (actualNegative (by rw [returned]; rfl))
      | false =>
        rcases AspisE2E.PoolCostF.result_trichotomy (translatedFeedback K c) with
          ⟨value, returnedK⟩ | ⟨err, failedK⟩ | divergedK
        · cases value <;>
            exact False.elim (gap (by rw [label, returned, returnedK]; decide))
        · exact Or.inr (Or.inr (Or.inr ⟨err, failedK⟩))
        · exact Or.inr (Or.inr (Or.inl divergedK))
    · exact Or.inr (Or.inl ⟨err, failed⟩)
    · exact Or.inl diverged

/-- The remaining negative label fork concerns the raw verifier's
outer return or the actual diagnostic on its returned error, on either
the source oracle or its charged-prefix completion. -/
theorem negative_gap_requires_verifier_or_diagnostic_stop
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (negative : rustVerdict H c = false)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false) :
    ∃ (s : Statement) (pub : Join.Public) (proof : Slice U8) (K : Oracle),
      callerInputs c = .ok (.Ok (s, pub, proof)) ∧
      (K = H ∨ K = OracleProgramReplay.oracleOf log) ∧
      let raw := verifier.candidate.one_tx.verify_unobserved (dig K) pub proof ()
      (¬ ∃ result, raw = .ok result) ∨
        (∃ err msg, raw = .ok (.Err err) ∧ error_log err = .ok msg ∧
          solana_msg.sol_log msg ≠ .ok ()) := by
  obtain ⟨⟨⟨s, pub, proof⟩, input⟩, stopped⟩ :=
    negative_gap_requires_outer_stop D d ContractAny H c log negative gap
  have classify (K : Oracle)
      (outer : translatedFeedback K c = .div ∨ ∃ e, translatedFeedback K c = .fail e) :
      let raw := verifier.candidate.one_tx.verify_unobserved (dig K) pub proof ()
      (¬ ∃ result, raw = .ok result) ∨
        (∃ err msg, raw = .ok (.Err err) ∧ error_log err = .ok msg ∧
          solana_msg.sol_log msg ≠ .ok ()) := by
    have notReturned : ¬ ∃ out, observed (dig K) c = .ok out := by
      rintro ⟨out, returned⟩
      have neq := translatedFeedback_returned D d ContractAny K c out returned
      rcases outer with div | ⟨err, fail⟩
      · exact QueryForm.div_ne_ok _ (div.symm.trans neq)
      · exact QueryForm.fail_ne_ok _ _ (fail.symm.trans neq)
    rcases (admitted_outer_stop c K s pub proof input).mp notReturned with raw | ⟨err, verify, logged⟩
    · exact Or.inl raw
    · obtain ⟨msg, tag, mapped⟩ := verifier_error_diagnostic err
      refine Or.inr ⟨err, msg, verify, tag, ?_⟩
      intro returned
      exact logged ⟨.InvalidInstructionData, by simp only [mapped, returned, bind_ok]⟩
  rcases stopped with div | fail | completed
  · exact ⟨s, pub, proof, H, input, Or.inl rfl, classify H (Or.inl div)⟩
  · exact ⟨s, pub, proof, H, input, Or.inl rfl, classify H (Or.inr fail)⟩
  · exact ⟨s, pub, proof, _, input, Or.inr rfl, classify _ completed⟩

/-- If both raw verifier calls return rejection, the richer feedback
can fork only if logging the selected source tags has different
results. In particular a change of error tag alone is insufficient. -/
theorem negative_gap_returned_rejections_need_different_logs
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof))) (err recoveredErr : verifier.Error)
    (actual : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () = .ok (.Err err))
    (recovered : verifier.candidate.one_tx.verify_unobserved
      (dig (OracleProgramReplay.oracleOf log)) pub proof () = .ok (.Err recoveredErr))
    (negative : encodeFeedback (translatedFeedback H c) ≠ 1)
    (gap : encodeFeedback (translatedFeedback H c) ≠ sourceLabel c log false) :
    ∃ msg recoveredMsg, error_log err = .ok msg ∧ error_log recoveredErr = .ok recoveredMsg ∧
      solana_msg.sol_log msg ≠ solana_msg.sol_log recoveredMsg := by
  let K : Oracle := OracleProgramReplay.oracleOf log
  obtain ⟨msg, tag, reply⟩ := rejected_feedback_diagnostic H c s pub proof input err actual
  obtain ⟨recoveredMsg, recoveredTag, recoveredReply⟩ :=
    rejected_feedback_diagnostic K c s pub proof input recoveredErr recovered
  refine ⟨msg, recoveredMsg, tag, recoveredTag, ?_⟩
  intro sameLog
  have sameReply := reply.trans ((congrArg
    (fun result : Result Unit => Aeneas.Std.bind result (fun _ => .ok false)) sameLog).trans
    recoveredReply.symm)
  have exactReplay := (replayFeedbackProgram_exact K c).1
  apply gap
  simp only [sourceLabel, Bool.false_eq_true, ite_false, exactReplay, ← sameReply,
    ite_eq_right negative, K]

#print axioms negative_gap_returned_rejections_need_different_logs
#print axioms negative_gap_requires_outer_stop
#print axioms negative_gap_requires_verifier_or_diagnostic_stop
end AspisE2E.PortH.G1.Labelled
