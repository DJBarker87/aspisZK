import E2EPortHG1MorningVerifierEarly

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyBit

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyCut

/-- The translated tag selection always returns its source literal.
The sole effect in the returned-rejection wrapper is its log call. -/
theorem verifier_error_diagnostic (err : verifier.Error) :
    ∃ msg, error_log err = .ok msg ∧
      error err = Aeneas.Std.bind (solana_msg.sol_log msg)
        (fun _ => .ok .InvalidInstructionData) := by
  cases err <;>
    exact ⟨_, rfl, by simp only [error, error_log, bind_ok]⟩

/-- Exact observable feedback for a returned Rust rejection, including
the same outer failure or divergence as the specific source log call. -/
theorem rejected_feedback_diagnostic (H : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (err : verifier.Error)
    (verify : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
      .ok (.Err err)) :
    ∃ msg, error_log err = .ok msg ∧
      translatedFeedback H c = Aeneas.Std.bind (solana_msg.sol_log msg) (fun _ => .ok false) := by
  obtain ⟨msg, tag, mapped⟩ := verifier_error_diagnostic err
  refine ⟨msg, tag, ?_⟩
  simp only [translatedFeedback, resultFeedback, observed, entry_afterInputs, input, afterInputs,
    captureFinish, finish_control, verify, bind_ok, mapped, Aeneas.Std.bind_assoc]

/-- Once the raw verifier returns a rejection, the exact Boolean reply
returns precisely when the source diagnostic does. -/
theorem rejected_feedback_returns_iff (H : Oracle) (c : EntryContext)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof)))
    (err : verifier.Error)
    (verify : verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
      .ok (.Err err)) :
    translatedFeedback H c = .ok false ↔
      ∃ msg, error_log err = .ok msg ∧ solana_msg.sol_log msg = .ok () := by
  obtain ⟨msg, tag, feedback⟩ := rejected_feedback_diagnostic H c s pub proof input err verify
  rw [feedback, Parser.bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨⟩, logged, _⟩
    exact ⟨msg, tag, logged⟩
  · rintro ⟨msg', tag', logged⟩
    have same := Result.ok_injective (tag'.symm.trans tag)
    subst msg'
    exact ⟨(), logged, rfl⟩

#print axioms verifier_error_diagnostic
#print axioms rejected_feedback_diagnostic
#print axioms rejected_feedback_returns_iff
end AspisE2E.PortH.G1.ReplyBit
