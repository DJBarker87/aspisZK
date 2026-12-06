import AspisR33Effective
import AspisRec40FinalShape

/-! R33 phase 2c, submitted late rows start at 34. Model only: deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. No condition is placed on submitted slot 33. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalShape
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1

/-- Erased shape of submitted certificate rows only. -/
def LatePayload (pf : LiteralProtocol.Proof) : Prop :=
  ∀ i, 34 ≤ i → i < 40 → ∃ b, LiteralTranscript.erase (pf i) = .payload b

theorem derived_payload (stored : Bytes) (P : LiteralTranscript.Prefix) :
    ∃ b, derived33 stored P = .payload b := by
  unfold derived33
  split <;> exact ⟨_, rfl⟩

theorem entry_message (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (i : Nat) (hi : i < 40)
    (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge)
    (h : (transcriptR33 (pr D) stored H pub pf 40).rounds[i]? = some (m, ch)) :
    m = effectiveMessage D stored H pub pf i := by
  have he := transcript_index D stored H pub pf 40 i hi
  rw [h] at he
  exact congrArg Prod.fst (Option.some.inj he)

theorem entry_message_off33 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (i : Nat) (hi : i < 40)
    (hne : i ≠ 33) (m : LiteralTranscript.Message) (ch : LiteralTranscript.Challenge)
    (h : (transcriptR33 (pr D) stored H pub pf 40).rounds[i]? = some (m, ch)) : m = pf i := by
  rw [entry_message D stored H pub pf i hi m ch h, effectiveMessage_eq,
    effectiveProof_off33 D stored H pub pf i hne]

theorem latePayload_enrich (w : CanonicalCutEnrichedTranscript.Words) (pf : LiteralProtocol.Proof) :
    LatePayload (RawCutTranscriptRun.proof w pf) ↔ LatePayload pf := by
  unfold LatePayload RawCutTranscriptRun.proof
  simp only [CanonicalCutEnrichedTranscript.erase_enrichMessage]

theorem latePayload_of_checks (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof)
    (c : AspisChecksR33 pub (transcriptR33 (pr D) stored H pub pf 40).rounds) :
    LatePayload pf := by
  intro i hlo hhi
  obtain ⟨mb, vb, sb, he, hd, _⟩ := c.entryRound (i - 34) (by omega)
  rw [show 34 + (i - 34) = i by omega] at he
  have hm := entry_message_off33 D stored H pub pf i hhi (by omega) _ _ he
  rw [← hm]
  exact AspisRec40.FinalShape.payload_of_decode _ _ hd

theorem effective_latePayload (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralProtocol.Proof) (hlate : LatePayload pf) :
    AspisRec40.FinalShape.LatePayload (effectiveProof D stored H pub pf) := by
  intro i hlo hhi
  by_cases he : i = 33
  · subst i
    obtain ⟨b, hb⟩ := derived_payload stored (transcriptR33 (pr D) stored H pub pf 33)
    exact ⟨b, by simp only [effectiveProof, if_true, hb, LiteralTranscript.erase]⟩
  · rw [effectiveProof_off33 D stored H pub pf i he]
    exact hlate i (by omega) hhi

#print axioms derived_payload
#print axioms entry_message
#print axioms entry_message_off33
#print axioms latePayload_enrich
#print axioms latePayload_of_checks
#print axioms effective_latePayload
end AspisR33.FinalShape
end
