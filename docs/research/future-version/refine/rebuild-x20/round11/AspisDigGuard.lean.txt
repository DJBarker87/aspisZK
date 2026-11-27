import AspisDigMsgsAlignment
import AspisLib_Guard
import R1SemanticPublicCodecComplete

/-! Guard audit at the erased msgsOf prefix. Schedule is a construction fact,
independent of all success, fold and authentication checks. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

/-- Every first-33 message has the required erased constructor, including
rejected and short inputs. Truncation affects bytes, never constructors. -/
theorem msgsOf_schedule_shape (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (i : Nat) (hi : i < 33) :
    UnifiedSampler.messageValid i (LiteralTranscript.erase (msgsOf D E pub b parsed H i)) := by
  rw [msgsOf_off33 D E pub b parsed H i (by omega)]
  by_cases h0 : i = 0
  · subst i
    trivial
  · simp only [baseMsgs, if_neg h0, if_pos hi]
    by_cases h2 : i = 2 <;> by_cases h30 : i = 30 <;> cases i <;>
      simp_all [LiteralTranscript.erase, UnifiedSampler.messageValid]

/-- The Schedule conjunct of SemEndpoint needs no emitted success premise. -/
theorem transcript_schedule (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    D0ScheduleAdmission.Schedule (AspisOneTx.take33 (transcript D E pub b parsed H 40)) := by
  rw [take33_transcript40]
  refine ⟨transcript_length D E pub b parsed H 33, ?_⟩
  intro i m c hc
  have hi : i < 33 := by
    obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hc
    rw [transcript_length] at hl
    exact hl
  obtain ⟨c',hc'⟩ := erased_entry D E pub b parsed H 33 i hi
  rw [hc'] at hc
  cases hc
  exact msgsOf_schedule_shape D E pub b parsed H i hi

/-- The existing strict public parser rejects the pinned serializer's 1520 /
1524-byte outputs. This is a model-domain obstruction, not a later Rust check. -/
theorem transcript_not_fields_of_public_oversized (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hl : 1455 < pub.pubBytes.length) :
    ¬ ∃ i, D0InstanceAdmission.Fields
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) i := by
  rintro ⟨i,hi⟩
  have hp := hi.1
  rw [take33_transcript40] at hp
  change SemanticPublicWire.parsePublic
    (transcript D E pub b parsed H 33).statement.pubBytes = some i.decoded at hp
  rw [transcript_statement] at hp
  have hb := SemanticPublicCodecComplete.parsed_length_bound _ _ hp
  omega

/-- Neither successful later folds nor Merkle checks can supply this Guard on
an oversized public frame: its Fields conjunct is already impossible. -/
theorem transcript_not_guard_of_public_oversized (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hl : 1455 < pub.pubBytes.length) :
    ¬ OraclePortAdmission.Guard
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) := by
  intro hg
  exact transcript_not_fields_of_public_oversized D E pub b parsed H hl hg.2.2

/-- The rejected size regime is nonempty inside the existing model public
frame carrier; no invalid carrier or impossible size premise is used. -/
theorem oversized_public_domain_nonempty :
    ∃ pub : LiteralTranscript.Public, pub.tag = 2 ∧ pub.pubBytes.length = 1520 := by
  let pub : LiteralTranscript.Public :=
    { pubBytes := List.replicate 1520 0
      initFits := by
        change 75 + (List.replicate 1520 (0 : AspisV8R19.DuplexFrames.Byte)).length ≤ SelectedTranscriptParams.L
        rw [List.length_replicate]
        norm_num [SelectedTranscriptParams.L]
      tag := 2 }
  exact ⟨pub, rfl, by simp only [pub, List.length_replicate]⟩

#print axioms oversized_public_domain_nonempty
#print axioms transcript_not_fields_of_public_oversized
#print axioms transcript_not_guard_of_public_oversized
#print axioms msgsOf_schedule_shape
#print axioms transcript_schedule
end AspisRefine.Messages
