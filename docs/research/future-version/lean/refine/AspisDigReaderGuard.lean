import AspisDigTailEntries
import AspisDigStrictReaders
import AspisLib_Guard

/-! Guard and input witnesses from the actual causal transcript, using the
corrected public parser. No arithmetic matching assertion is made here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
attribute [local instance] Classical.propDecidable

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


theorem transcript_fields (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs) :
    ∃ i, D0InstanceAdmission.Fields
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) i := by
  have hb := parsed_row_bounds b parsed hp
  let q : Fin 22 → Fin 262144 := fun _ => 0
  obtain ⟨data,_⟩ := strict_matching_read D E pub b parsed H q hp
  refine ⟨⟨decoded,data,msgsOf D E pub b parsed H 31,qs,
    (queryTail H pub b parsed).2,msgsOf D E pub b parsed H 32,
    (rhoTail H pub b parsed).1,(rhoTail H pub b parsed).2⟩, ?_⟩
  rw [take33_transcript40]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [transcript_statement] using hpub
  · simpa only [hq] using query_entry D E pub b parsed H hb 33 (by omega)
  · exact rho_entry D E pub b parsed H hb 33 (by omega)
  · rw [msgsOf_tail_payload D E pub b parsed H 31 (by omega)]
    trivial
  · rw [msgsOf_tail_payload D E pub b parsed H 32 (by omega)]
    trivial

theorem transcript_guard (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (pub : LiteralTranscript.Public)
    (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (hp : AspisOneTx.parseSummed b = some parsed)
    (decoded : R0P.Public SemanticPublicWire.M31)
    (hpub : SemanticPublicWire.parsePublic pub.pubBytes = some decoded)
    (htag : pub.tag = 2)
    (qs : List Nat) (hq : (queryTail H pub b parsed).1 = .ok qs) :
    OraclePortAdmission.Guard
      (AspisOneTx.take33 (transcript D E pub b parsed H 40)) := by
  refine ⟨?_,transcript_schedule D E pub b parsed H,
    transcript_fields D E pub b parsed H hp decoded hpub qs hq⟩
  rw [take33_transcript40,transcript_statement]
  exact htag

#print axioms msgsOf_schedule_shape
#print axioms transcript_schedule
#print axioms transcript_fields
#print axioms transcript_guard
end AspisRefine.Messages
end
