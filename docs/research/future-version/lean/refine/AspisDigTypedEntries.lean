import AspisDigCausalEntries
import AspisDigStrictSemanticParse
import AspisDigStrictOpeningParse
import R1LiteralSemanticCodecBridge

/-! Actual typed-row schedule and strict semantic-prefix construction. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

abbrev readRows (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) := (typedRows parsed q (transcript D E pub b parsed H 40)).take 33

theorem readRows_length (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) : (readRows D E pub b parsed H q).length = 33 := by
  simp only [readRows,typedRows,List.length_take,List.length_mapIdx,transcript_length]
  rfl

theorem readRows_entry (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (i : Nat) (hi : i < 33)
    (m : RawCutTranscriptRun.ErasedMessage) (c : LiteralTranscript.Challenge)
    (h : (transcript D E pub b parsed H 40).rounds[i]? = some (m,c)) :
    (readRows D E pub b parsed H q)[i]? = some (restore (words parsed q) i m,c) := by
  have he := typedRows_entry parsed q _ i m c h
  simpa only [readRows,List.getElem?_take,hi,ite_true] using he

theorem restore_valid (w : CanonicalCutEnrichedTranscript.Words) (i : Nat)
    (m : RawCutTranscriptRun.ErasedMessage) (hi : i < 33)
    (hv : UnifiedSampler.messageValid i m) : LiteralTranscript.valid i (restore w i m) := by
  cases m with
  | initial root =>
    have hz : i = 0 := by cases i <;> simp_all [UnifiedSampler.messageValid]
    subst i
    trivial
  | payload bytes =>
    have hz : i ≠ 0 := by intro h; subst i; cases hv
    by_cases h2 : i = 2
    · subst i; trivial
    · by_cases h30 : i = 30
      · subst i; trivial
      · simp [restore,h2,h30,LiteralTranscript.valid,hz,hi]

theorem record_restore (w : CanonicalCutEnrichedTranscript.Words) (i : Nat)
    (m : SelectedTranscriptParams.Message) :
    LiteralSemanticCodecBridge.record (restore w i (.payload m)) = m.val := by
  unfold restore
  split_ifs <;> rfl

theorem readRows_zero (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) :
    ∃ c, (readRows D E pub b parsed H q)[0]? =
      some (.initial (rootState b) (words parsed q).c1,c) := by
  obtain ⟨c,hc⟩ := erased_entry D E pub b parsed H 40 0 (by omega)
  have hm : LiteralTranscript.erase (msgsOf D E pub b parsed H 0) = .initial (rootState b) := by
    rw [msgsOf_off33 D E pub b parsed H 0 (by omega)]
    rfl
  rw [hm] at hc
  exact ⟨c,readRows_entry D E pub b parsed H q 0 (by omega) _ c hc⟩

theorem readRows_payload (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 33) :
    ∃ c, (readRows D E pub b parsed H q)[i]? = some
      (restore (words parsed q) i (.payload ⟨rowBytes (storedView b parsed) i,hb i hlo hhi⟩),c) := by
  obtain ⟨c,hc⟩ := erased_entry D E pub b parsed H 40 i (by omega)
  rw [early_bytes D E pub b parsed H hb i hlo hhi] at hc
  exact ⟨c,readRows_entry D E pub b parsed H q i hhi _ c hc⟩

theorem readRows_ordinary (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hb : ParseFact_rowBounds b parsed)
    (i : Nat) (hi : i < 31) :
    ∃ m x s, (readRows D E pub b parsed H q)[i]? = some (m,(TranscriptView.Value.ordinary x,s)) := by
  obtain ⟨m,x,s,hc⟩ := transcript_ordinary D E pub b parsed H hb 40 i (by omega) hi
  exact ⟨_,x,s,readRows_entry D E pub b parsed H q i (by omega) m _ hc⟩

/-- The actual typed semantic message parses at each selected row. -/
theorem readRows_semantic_message (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hi : i < 25) :
    ∃ m c p, (readRows D E pub b parsed H q)[i]? = some (m,c) ∧
      LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨i,hi⟩ m = some p := by
  have hb := parsed_row_bounds b parsed hp
  by_cases hz : i = 0
  · subst i
    obtain ⟨c,hc⟩ := readRows_zero D E pub b parsed H q
    refine ⟨_,c,.base .none,hc,?_⟩
    simp [LiteralSemanticPrefix.parseMessage,LiteralTranscript.valid]
  · obtain ⟨c,hc⟩ := readRows_payload D E pub b parsed H q hb i (by omega) (by omega)
    let m := restore (words parsed q) i (.payload ⟨rowBytes (storedView b parsed) i,hb i (by omega) (by omega)⟩)
    have hv : LiteralTranscript.valid i m := by
      apply restore_valid _ _ _ (by omega)
      cases i with
      | zero => exact False.elim (hz rfl)
      | succ i => trivial
    have hr : LiteralSemanticCodecBridge.record m = parsed.semantic[i]?.getD [] := by
      rw [record_restore]
      simp only [rowBytes,storedView,if_pos (by omega : i < 27)]
    have hs := parsed_strict_records b parsed hp i (by omega)
    unfold StrictRecord at hs
    rw [dif_pos hi] at hs
    obtain ⟨p,hd⟩ := hs
    refine ⟨m,c,SemanticPayloadView.toMessage
      (LiteralSemanticCodecBridge.callback LiteralOpeningView.eK m) p.val,hc,?_⟩
    rw [LiteralSemanticCodecBridge.parseMessage_eq_decode,if_pos hv,hr,hd]
    rfl

/-- Generic list composition for the existing strict semantic reader. Every
message-level parse and ordinary challenge is retained in the premise and
is discharged from the concrete transcript by the next theorem. -/
theorem semantic_read_exists (offset : Nat)
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (hb : offset+rs.length ≤ 25)
    (ready : ∀ i (hi : i < rs.length), ∃ m c p x s,
      rs[i]? = some (m,c) ∧
      LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨offset+i,by omega⟩ m = some p ∧
      c = (TranscriptView.Value.ordinary x,s)) :
    ∃ out, LiteralSemanticPrefix.read LiteralOpeningView.eK offset rs = some out := by
  induction rs generalizing offset with
  | nil => exact ⟨[],rfl⟩
  | cons mc rest ih =>
    have ho : offset < 25 := by simp only [List.length_cons] at hb; omega
    obtain ⟨m,c,p,x,s,hget,hp,hc⟩ := ready 0 (by simp)
    have hm : mc = (m,c) := Option.some.inj hget
    subst mc
    subst c
    have rt : ∀ i (hi : i < rest.length), ∃ m c p x s,
        rest[i]? = some (m,c) ∧
        LiteralSemanticPrefix.parseMessage LiteralOpeningView.eK ⟨offset+1+i,by simp only [List.length_cons] at hb; omega⟩ m = some p ∧
        c = (TranscriptView.Value.ordinary x,s) := by
      intro i hi
      simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using ready (i+1) (by simp; omega)
    obtain ⟨out,hout⟩ := ih (offset+1) (by simp only [List.length_cons] at hb; omega) rt
    simp only [Nat.add_zero] at hp
    refine ⟨(p,x)::out,?_⟩
    simp only [LiteralSemanticPrefix.read,dif_pos ho,hp,hout,Option.bind_some,Option.map_some]

#print axioms readRows_length
#print axioms readRows_entry
#print axioms restore_valid
#print axioms record_restore
#print axioms readRows_zero
#print axioms readRows_payload
#print axioms readRows_ordinary
#print axioms readRows_semantic_message
#print axioms semantic_read_exists
end AspisRefine.Messages
end
