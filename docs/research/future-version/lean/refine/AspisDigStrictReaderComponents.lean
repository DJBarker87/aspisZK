import AspisDigTypedEntries

/-! Construct the existing strict matching-data reader on the actual msgsOf
transcript. All payload and constructor obligations are discharged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- Stored wire replacement is redundant after successful parsing. -/
theorem parsed_storedView (b : Bytes) (parsed : Parsed)
    (hp : AspisOneTx.parseSummed b = some parsed) : storedView b parsed = parsed := by
  have hw := (AspisOneTx.parseSummed_header b parsed hp).2
  cases parsed with
  | mk wire sem => exact congrArg (fun w => Parsed.mk w sem) hw.symm

theorem readRows_ordinaryAt (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hi : i < 31) :
    ∃ x, LiteralChallengeRead.ordinaryAt (readRows D E pub b parsed H q) i = some x := by
  obtain ⟨m,x,s,he⟩ := readRows_ordinary D E pub b parsed H q (parsed_row_bounds b parsed hp) i hi
  exact ⟨x,by simp [LiteralChallengeRead.ordinaryAt,he]⟩

theorem readRows_words (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    LiteralTranscript.c1At (readRows D E pub b parsed H q) = some (words parsed q).c1 ∧
    LiteralTranscript.c2At (readRows D E pub b parsed H q) = some (words parsed q).c2 ∧
    LiteralTranscript.vAt (readRows D E pub b parsed H q) = some (words parsed q).final := by
  have hb := parsed_row_bounds b parsed hp
  obtain ⟨c0,h0⟩ := readRows_zero D E pub b parsed H q
  obtain ⟨c2,h2⟩ := readRows_payload D E pub b parsed H q hb 2 (by omega) (by omega)
  obtain ⟨c30,h30⟩ := readRows_payload D E pub b parsed H q hb 30 (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · simp [LiteralTranscript.c1At,h0]
  · simp [LiteralTranscript.c2At,h2,restore]
  · simp [LiteralTranscript.vAt,h30,restore]

/-- Compose an already-proved payload decode with the actual typed entry.
No readAt success is assumed. -/
theorem readRows_readAt {A : Type} (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed)
    (i : Nat) (hlo : 0 < i) (hhi : i < 33) (decode : Bytes → Option A) (a : A)
    (hd : decode (rowBytes parsed i) = some a) :
    LiteralOpeningStages.readAt (readRows D E pub b parsed H q) i decode = some a := by
  have hb := parsed_row_bounds b parsed hp
  obtain ⟨c,hc⟩ := readRows_payload D E pub b parsed H q hb i hlo hhi
  have hv : LiteralTranscript.valid i (restore (words parsed q) i
      (.payload ⟨rowBytes (storedView b parsed) i,hb i hlo hhi⟩)) := by
    apply restore_valid _ _ _ hhi
    cases i with
    | zero => omega
    | succ i => trivial
  simp only [LiteralOpeningStages.readAt,hc,Option.bind_some,if_pos hv,restore_erases]
  rw [parsed_storedView b parsed hp]
  exact hd

/-- Strict semantic-prefix existence, with every ordinary challenge and
message parse obtained from the actual typed transcript. -/
theorem readRows_semantic_prefix (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (q : Fin 22 → Fin 262144) (hp : AspisOneTx.parseSummed b = some parsed) :
    ∃ semantic, LiteralSemanticPrefix.read LiteralOpeningView.eK 0
      ((readRows D E pub b parsed H q).take 25) = some semantic := by
  have hlen : ((readRows D E pub b parsed H q).take 25).length = 25 := by
    rw [List.length_take,readRows_length]
    rfl
  apply semantic_read_exists 0 _ (by rw [hlen])
  intro i hi
  have hi25 : i < 25 := by omega
  obtain ⟨m,c,p,hget,hparse⟩ := readRows_semantic_message D E pub b parsed H q hp i hi25
  obtain ⟨m',x,s,hord⟩ := readRows_ordinary D E pub b parsed H q (parsed_row_bounds b parsed hp) i (by omega)
  have he : c = (TranscriptView.Value.ordinary x,s) :=
    (Prod.mk.inj (Option.some.inj (hget.symm.trans hord))).2
  refine ⟨m,c,p,x,s,?_,?_,he⟩
  · simpa only [List.getElem?_take,hi25,ite_true] using hget
  · simpa only [Nat.zero_add] using hparse


#print axioms parsed_storedView
#print axioms readRows_ordinaryAt
#print axioms readRows_words
#print axioms readRows_readAt
#print axioms readRows_semantic_prefix
end AspisRefine.Messages
end
