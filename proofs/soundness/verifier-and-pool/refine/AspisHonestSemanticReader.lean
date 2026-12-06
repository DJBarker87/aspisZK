import R1LiteralSemanticCodecBridge

/-! Forward construction of all semantic rows. Typed codec data, literal C1/C2
words and ordinary challenges are inputs; no parse or semantic check is assumed.
This is a model codec theorem, not an accepted run or a source refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSemanticReader
open AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open SemanticRecordCodec SemanticCoefficientCodec
attribute [local instance] Classical.propDecidable

/-- Symbolic framing bound, independent of the values of the coefficients. -/
theorem encode_length_le (i : Fin 25) (p : RowPayload i) :
    (encode p).length ≤ SelectedTranscriptParams.D := by
  rcases p with ⟨p, hp⟩
  cases p <;> simp only [encode, payloadTag, payloadBytes, RecordFrameCodec.frame_length]
  · decide
  · rw [bytes_length]; decide
  · rw [encodeLow_length]; decide
  · rw [encodeCoefficients_length]; decide

def rowBytes (i : Fin 25) (p : RowPayload i) : SelectedTranscriptParams.Message :=
  ⟨encode p, encode_length_le i p⟩

/-- Row zero carries the initial commitment; row two carries its literal C2 word.
The semantic record at zero is synthesized by the existing reader. -/
def message (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralTranscript.Message :=
  if i.val = 0 then .initial root c1
  else if i.val = 2 then .c2 (rowBytes i p) c2
  else .payload (rowBytes i p)

theorem message_valid (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralTranscript.valid i.val (message i p root c1 c2) := by
  unfold message
  split
  · rename_i h; simp [h, LiteralTranscript.valid]
  · split
    · rename_i h; simp [h, LiteralTranscript.valid]
    · have hi := i.isLt
      simp [LiteralTranscript.valid]; omega

/-- Forward readback uses the C2 word actually attached to the message. -/
theorem message_parse
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (i : Fin 25) (p : RowPayload i) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word) :
    LiteralSemanticPrefix.parseMessage eK i (message i p root c1 c2) =
      some (SemanticPayloadView.toMessage (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p.val) := by
  rw [LiteralSemanticCodecBridge.parseMessage_eq_decode,
    ite_eq_left (message_valid i p root c1 c2)]
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    rw [LiteralSemanticCodecBridge.row_zero_payload p]
    simp [message, LiteralSemanticCodecBridge.record,
      LiteralSemanticCodecBridge.decode_emptyAtZero,
      LiteralSemanticCodecBridge.emptyAtZero, SemanticPayloadView.toMessage]
  · by_cases h2 : i.val = 2
    · simp only [message, ite_eq_right h0, ite_eq_left h2,
        LiteralSemanticCodecBridge.record, rowBytes, decode_encode, Option.map_some]
      rfl
    · simp only [message, h0, h2, ite_false, LiteralSemanticCodecBridge.record,
        rowBytes, decode_encode, Option.map_some]
      congr 1
      rcases p with ⟨p, hp⟩
      cases p with
      | empty => rfl
      | c2Root r => exact False.elim (h2 hp)
      | maskSum v => rfl
      | polynomial cs => rfl

/-- Package dependent row data before list induction. -/
def rowMessage (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (i : Fin 25) := message i (p i) root c1 c2

def rowSemantic
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (c2 : LiteralTranscript.C2Word) (i : Fin 25) :=
  SemanticPayloadView.toMessage (fun _ => LiteralSemanticPrefix.c2Pair eK c2) (p i).val

def messages (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State) :=
  List.ofFn fun i => (rowMessage p root c1 c2 i, ((.ordinary (ch i) : TranscriptView.Value AspisWideTower.WideExact), states i))

/-- Induction on a symbolic row count; never unfold a concrete 25-row verifier. -/
theorem read_rows
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State)
    (n offset : Nat) (h : offset + n ≤ 25) :
    LiteralSemanticPrefix.read eK offset
      (List.ofFn fun j : Fin n =>
        let i : Fin 25 := ⟨offset + j.val, by omega⟩
        (rowMessage p root c1 c2 i, ((.ordinary (ch i) : TranscriptView.Value AspisWideTower.WideExact), states i))) =
      some (List.ofFn fun j : Fin n =>
        let i : Fin 25 := ⟨offset + j.val, by omega⟩
        (rowSemantic eK p c2 i, ch i)) := by
  induction n generalizing offset with
  | zero => simp [LiteralSemanticPrefix.read]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ]
      have ho : offset < 25 := by omega
      simp only [LiteralSemanticPrefix.read, dite_eq_left ho]
      dsimp only [Fin.val_zero, Nat.add_zero]
      change (LiteralSemanticPrefix.parseMessage eK ⟨offset, ho⟩ _).bind _ = _
      rw [show LiteralSemanticPrefix.parseMessage eK ⟨offset, ho⟩
        (rowMessage p root c1 c2 ⟨offset, ho⟩) = some (rowSemantic eK p c2 ⟨offset, ho⟩) from
        message_parse eK ⟨offset, ho⟩ (p ⟨offset, ho⟩) root c1 c2]
      simp only [Option.bind_some]
      have ht := ih (offset + 1) (by omega)
      simpa only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1, Option.map_some] using
        congrArg (Option.map (fun out =>
          (rowSemantic eK p c2 ⟨offset, ho⟩, ch ⟨offset, ho⟩) :: out)) ht

/-- All 25 constructed literal messages read to the existing semantic pair view. -/
theorem honest_semantic_messages_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (root : State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact) (states : Fin 25 → State) :
    LiteralSemanticPrefix.read eK 0 (messages p root c1 c2 ch states) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch) := by
  have hr := read_rows eK p root c1 c2 ch states 25 0 (by omega)
  simp only [Nat.zero_add, Fin.eta] at hr
  exact hr

#print axioms encode_length_le
#print axioms message_valid
#print axioms message_parse
#print axioms read_rows
#print axioms honest_semantic_messages_read
end AspisRefine.HonestSemanticReader
end
