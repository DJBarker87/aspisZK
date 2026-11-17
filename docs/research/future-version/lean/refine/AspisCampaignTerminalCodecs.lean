import AspisCampaignTerminalAtoms

/-! Round 6: strict current-message length exclusions. These do not assert
that a whole decoded completion or accepted-item event has zero mass. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- Payload lengths obtained by interpreting the fixed-width Merkle address
classes as duplex absorbs: parent, C1 leaf, C2/folded leaf. -/
def MerklePayloadLength (n : Nat) : Prop := n = 31 ∨ n = 480 ∨ n = 128

theorem semantic_decode_none (row : Fin 25) (data : Bytes)
    (h : MerklePayloadLength data.length) : SemanticRecordCodec.decode row data = none := by
  have h0 : data.length ≠ 5 := by rcases h with h | h | h <;> omega
  have h32 : data.length ≠ 37 := by rcases h with h | h | h <;> omega
  have h896 : data.length ≠ 901 := by rcases h with h | h | h <;> omega
  have hp (tag : AspisV8R19.DuplexFrames.Byte) (n : Nat) (hn : data.length ≠ 5+n) :
      RecordFrameCodec.parse tag n data = none := by
    simp [RecordFrameCodec.parse, hn]
  unfold SemanticRecordCodec.decode
  split <;> first
    | rw [hp _ 32 h32]; rfl
    | skip
  split <;> first
    | rw [hp _ 32 h32]; rfl
    | skip
  split
  · rw [hp _ 896 h896]; rfl
  · rw [hp _ 0 (by simpa using h0)]; rfl

theorem opening_decode_none (row : OpeningRecordCodec.Row) (data : Bytes)
    (h : MerklePayloadLength data.length) : OpeningRecordCodec.decode row data = none := by
  have hn : data.length ≠ 4 + OpeningRecordCodec.payloadSize row := by
    cases row <;> rcases h with h | h | h <;>
      simp only [OpeningRecordCodec.payloadSize] <;> omega
  simp [OpeningRecordCodec.decode, LengthFrameCodec.parse, hn]

theorem pair_decode_none (m : SelectedTranscriptParams.Message)
    (h : MerklePayloadLength m.val.length) :
    AspisOneTx.decodePairS (.payload m) = none := by
  have hn : m.val.length ≠ 68 := by rcases h with h | h | h <;> omega
  simp [AspisOneTx.decodePairS, AspisRows40.Protocol.payloadOf,
    LiteralTranscript.erase, hn]

/-- Unlike strict payload parsing, the indexed message codec accepts all
three lengths at EVERY supplied label. The table recovery is additional. -/
theorem indexed_message_accepts (i : Nat) (m : SelectedTranscriptParams.Message) :
    IndexedMessage.read SelectedTranscriptParams.params i
      (SelectedTranscriptParams.params.lbl i) m.val = some m :=
  IndexedMessage.read_encoded SelectedTranscriptParams.params i m

theorem terminal_label_range (i : Nat) (hi : i < 40) :
    (SelectedTranscriptParams.params.lbl i).val = 160+i := by
  change (UnifiedLabels.label i).val = _
  exact AspisRows40.Labels.label_val i hi

#print axioms semantic_decode_none
#print axioms opening_decode_none
#print axioms pair_decode_none
#print axioms indexed_message_accepts
#print axioms terminal_label_range
end AspisCampaign.Terminal
end
