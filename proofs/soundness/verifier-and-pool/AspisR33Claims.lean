import AspisOneTxDecision

/-! R33 phase 2a, model only: canonical claims encoder. Deployed packed
`verify_hooked`, two-fold schedule only; `verify_with_certificate` and the
one-fold variant are excluded. No Rust refinement is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open AspisV8R19.DuplexFrames
open AspisR1
open AspisAcceptance (EW)

/-- Canonical 64-byte payload, before the four-byte length frame. -/
def claimsPayload (a b : EW) := SelectedFieldSequenceCodec.encodeWide ![a, b]

theorem claimsPayload_length (a b : EW) : (claimsPayload a b).length = 64 :=
  SelectedFieldSequenceCodec.encodeWide_length ![a, b]

def claimsMessage (a b : EW) : LiteralTranscript.Message :=
  .payload (AspisRows40.Protocol.finalMessage (claimsPayload a b) (claimsPayload_length a b))

theorem claimsMessage_payload (a b : EW) :
    ∃ (pl : Bytes) (h : pl.length = 64), claimsMessage a b =
      .payload (AspisRows40.Protocol.finalMessage pl h) :=
  ⟨claimsPayload a b, claimsPayload_length a b, rfl⟩

theorem decodePairS_claimsMessage (a b : EW) :
    AspisOneTx.decodePairS (claimsMessage a b) = some (a, b) := by
  unfold AspisOneTx.decodePairS claimsMessage
  simp only [LiteralTranscript.erase]
  rw [AspisRows40.Protocol.payloadOf_final]
  simp only [Option.bind_some, claimsPayload,
    SelectedFieldSequenceCodec.decodeWide_encode, Option.map_some, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

#print axioms claimsPayload_length
#print axioms claimsMessage_payload
#print axioms decodePairS_claimsMessage
end AspisR33
end
