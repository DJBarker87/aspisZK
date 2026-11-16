import AspisDigRound6
import AspisDigMsgsClaims

/-! Round-7 coherent overlay. Byte construction/alignment and codec supplier
joins for packed two-fold verify_hooked. Native claim/rhs2 arithmetic, parser
projection discharge, public binding, literal-word recovery, early-return
control flow and whole-source ordered-query refinement remain separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisR1

/-- The schedule's causal message function agrees with msgsOf at EVERY row,
including the internally derived row 33. No message equality premise. -/
theorem schedule_message (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : OraclePortCompactDraft.Parsed)
    (H : Bytes → State) (i : Nat) :
    (AspisR33.protocolR33 D E).msg b (msgsOf D E pub b parsed H) i
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) i) = msgsOf D E pub b parsed H i := by
  by_cases hi : i = 33
  · subst i
    rw [AspisR33.message_33, ← row33_consistent]
  · exact AspisR33.message_off33 D E b _ i _ hi

#print axioms msgsOf_off33
#print axioms le32_public
#print axioms schedule_message
#print axioms row33_consistent
#print axioms semantic_supplier
#print axioms view_suppliers
#print axioms certificate_supplier
#print axioms certificate_decode
#print axioms claims_supplier
#print axioms claims_protocol_supplier
#print axioms row33_computed
#print axioms row33_serializes
#print axioms alignedCert
#print axioms aligned33
#print axioms aligned
end AspisRefine.Messages
