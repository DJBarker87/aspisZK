import AspisPinnedCanonicalParse
import AspisPinnedPublicParse
import AspisPinnedTranscriptData
import AspisDigMsgsAlignment
import AspisJoinParserBounds

/-! Canonical stored parsing attached to the actual reached R33 transcript.
No oracle-agreement premise is required for parsing or byte alignment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
attribute [local instance] Classical.propDecidable
attribute [local irreducible] proofBytes

/-- Submitted slot 33 is dead: the protocol computes that message itself. -/
theorem pinned_transcript_messages (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (n : Nat) :
    LiteralTranscript.erasePrefix (pinnedTranscript D E H n) =
      Messages.transcript D E pinnedPublic proofBytes pinnedParsed H n := by
  have hp : ∀ n, pinnedTranscript D E H n =
      AspisR33.transcriptR33 (AspisR33.protocolR33 D E) proofBytes H pinnedPublic
        (Messages.msgsOf D E pinnedPublic proofBytes pinnedParsed H) n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pinnedTranscript,AspisR33.transcriptR33] at ih ⊢
      change _ = _ at ih
      rw [ih]
      rw [AspisR33.message_ignore33 D E proofBytes pinnedInput.proof
        (Messages.msgsOf D E pinnedPublic proofBytes pinnedParsed H)
        (fun i hi => (Messages.msgsOf_off33 D E pinnedPublic proofBytes pinnedParsed H i hi).symm)]
  exact congrArg LiteralTranscript.erasePrefix (hp n)

theorem pinned_alignment (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) :
    Aligned pinnedParsed (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40))) ∧
    AspisOneTx.AlignedCert pinnedParsed
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)) := by
  rw [pinned_transcript_messages]
  apply Messages.aligned D E pinnedPublic proofBytes pinnedParsed H rfl
    (by rw [proofBytes_length]; omega)
    (Messages.parsed_row_bounds _ _ pinned_parse_summed)
  · exact ⟨pinnedDecodedPublic,pinned_public_parse⟩
  · change (2 : Fin 256) = proofBytes[8]?.getD 0
    have header := (AspisOneTx.acceptsSummed_iff proofBytes).mp pinned_summed_header
    rw [header.2.2.1]
    rfl

/-- Exact reached parser result on the complete forty-row transcript. -/
theorem pinned_parse_reached (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) :
    AspisOneTx.parseReachedS proofBytes
      (LiteralTranscript.erasePrefix (pinnedTranscript D E H 40)) = some pinnedParsed := by
  rw [AspisOneTx.parseReachedS,pinned_parse_summed]
  simp only [Option.bind_some,ite_eq_left (pinned_alignment D E H)]

#print axioms pinned_transcript_messages
#print axioms pinned_alignment
#print axioms pinned_parse_reached
end AspisRefine.Pinned
