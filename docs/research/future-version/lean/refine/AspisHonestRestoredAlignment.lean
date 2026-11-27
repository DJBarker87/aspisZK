import AspisHonestRestoredInput

/-! Byte alignment at the restored reader's interface, transporting the stored
wire projection before applying the existing symbolic alignment theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredAlignment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortStoredDecisionDraftC4
open HonestCausalSchedule HonestCausalTranscript HonestStoredOpening HonestRestoredOpening
attribute [local instance] Classical.propDecidable

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (r0 : State) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)

abbrev parsed := result r0 p o c1 c2 v s n0 n1 n2 pairs
abbrev run := transcript D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire pub p r0 word1 word2 wordV
  (HonestCertificate.tail pairs (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs))) 40
abbrev rows := typedRows (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q
  (AspisOneTx.take33 (LiteralTranscript.erasePrefix
    (run D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV)))


theorem reached (d : HonestSpend.Data) :
    AspisOneTx.parseReachedS (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (LiteralTranscript.erasePrefix
        (run D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV)) =
      some (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) := by
  have hw : (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire =
      HonestStoredRun.stored r0 o.row30.1 p o.row25 o.row26 o.row27
        (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs := rfl
  unfold run
  rw [hw]
  exact HonestStoredAlignment.reached r0 o.row30.1 p o.row25 o.row26 o.row27
    (inactive o) (polynomials o) c1 c2 v s n0 n1 n2 pairs D E d word1 word2 wordV

#print axioms reached
end AspisRefine.HonestRestoredAlignment
