import AspisHonestRestoredMatching
import AspisHonestInputAssembly

/-! The actual byte-derived source-input reader succeeds on the constructed
run. No terminal equations or acceptance are supplied as input premises. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestRestoredInput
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


abbrev erased := AspisOneTx.take33 (LiteralTranscript.erasePrefix
  (run D E r0 pub p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV))

include q in
theorem fields (d : HonestSpend.Data) :
    ∃ i, D0InstanceAdmission.Fields
      (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) i := by
  apply HonestInputAssembly.fields_query _ (HonestSpend.statement d)
    (HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q)
    (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
    (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 32)
    (HonestQueryScan.queryPrefix 22) queryChallenge 0 0
  · rw [HonestInputAssembly.statement]
    exact HonestPublic.parse_bytes d
  · have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (HonestPublic.protocolPublic d) p r0 word1 word2 wordV pairs
      (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31 (by omega) (by omega)
    simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he
  · exact query_value ⟨HonestPublic.protocolPublic d,[]⟩
      (HonestStoredAlignment.rowTail (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 31)
  · have he := erased_entry D E (parsed r0 p o c1 c2 v s n0 n1 n2 pairs).wire
      (HonestPublic.protocolPublic d) p r0 word1 word2 wordV pairs
      (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) 32 (by omega) (by omega)
    simpa only [challenge, Nat.reduceEqDiff, ite_false, ite_true] using he

/-- The restored input succeeds and contains the exact matching data already
read from all semantic and opening rows. The public parse/late fields are
independently established above; no acceptance or check premise is retained. -/
theorem source_input (d : HonestSpend.Data) :
    ∃ i, input (parsed r0 p o c1 c2 v s n0 n1 n2 pairs) q
        (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) = some i ∧
      i.data = HonestRestoredMatching.data r0 p o c1 c2 v s n0 n1 n2 pairs q ∧
      D0InstanceAdmission.Fields
        (erased D E r0 (HonestPublic.protocolPublic d) p o c1 c2 v s n0 n1 n2 pairs word1 word2 wordV) i := by
  apply HonestInputAssembly.input_of_fields
  · exact fields D E r0 p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV d
  · exact HonestRestoredMatching.matching_read D E r0 (HonestPublic.protocolPublic d)
      p o c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV

#print axioms fields
#print axioms source_input
end AspisRefine.HonestRestoredInput
