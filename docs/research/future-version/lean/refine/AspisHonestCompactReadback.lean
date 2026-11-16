import AspisHonestCompactAssembly

/-! Bind compact expansion, strict typed decoding and literal forward readback.
This pipeline does not construct the remaining stored-proof regions or checks. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCompactReadback
open AspisR1 AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisRefine.HonestCompactValues AspisRefine.HonestCompactRows
open AspisRefine.HonestCompactAssembly

theorem storedRow_length (p : SemanticPrefixCodec.Full) (i : Fin 25) :
    (storedRow p i).length = 5 + storedSize i.val := by
  simp only [storedRow, List.length_append, header_length, (row_shape i (p i)).1]

/-- Only the small fixed row-size schedule is computed here, never payloads. -/
theorem compactPrefix_length (p : SemanticPrefixCodec.Full) :
    (compactPrefix p).length = 4653 := by
  simp only [compactPrefix, List.length_flatten, List.map_ofFn, Function.comp_def,
    storedRow_length]
  simp [List.ofFn_succ, storedSize, rowShape]

theorem storedSemantic_length (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    (storedSemantic p a b).length = 6983 := by
  simp only [storedSemantic, List.length_append, compactPrefix_length, openingRow,
    header_length, compactValues_length]

/-- Parse the actual compact bytes, strictly decode the semantic prefix, then
construct its literal messages with the supplied C1/C2 metadata and read them. -/
def readCompact
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (raw : List (Fin 256)) (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) := do
  let expanded ← semanticRows 27 0 raw
  let p ← SemanticPrefixCodec.decodeFull (expanded.take 25)
  LiteralSemanticPrefix.read eK 0 (HonestSemanticReader.messages p root c1 c2 ch states)

/-- Compact forward readback of the same 25 semantic messages, with no assumed
successful intermediate parser or callback equation. -/
theorem honest_compact_rows_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) :
    readCompact eK (storedSemantic p a b) root c1 c2 ch states =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch) := by
  have hl : (SemanticPrefixCodec.encodeFull p).length = 25 := by
    simp [SemanticPrefixCodec.encodeFull, SemanticPrefixCodec.entriesOf]
  have ht : (SemanticPrefixCodec.encodeFull p ++
      [header 25 ++ FixedWidthDecoder.encode encodeLow a,
       header 26 ++ FixedWidthDecoder.encode encodeLow b]).take 25 =
      SemanticPrefixCodec.encodeFull p := by
    rw [← hl, List.take_left]
  simp only [readCompact, storedSemantic_parse, bind, Option.bind, ht,
    SemanticPrefixCodec.decodeFull_encodeFull]
  exact HonestSemanticReader.honest_semantic_messages_read eK p root c1 c2 ch states

#print axioms storedRow_length
#print axioms compactPrefix_length
#print axioms storedSemantic_length
#print axioms honest_compact_rows_read
end AspisRefine.HonestCompactReadback
end
