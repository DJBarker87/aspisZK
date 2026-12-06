import AspisHonestCompactRows

/-! Complete 27-row compact semantic section. The two opening payloads remain
arbitrary typed low-wide arrays; this proves serialization, not their algebraic
or authenticated-opening checks. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCompactAssembly
open AspisR1 AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisRefine.HonestCompactValues AspisRefine.HonestCompactRows

/-- The prefix preserves the exact success/failure of the later stored rows. -/
theorem rows_parse_tail (p : SemanticPrefixCodec.Full) (n offset fuel : Nat)
    (h : offset+n ≤ 25) (tail : List (Fin 256)) :
    semanticRows (n+fuel) offset
      ((List.ofFn fun j : Fin n => storedRow p ⟨offset+j.val, by omega⟩).flatten ++ tail) =
      (semanticRows fuel (offset+n) tail).map (fun rest =>
        (List.ofFn fun j : Fin n => logicalRow p ⟨offset+j.val, by omega⟩) ++ rest) := by
  induction n generalizing offset with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.append_assoc]
      dsimp only [Fin.val_zero, Nat.add_zero]
      rw [show n+1+fuel = n+fuel+1 by omega]
      change semanticRows (n+fuel+1) (⟨offset, by omega⟩ : Fin 25).val
        (storedRow p ⟨offset, by omega⟩ ++ _) = _
      rw [row_cons]
      have ht := ih (offset+1) (by omega)
      rw [show offset + (n+1) = offset+1+n by omega]
      simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1, Option.map_map,
        Function.comp_def, List.cons_append] using
        congrArg (Option.map (fun out => logicalRow p ⟨offset, by omega⟩ :: out)) ht

def openingRow (row : Nat) {n : Nat} (vs : Fin n → LowWide) : List (Fin 256) :=
  header row ++ compactValues vs

def storedSemantic (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) : List (Fin 256) :=
  compactPrefix p ++ (openingRow 25 a ++ openingRow 26 b)

/-- Only framing/field canonicality is checked here; no opening equation is assumed. -/
theorem openingRows_parse (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    semanticRows 2 25 (openingRow 25 a ++ openingRow 26 b) =
      some [header 25 ++ FixedWidthDecoder.encode encodeLow a,
        header 26 ++ FixedWidthDecoder.encode encodeLow b] := by
  have ha : (compactValues a).length = storedSize 25 := by
    rw [compactValues_length]; rfl
  have hb : (compactValues b).length = storedSize 26 := by
    rw [compactValues_length]; rfl
  have hca : 14 ≤ 25 → canonical (compactValues a) := fun _ => compactValues_canonical a
  have hcb : 14 ≤ 26 → canonical (compactValues b) := fun _ => compactValues_canonical b
  change semanticRows (1+1) 25 (header 25 ++ compactValues a ++ openingRow 26 b) = _
  rw [semanticRows_cons 1 25 _ ha hca]
  have hs25 : rowShape 25 = (4,3712) := rfl
  have hs26 : rowShape 26 = (5,928) := rfl
  have ht := semanticRows_cons 0 26 (compactValues b) hb hcb []
  simp only [List.append_nil] at ht
  rw [show semanticRows 0 (26+1) [] = some [] from rfl] at ht
  have h26 : semanticRows 1 26 (openingRow 26 b) =
      some [header 26 ++ FixedWidthDecoder.encode encodeLow b] := by
    simpa only [openingRow, Nat.zero_add, show 14 ≤ 26 by omega, ite_true, hs26, Nat.reduceDiv,
      compactValues_expand, Option.map_some] using ht
  rw [h26]
  simp only [show 14 ≤ 25 by omega, ite_true, hs25, Nat.reduceDiv,
    compactValues_expand, Option.map_some]

/-- The complete compact section parses forward to strict rows, with the
semantic-reader prefix unchanged. -/
theorem storedSemantic_parse (p : SemanticPrefixCodec.Full)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide) :
    semanticRows 27 0 (storedSemantic p a b) =
      some (SemanticPrefixCodec.encodeFull p ++
        [header 25 ++ FixedWidthDecoder.encode encodeLow a,
         header 26 ++ FixedWidthDecoder.encode encodeLow b]) := by
  have hr := rows_parse_tail p 25 0 2 (by omega) (openingRow 25 a ++ openingRow 26 b)
  simp only [Nat.zero_add, Fin.eta, openingRows_parse, Option.map_some] at hr
  simpa only [storedSemantic, compactPrefix, SemanticPrefixCodec.encodeFull,
    SemanticPrefixCodec.entriesOf, SemanticPrefixCodec.encodeEntry, List.map_ofFn,
    Function.comp_def, logicalRow] using hr

/-- Readback of the same arbitrary semantic payloads after compact assembly.
Challenges and attached literal words are supplied data, not successful reads. -/
theorem honest_compact_rows_read
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* AspisWideTower.WideExact)
    (p : SemanticPrefixCodec.Full) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (root : AspisV8R19.SourceDuplexStep.State)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → AspisWideTower.WideExact)
    (states : Fin 25 → AspisV8R19.SourceDuplexStep.State) :
    semanticRows 27 0 (storedSemantic p a b) =
      some (SemanticPrefixCodec.encodeFull p ++
        [header 25 ++ FixedWidthDecoder.encode encodeLow a,
         header 26 ++ FixedWidthDecoder.encode encodeLow b]) ∧
    LiteralSemanticPrefix.read eK 0
      (HonestSemanticReader.messages p root c1 c2 ch states) =
      some (SemanticPayloadView.pairs (fun _ => LiteralSemanticPrefix.c2Pair eK c2) p ch) :=
  ⟨storedSemantic_parse p a b,
    HonestSemanticReader.honest_semantic_messages_read eK p root c1 c2 ch states⟩

#print axioms rows_parse_tail
#print axioms openingRows_parse
#print axioms storedSemantic_parse
#print axioms honest_compact_rows_read
end AspisRefine.HonestCompactAssembly
end
