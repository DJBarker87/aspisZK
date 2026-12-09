import AspisHonestWordPacking
import AspisHonestMerkleWireW5

/-! Sparse word readback for every sampled query vector, including duplicate queries.
Generalizes the fixed-query WordPacking lemmas. Source order agrees with
`append_query_openings` at ca8ecf2f3c4; this is a model byte-readback theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PackedW10
open AspisR1 AspisV8R19.SourceDuplexStep
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec HonestMerkleWireW5
open HonestWordPacking
attribute [local instance] Classical.propDecidable

variable (q : Fin 22 → Fin 262144) (r0 : State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (w1 : LiteralTranscript.C1Word)
    (w2 : LiteralTranscript.C2Word) (wV : LiteralTranscript.VWord)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 p o
  (c1Q q (c1 w1)) (c2Q q (c2 w2)) (vQ q (folded wV)) (sQ q s) n0 n1 n2 pairs
abbrev selected := words (result q r0 p o w1 w2 wV s n0 n1 n2 pairs) q

theorem packed0 (i : Nat) :
    packed (result q r0 p o w1 w2 wV s n0 n1 n2 pairs) q 0 i =
      (selectedPosition q 0 i).map (fun _ => encodeC1 (c1 w1 i)) := by
  unfold packed
  cases hp : selectedPosition q 0 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := HonestSelectedPacked.position_sound _ _ _ _ hp
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false, ite_true]
    rw [HonestSelectedPacked.opening r0 p o
      (c1Q q (c1 w1)) (c2Q q (c2 w2)) (vQ q (folded wV)) (sQ q s) n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts (c1Q q (c1 w1)) (c2Q q (c2 w2))
        (vQ q (folded wV)) (sQ q s) ⟨pos,hlt⟩).1]
    have hi : qv q pos = i := by
      simpa only [index, Nat.reduceEqDiff, ite_false, ite_true, qv] using he
    simp only [c1Q, c2Q, vQ, Nat.mul_div_cancel_left _ (by decide : 0 < 4), hi]

theorem packed1 (i : Nat) :
    packed (result q r0 p o w1 w2 wV s n0 n1 n2 pairs) q 1 i =
      (selectedPosition q 1 i).map (fun _ => encodeC2 (c2 w2 i)) := by
  unfold packed
  cases hp : selectedPosition q 1 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := HonestSelectedPacked.position_sound _ _ _ _ hp
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false, ite_true]
    rw [HonestSelectedPacked.opening r0 p o
      (c1Q q (c1 w1)) (c2Q q (c2 w2)) (vQ q (folded wV)) (sQ q s) n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts (c1Q q (c1 w1)) (c2Q q (c2 w2))
        (vQ q (folded wV)) (sQ q s) ⟨pos,hlt⟩).2.1]
    have hi : qv q pos = i := by
      simpa only [index, Nat.reduceEqDiff, ite_false, ite_true, qv] using he
    simp only [c1Q, c2Q, vQ, Nat.mul_div_cancel_left _ (by decide : 0 < 4), hi]

theorem packed2 (i : Nat) :
    packed (result q r0 p o w1 w2 wV s n0 n1 n2 pairs) q 2 i =
      (selectedPosition q 2 i).map (fun _ => encodeFolded (folded wV i)) := by
  unfold packed
  cases hp : selectedPosition q 2 i with
  | none => rfl
  | some pos =>
    obtain ⟨hlt,he⟩ := HonestSelectedPacked.position_sound _ _ _ _ hp
    simp only [Option.map_some, Nat.reduceEqDiff, ite_false, ite_true]
    rw [HonestSelectedPacked.opening r0 p o
      (c1Q q (c1 w1)) (c2Q q (c2 w2)) (vQ q (folded wV)) (sQ q s) n0 n1 n2 pairs ⟨pos,hlt⟩,
      (HonestPackedOpenings.block_parts (c1Q q (c1 w1)) (c2Q q (c2 w2))
        (vQ q (folded wV)) (sQ q s) ⟨pos,hlt⟩).2.2.2.2.1]
    have hi : qv q pos / 4 = i := by
      simpa only [index, Nat.reduceEqDiff, ite_false, ite_true, qv] using he
    simp only [c1Q, c2Q, vQ, Nat.mul_div_cancel_left _ (by decide : 0 < 4), hi]

theorem c1_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) =
        w1 (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists q 0 pos.val pos.isLt
  have hi : index q 0 pos.val = (q pos).val := by simp [index, Nat.mod_eq_of_lt pos.isLt]
  rw [hi] at hfound
  have hpack := packed0 q r0 p o w1 w2 wV s n0 n1 n2 pairs (q pos).val
  rw [hfound] at hpack
  change ((packed _ _ 0 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC1).getD
    TypedRecoveredWords.zeroC1 _ = _
  rw [leaf_child, hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC1_encode,
    Option.getD_some, slot_child, c1, initialIndex_child]

theorem c2_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).c2
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) =
        w2 (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists q 1 pos.val pos.isLt
  have hi : index q 1 pos.val = (q pos).val := by simp [index, Nat.mod_eq_of_lt pos.isLt]
  rw [hi] at hfound
  have hpack := packed1 q r0 p o w1 w2 wV s n0 n1 n2 pairs (q pos).val
  rw [hfound] at hpack
  change ((packed _ _ 1 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC2).getD
    TypedRecoveredWords.zeroC2 _ = _
  rw [leaf_child, hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC2_encode,
    Option.getD_some, slot_child, c2, initialIndex_child]

theorem folded_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).final
      (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (q pos)) slot) =
        wV (AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (q pos)) slot) := by
  obtain ⟨found,hfound⟩ := position_exists q 2 pos.val pos.isLt
  have hi : index q 2 pos.val = (AspisR1.parentIndex (n := 65536) (q pos)).val := by
    simp [index, AspisR1.parentIndex, Nat.mod_eq_of_lt pos.isLt]
  rw [hi] at hfound
  have hpack := packed2 q r0 p o w1 w2 wV s n0 n1 n2 pairs
    (AspisR1.parentIndex (n := 65536) (q pos)).val
  rw [hfound] at hpack
  change ((packed _ _ 2 (MerkleIndexGeometry.foldedIndex _).val).bind decodeFolded).getD
    FoldedRecoveredWord.zeroFolded _ = _
  have hchild : AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (q pos)) slot =
      AspisV5ComponentCConcreteFoldLinearity.childIndex (AspisR1.parentIndex (q pos)) slot := by
    apply Fin.ext
    rfl
  rw [hchild, final_leaf_child, hpack]
  simp only [Option.map_some, Option.bind_some, decodeFolded_encode,
    Option.getD_some, final_slot_child, folded, finalIndex_child]

theorem folded_query (pos : Fin 22) :
    (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).final (q pos) = wV (q pos) := by
  have he : AspisR1.childIndex (n := 65536) (AspisR1.parentIndex (q pos))
      ⟨(q pos).val % 4, Nat.mod_lt _ (by decide)⟩ = q pos := by
    apply Fin.ext
    change 4 * ((q pos).val / 4) + (q pos).val % 4 = (q pos).val
    omega
  have h := folded_fibre q r0 p o w1 w2 wV s n0 n1 n2 pairs pos
    ⟨(q pos).val % 4, Nat.mod_lt _ (by decide)⟩
  rw [he] at h
  exact h

theorem word_fibre {E : Type} [Field E]
    (eM : AspisV8R15.ExactTowerBase.M31Exact →+* E)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* E) (lane : Fin 29) (pos : Fin 22) (slot : Fin 4) :
    LiteralTypedWords.word eM eK (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (selected q r0 p o w1 w2 wV s n0 n1 n2 pairs).c2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) =
    LiteralTypedWords.word eM eK w1 w2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (q pos) slot) := by
  simp only [LiteralTypedWords.word, c1_fibre, c2_fibre]

#print axioms packed0
#print axioms packed1
#print axioms packed2
#print axioms c1_fibre
#print axioms c2_fibre
#print axioms folded_fibre
#print axioms folded_query
#print axioms word_fibre
end AspisRefine.PackedW10
