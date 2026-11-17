import AspisHonestSelectedPacked
import AspisHonestOpeningConstruction

/-! Pack fixed global words before queries. Finite modular indexing makes
these total Nat families; on-domain fibres recover the original indices. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestWordPacking
open AspisR1 AspisV8R19.SourceDuplexStep
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open MixedLeafEncoding FoldedLeafCodec
attribute [local instance] Classical.propDecidable

def initialIndex (leaf : Nat) (slot : Fin 4) : Fin 1048576 :=
  ⟨(4*leaf+slot.val)%1048576, Nat.mod_lt _ (by omega)⟩
def finalIndex (leaf : Nat) (slot : Fin 4) : Fin 262144 :=
  ⟨(4*leaf+slot.val)%262144, Nat.mod_lt _ (by omega)⟩
def c1 (w : LiteralTranscript.C1Word) (leaf : Nat) : C1 := fun slot => w (initialIndex leaf slot)
def c2 (w : LiteralTranscript.C2Word) (leaf : Nat) : C2 := fun slot => w (initialIndex leaf slot)
def folded (w : LiteralTranscript.VWord) (leaf : Nat) : Folded := fun slot => w (finalIndex leaf slot)

theorem initialIndex_child (u : Fin 262144) (slot : Fin 4) :
    initialIndex u.val slot = AspisV5ComponentCConcreteFoldLinearity.childIndex u slot := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := u.isLt; have := slot.isLt; omega)

theorem finalIndex_child (u : Fin 65536) (slot : Fin 4) :
    finalIndex u.val slot = AspisV5ComponentCConcreteFoldLinearity.childIndex u slot := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by have := u.isLt; have := slot.isLt; omega)

theorem leaf_child (u : Fin 262144) (slot : Fin 4) :
    TypedRecoveredWords.queryLeaf (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = u := by
  apply Fin.ext
  simp only [TypedRecoveredWords.queryLeaf, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem slot_child (u : Fin 262144) (slot : Fin 4) :
    TypedRecoveredWords.querySlot (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = slot := by
  apply Fin.ext
  simp only [TypedRecoveredWords.querySlot, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem position_exists (q : Fin 22 → Fin 262144) (kind pos : Nat) (hlt : pos < 22) :
    ∃ found, selectedPosition q kind (index q kind pos) = some found := by
  cases h : selectedPosition q kind (index q kind pos) with
  | some found => exact ⟨found,rfl⟩
  | none =>
    have no := List.find?_eq_none.mp h pos (List.mem_range.mpr hlt)
    exact False.elim (no (by simp))

theorem final_leaf_child (u : Fin 65536) (slot : Fin 4) :
    MerkleIndexGeometry.foldedIndex (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = u := by
  apply Fin.ext
  simp only [MerkleIndexGeometry.foldedIndex, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

theorem final_slot_child (u : Fin 65536) (slot : Fin 4) :
    FoldedRecoveredWord.foldedSlot (AspisV5ComponentCConcreteFoldLinearity.childIndex u slot) = slot := by
  apply Fin.ext
  simp only [FoldedRecoveredWord.foldedSlot, AspisV5ComponentCConcreteFoldLinearity.childIndex_val]
  have := slot.isLt
  omega

variable (r0 : State) (p : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (w1 : LiteralTranscript.C1Word) (w2 : LiteralTranscript.C2Word) (wV : LiteralTranscript.VWord)
    (s : Nat → Nat → State) (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair)

abbrev result := HonestStoredOpening.result r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
abbrev selected := words (result r0 p o w1 w2 wV s n0 n1 n2 pairs) HonestMergedOrder.queries

theorem c1_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
        w1 (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 0 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 0 pos.val pos.isLt] at hfound
  simp only [Nat.reduceEqDiff, ite_false] at hfound
  have hpack := HonestSelectedPacked.packed0 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
    (4*pos.val)
  rw [hfound] at hpack
  change ((packed _ _ 0 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC1).getD
    TypedRecoveredWords.zeroC1 _ = _
  rw [leaf_child]
  change ((packed _ _ 0 (4*pos.val)).bind MixedLeafDecoder.decodeC1).getD TypedRecoveredWords.zeroC1 _ = _
  rw [hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC1_encode,
    Option.getD_some, slot_child, c1]
  change w1 (initialIndex (HonestMergedOrder.queries pos).val slot) = _
  rw [initialIndex_child]

theorem c2_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c2
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
        w2 (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 1 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 1 pos.val pos.isLt] at hfound
  simp only [Nat.reduceEqDiff, ite_false] at hfound
  have hpack := HonestSelectedPacked.packed1 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs
    (4*pos.val)
  rw [hfound] at hpack
  change ((packed _ _ 1 (TypedRecoveredWords.queryLeaf _).val).bind MixedLeafDecoder.decodeC2).getD
    TypedRecoveredWords.zeroC2 _ = _
  rw [leaf_child]
  change ((packed _ _ 1 (4*pos.val)).bind MixedLeafDecoder.decodeC2).getD TypedRecoveredWords.zeroC2 _ = _
  rw [hpack]
  simp only [Option.map_some, Option.bind_some, MixedLeafDecoder.decodeC2_encode,
    Option.getD_some, slot_child, c2]
  change w2 (initialIndex (HonestMergedOrder.queries pos).val slot) = _
  rw [initialIndex_child]

theorem folded_fibre (pos : Fin 22) (slot : Fin 4) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).final
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot) =
        wV (AspisV5ComponentCConcreteFoldLinearity.childIndex (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot) := by
  obtain ⟨found,hfound⟩ := position_exists HonestMergedOrder.queries 2 pos.val pos.isLt
  rw [HonestMergedOrder.index_read 2 pos.val pos.isLt] at hfound
  simp only [ite_true] at hfound
  have hpack := HonestSelectedPacked.packed2 r0 p o (c1 w1) (c2 w2) (folded wV) s n0 n1 n2 pairs pos.val
  rw [hfound] at hpack
  change ((packed _ _ 2 (MerkleIndexGeometry.foldedIndex _).val).bind decodeFolded).getD
    FoldedRecoveredWord.zeroFolded _ = _
  rw [final_leaf_child, hpack]
  simp only [Option.map_some, Option.bind_some, decodeFolded_encode,
    Option.getD_some, final_slot_child, folded]
  exact congrArg wV (finalIndex_child (⟨pos.val,by have := pos.isLt; omega⟩ : Fin 65536) slot)

theorem word_fibre {E : Type} [Field E]
    (eM : AspisV8R15.ExactTowerBase.M31Exact →+* E)
    (eK : AspisV8R15.ExactTowerBase.QM31Exact →+* E) (lane : Fin 29) (pos : Fin 22) (slot : Fin 4) :
    LiteralTypedWords.word eM eK (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c1
      (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).c2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) =
    LiteralTypedWords.word eM eK w1 w2 lane
      (AspisV5ComponentCConcreteFoldLinearity.childIndex (HonestMergedOrder.queries pos) slot) := by
  simp only [LiteralTypedWords.word, c1_fibre, c2_fibre]

theorem folded_query (pos : Fin 22) :
    (selected r0 p o w1 w2 wV s n0 n1 n2 pairs).final (HonestMergedOrder.queries pos) =
      wV (HonestMergedOrder.queries pos) :=
  folded_fibre r0 p o w1 w2 wV s n0 n1 n2 pairs pos 0

#print axioms initialIndex_child
#print axioms finalIndex_child
#print axioms leaf_child
#print axioms slot_child
#print axioms final_leaf_child
#print axioms final_slot_child
#print axioms folded_fibre
#print axioms word_fibre
#print axioms folded_query
#print axioms position_exists
#print axioms c1_fibre
#print axioms c2_fibre
end AspisRefine.HonestWordPacking
