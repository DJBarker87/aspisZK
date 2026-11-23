import AspisRRKS5Decode
import AspisOneTxMergedBudget

/-! RR-KS round 5, step 1b: the frames of the verifier's Merkle reads against `decFinal`.

* LEAF reads (`leaf p tree pos`, the 66 leaf reads of a pass): for a proof `p` that passed the
  parser's canonical-limb scan (`OraclePortCompactDraft.scan p.wire`, which `parseSummed` checks
  before any Merkle read is issued) the byte at index 33 of a leaf frame is the top byte of a
  canonical M31 limb, so it is below 128; the frame begins with the byte 0x10.  Hence
  `decFinal (leaf p tree pos) T = none` at every table `T` (`decFinal_leaf`).
* NODE reads (`0x12 || left || right`, at most 909 per pass): a node frame has first byte 0x12 and
  can decode only if byte 31 of its left child is 0 and byte 0 of its right child lies in
  `161 .. 199` (`node_class`).  No statement is made that any node frame decodes; no proof of
  rejection is available, because both children are oracle outputs or proof-supplied bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS5
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisOneTx
attribute [local instance] Classical.propDecidable

/-- A canonical byte string has every fourth byte (the top byte of a limb) below 128. -/
theorem canonical_top_byte (c : Bytes) (hc : canonical c) (i : Nat) (hi : i % 4 = 3) :
    (c.getD i 0).val < 128 := by
  by_cases hlen : i < c.length
  · obtain ⟨hmod, hall⟩ := hc
    have hj : i / 4 ∈ List.range (c.length / 4) := by
      rw [List.mem_range]; omega
    have h := hall (i / 4) hj
    unfold slice at h
    have hd : 4 ≤ (c.drop (4 * (i / 4))).length := by
      rw [List.length_drop]; omega
    obtain ⟨x0, x1, x2, x3, rest, hrest⟩ : ∃ x0 x1 x2 x3 rest,
        c.drop (4 * (i / 4)) = x0 :: x1 :: x2 :: x3 :: rest := by
      match hm : c.drop (4 * (i / 4)) with
      | [] => simp [hm] at hd
      | [_] => simp [hm] at hd
      | [_, _] => simp [hm] at hd
      | [_, _, _] => simp [hm] at hd
      | x0 :: x1 :: x2 :: x3 :: rest => exact ⟨_, _, _, _, _, rfl⟩
    have hx3 : c.getD i 0 = x3 := by
      have e : c[i]? = (c.drop (4 * (i / 4)))[3]? := by
        rw [List.getElem?_drop]
        congr 1
        omega
      rw [hrest] at e
      rw [List.getD_eq_getElem?_getD, e]
      simp
    rw [hrest] at h
    simp only [List.take_succ_cons, List.take_zero, little, List.foldr_cons, List.foldr_nil] at h
    rw [hx3]
    have h0 := x0.isLt
    have h1 := x1.isLt
    have h2 := x2.isLt
    have h3 := x3.isLt
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

theorem getD_append_left {α : Type} (l l' : List α) (n : Nat) (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_take_of_lt {α : Type} (l : List α) (m n : Nat) (d : α) (h : n < m) :
    (l.take m).getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]

theorem getD_drop' {α : Type} (l : List α) (m n : Nat) (d : α) :
    (l.drop m).getD n d = l.getD (m + n) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The byte at index 33 of any leaf frame of a scanned proof is below 128. -/
theorem leaf_label_lt (p : Parsed) (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (tree pos : Nat) (hpos : pos < 22) :
    ((leaf p tree pos).getD 33 0).val < 128 := by
  have hq : (opening p pos).length = 832 := by
    unfold opening
    exact slice_length _ _ _ (by omega)
  have hopen : openingCanonical (opening p pos) := hscan.2.2.2 pos (List.mem_range.2 hpos)
  obtain ⟨hc1, hc2⟩ := hopen
  unfold leaf
  by_cases h0 : tree = 0
  · rw [if_pos h0]
    simp only [BinMerkle32Leaf.leafInput, List.getD_cons_succ]
    have hl : 31 < ((opening p pos).take 480).length := by
      rw [List.length_take]; omega
    rw [getD_append_left _ _ _ _ hl, getD_take_of_lt _ _ _ _ (by omega : 31 < 480)]
    have := canonical_top_byte _ hc1 31 (by norm_num)
    rw [getD_take_of_lt _ _ _ _ (by omega : 31 < 608)] at this
    exact this
  · rw [if_neg h0]
    by_cases h1 : tree = 1
    · rw [if_pos h1]
      simp only [BinMerkle32Leaf.leafInput, List.getD_cons_succ]
      have hl : 31 < (slice (opening p pos) 480 128).length := by
        rw [slice_length _ _ _ (by omega)]; omega
      rw [getD_append_left _ _ _ _ hl]
      unfold slice
      rw [getD_take_of_lt _ _ _ _ (by omega : 31 < 128), getD_drop']
      have := canonical_top_byte _ hc1 511 (by norm_num)
      rw [getD_take_of_lt _ _ _ _ (by omega : 511 < 608)] at this
      exact this
    · rw [if_neg h1]
      simp only [BinMerkle32Leaf.leafInput, List.getD_cons_succ]
      have hl : 31 < (slice (opening p pos) 672 128).length := by
        rw [slice_length _ _ _ (by omega)]; omega
      rw [getD_append_left _ _ _ _ hl]
      exact canonical_top_byte _ hc2 31 (by norm_num)

/-- The first byte of a leaf frame is the leaf domain separator 0x10. -/
theorem leaf_first_byte (p : Parsed) (tree pos : Nat) : ((leaf p tree pos).getD 0 0).val = 16 := by
  unfold leaf
  split_ifs <;> simp [BinMerkle32Leaf.leafInput]

/-- THE LEAF READS ARE NEVER DECODED: at every table the concrete decoder rejects a leaf frame of
a scanned proof. -/
theorem decFinal_leaf (p : Parsed) (hlen : p.wire.length = 55815) (hscan : scan p.wire)
    (tree pos : Nat) (hpos : pos < 22) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (leaf p tree pos) T = none := by
  apply decFinal_none
  · rw [leaf_first_byte]; omega
  · intro hs
    have := leaf_label_lt p hlen hscan tree pos hpos
    unfold RowShape at hs
    omega

/-- The class of node frames that can decode: byte 31 of the left child is 0 and byte 0 of the
right child lies in `161 .. 199` (and the frame is not an initialisation frame, its first byte
being 0x12). -/
theorem node_class (c : BinMerkle32Path.Children) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none) :
    c 0 ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (c 1 ⟨0, by norm_num⟩).val ∧
      (c 1 ⟨0, by norm_num⟩).val ≤ 199 := by
  rcases decFinal_shape _ T h with h0 | ⟨_, h32, h33a, h33b⟩
  · simp [BinMerkle32Path.nodeInput] at h0
  · have e32 : (BinMerkle32Path.nodeInput c).getD 32 1 = c 0 ⟨31, by norm_num⟩ := by
      simp [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte,
        List.getD_eq_getElem?_getD]
    have e33 : (BinMerkle32Path.nodeInput c).getD 33 0 = c 1 ⟨0, by norm_num⟩ := by
      simp [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte,
        List.getD_eq_getElem?_getD]
    rw [e32] at h32
    rw [e33] at h33a h33b
    exact ⟨h32, h33a, h33b⟩

#print axioms canonical_top_byte
#print axioms leaf_label_lt
#print axioms leaf_first_byte
#print axioms decFinal_leaf
#print axioms node_class
end AspisRR.RoundKS5
end
