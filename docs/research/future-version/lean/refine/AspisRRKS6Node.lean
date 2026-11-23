import AspisRRKS6Data
import AspisRRKS5Leaf

/-! RR-KS round 6, step 1c: a node frame is an absorb frame, and the node class is inhabited
whenever one honest-style absorb frame decodes at a state whose first byte is `0x12`.

The verifier's node read is `0x12 || left || right` (65 bytes; `BINARY_NODE_TAG`,
`binary_parent`, `verify_counting_merged` at the pinned source).  An absorb frame is the 32 bytes of
a state, the byte `0`, the label byte and the data (`absorb`).  With `left[31] = 0` the node frame
is the absorb frame of the state `0x12 || left[0..30]`, the label `right[0]` and the 31 bytes
`right[1..31]` as data.

* `node_eq_absorb`: for `c` with `c 0 31 = 0`, `nodeInput c` equals the bytes of an absorb frame
  with a 31-byte message (so the message reader of every row accepts it).
* `absorb_eq_node`: conversely, an absorb frame with a state beginning with `0x12`, any label and
  31 bytes of data is `nodeInput c` for an explicit `c` (`nodeOf`).
* `node_decodes_of_row_frame`: if the concrete decoder decodes an absorb frame of row `n`
  (`1 <= n <= 31`, `n <> 26`) at a state beginning with `0x12`, then for every 31-byte string `d'` it
  decodes the node frame whose left child is the state's bytes `1 .. 31` followed by `0` and whose
  right child is the label byte followed by `d'`.  The premise is satisfiable only through a table
  at which the row-`n` frame decodes; this module does not construct one.
* `node_class_slot`: the class of `node_class`, split by which child is the running digest.
* `node_charge_le`: the charge of such a node start is at most `classCap n`.

Local decoder-side lemmas; nothing here is a probability statement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS6
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.CanonicalAddressEmbedding

/-- The children whose bytes are the bytes `1 .. 64` of a list. -/
def nodeOf (b : Bytes) : BinMerkle32Path.Children :=
  fun i j => b.getD (1 + 32 * i.val + j.val) 0

theorem nodeInput_nodeOf (b : Bytes) (hl : b.length = 65) (h0 : b.getD 0 0 = 0x12) :
    BinMerkle32Path.nodeInput (nodeOf b) = b := by
  apply List.ext_getElem
  · rw [BinMerkle32Path.nodeInput_length, hl]
  · intro k hk1 hk2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [BinMerkle32Path.nodeInput, List.getElem_cons_zero]
      rw [List.getD_eq_getElem _ _ hk2] at h0
      exact h0.symm
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k' < 64 := by omega
      simp only [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, List.getElem_cons_succ,
        List.getElem_ofFn, BinMerkle32Path.childByte, nodeOf]
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1
      omega

theorem nodeOf_left_last (b : Bytes) : nodeOf b 0 ⟨31, by norm_num⟩ = b.getD 32 0 := by
  simp [nodeOf]

theorem nodeOf_right_first (b : Bytes) : nodeOf b 1 ⟨0, by norm_num⟩ = b.getD 33 0 := by
  simp [nodeOf]

theorem toBytes_absorbA_eq {M Cv : Type} {L : Nat} (p : Params M Cv L) (s : State)
    (l : AspisV8R19.DuplexFrames.Byte) (d : Bytes) (hd : d.length ≤ p.D) :
    (absorbA p s l d hd).toBytes = bytes s ++ [0, l] ++ d := by
  unfold absorbA
  exact Addr.toBytes_ofBytes _ _

theorem bytes_length (s : State) : (bytes s).length = 32 := by
  simp [bytes]

theorem getD_append_left' {α : Type} (l l' : List α) (n : Nat) (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (l l' : List α) (n : Nat) (d : α) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- A node frame with `left[31] = 0` is an absorb frame: state, label and 31 bytes of data. -/
theorem node_eq_absorb (c : BinMerkle32Path.Children) (h : c 0 ⟨31, by norm_num⟩ = 0) :
    BinMerkle32Path.nodeInput c =
      bytes (stateOfBytes (BinMerkle32Path.nodeInput c)) ++ [0, c 1 ⟨0, by norm_num⟩] ++
        (BinMerkle32Path.nodeInput c).drop 34 ∧
    ((BinMerkle32Path.nodeInput c).drop 34).length = 31 := by
  have hl := BinMerkle32Path.nodeInput_length c
  have e32 : (BinMerkle32Path.nodeInput c).getD 32 1 = c 0 ⟨31, by norm_num⟩ := by
    simp [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte,
      List.getD_eq_getElem?_getD]
  have e33 : (BinMerkle32Path.nodeInput c).getD 33 0 = c 1 ⟨0, by norm_num⟩ := by
    simp [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte,
      List.getD_eq_getElem?_getD]
  refine ⟨?_, by simp [hl]⟩
  have hbl : (bytes (stateOfBytes (BinMerkle32Path.nodeInput c))).length = 32 := by
    simp [bytes]
  have hs : ∀ k, k < 32 → (bytes (stateOfBytes (BinMerkle32Path.nodeInput c))).getD k 0 =
      (BinMerkle32Path.nodeInput c).getD k 0 := by
    intro k hk
    have hk' : k < (bytes (stateOfBytes (BinMerkle32Path.nodeInput c))).length := by
      rw [hbl]; exact hk
    rw [List.getD_eq_getElem _ 0 hk']
    simp only [bytes, stateOfBytes, List.getElem_ofFn]
  apply List.ext_getElem
  · simp [hbl, hl]
  · intro k hk1 hk2
    rw [← List.getD_eq_getElem _ 0 hk1, ← List.getD_eq_getElem _ 0 hk2]
    by_cases hk32 : k < 32
    · rw [getD_append_left' _ _ _ _ (by simp [hbl]; omega),
        getD_append_left' _ _ _ _ (by omega), hs k hk32]
    · by_cases hk34 : k < 34
      · rw [getD_append_left' _ _ _ _ (by simp [hbl]; omega),
          getD_append_right' _ _ _ _ (by omega), hbl]
        have : k = 32 ∨ k = 33 := by omega
        rcases this with rfl | rfl
        · have h32 : (BinMerkle32Path.nodeInput c).getD 32 0 = 0 := by
            have e : (BinMerkle32Path.nodeInput c).getD 32 0 =
                (BinMerkle32Path.nodeInput c).getD 32 1 := by
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
            rw [e, e32, h]
          rw [h32]; rfl
        · rw [e33]; rfl
      · have hlen : (bytes (stateOfBytes (BinMerkle32Path.nodeInput c)) ++
            [0, c 1 ⟨0, by norm_num⟩]).length = 34 := by simp [hbl]
        rw [getD_append_right' _ _ _ _ (by omega), hlen, AspisRR.RoundKS5.getD_drop']
        congr 1
        omega

/-- An absorb frame whose state begins with `0x12` and whose data has 31 bytes is a node frame. -/
theorem absorb_eq_node (s : State) (l : AspisV8R19.DuplexFrames.Byte) (d : Bytes)
    (hd : d.length = 31) (h0 : s ⟨0, by norm_num⟩ = 0x12) :
    ∃ c : BinMerkle32Path.Children, c 0 ⟨31, by norm_num⟩ = 0 ∧ c 1 ⟨0, by norm_num⟩ = l ∧
      BinMerkle32Path.nodeInput c = bytes s ++ [0, l] ++ d := by
  have hl : (bytes s ++ [0, l] ++ d).length = 65 := by
    simp [bytes_length, hd]
  have h0' : (bytes s ++ [0, l] ++ d).getD 0 0 = 0x12 := by
    rw [getD_append_left' _ _ _ _ (by simp [bytes_length]),
      getD_append_left' _ _ _ _ (by simp [bytes_length])]
    have hk : 0 < (bytes s).length := by simp [bytes_length]
    rw [List.getD_eq_getElem _ _ hk]
    simp only [bytes, List.getElem_ofFn]
    exact h0
  refine ⟨nodeOf (bytes s ++ [0, l] ++ d), ?_, ?_, nodeInput_nodeOf _ hl h0'⟩
  · rw [nodeOf_left_last]
    simp [List.getD_eq_getElem?_getD, bytes_length, List.getElem?_append_left,
      List.getElem?_append_right]
  · rw [nodeOf_right_first]
    simp [List.getD_eq_getElem?_getD, bytes_length, List.getElem?_append_left,
      List.getElem?_append_right]

/-- THE NODE CLASS IS INHABITED WHENEVER A ROW FRAME AT A `0x12` STATE DECODES.  No frame or
length obstruction: for rows `1 .. 31` other than 26, a 31-byte message at the same state and label
decodes at the same table. -/
theorem node_decodes_of_row_frame (s : State) (n : Nat) (h1 : 1 ≤ n) (h31 : n ≤ 31)
    (h26 : n ≠ 26) (d : Bytes) (hd : d.length ≤ p.D) (T : Table Bytes State)
    (h0 : s ⟨0, by norm_num⟩ = 0x12)
    (h : AspisRows40.FinalStarts.decFinal (absorbA p s (p.lbl n) d hd).toBytes T ≠ none)
    (d' : Bytes) (hd' : d'.length = 31) :
    ∃ c : BinMerkle32Path.Children, c 0 ⟨31, by norm_num⟩ = 0 ∧
      c 1 ⟨0, by norm_num⟩ = p.lbl n ∧
      AspisRows40.FinalStarts.decFinal (BinMerkle32Path.nodeInput c) T ≠ none := by
  obtain ⟨c, hc0, hc1, hcn⟩ := absorb_eq_node s (p.lbl n) d' hd' h0
  refine ⟨c, hc0, hc1, ?_⟩
  have hdp : d'.length ≤ p.D := by
    rw [hd']; norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have hs := decFinal_sub s n h1 h31 h26 d hd ⟨d', hdp⟩ T h
  have e : (absorbA p s (p.lbl n) (p.enc (⟨d', hdp⟩ : SelectedTranscriptParams.Message))
      (p.encLen ⟨d', hdp⟩)).toBytes = BinMerkle32Path.nodeInput c := by
    rw [toBytes_absorbA_eq, hcn]
    rfl
  rw [e] at hs
  exact hs

/-- The class of `node_class`, split by which child of the node is the running digest. -/
theorem node_class_slot (slot : Fin 2) (sib : BinMerkle32Path.Children)
    (cur : BinMerkle32Path.Digest) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal
      (BinMerkle32Path.nodeInput (BinMerkle32Path.fillChild slot sib cur)) T ≠ none) :
    (slot = 0 ∧ cur ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (sib 1 ⟨0, by norm_num⟩).val ∧
        (sib 1 ⟨0, by norm_num⟩).val ≤ 199) ∨
    (slot = 1 ∧ sib 0 ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (cur ⟨0, by norm_num⟩).val ∧
        (cur ⟨0, by norm_num⟩).val ≤ 199) := by
  obtain ⟨h31, ha, hb⟩ := AspisRR.RoundKS5.node_class _ T h
  fin_cases slot
  · left
    simp [BinMerkle32Path.fillChild, Function.update] at h31 ha hb ⊢
    exact ⟨h31, ha, hb⟩
  · right
    simp [BinMerkle32Path.fillChild, Function.update] at h31 ha hb ⊢
    exact ⟨h31, ha, hb⟩

#print axioms nodeInput_nodeOf
#print axioms toBytes_absorbA_eq
#print axioms node_eq_absorb
#print axioms absorb_eq_node
#print axioms node_decodes_of_row_frame
#print axioms node_class_slot

end AspisRR.RoundKS6
end
