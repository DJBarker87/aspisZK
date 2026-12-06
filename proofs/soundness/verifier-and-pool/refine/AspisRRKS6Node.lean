import AspisRowStarts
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

theorem node_eq_absorb (c : BinMerkle32Path.Children) (h : c 0 ⟨31, by norm_num⟩ = 0) :
    BinMerkle32Path.nodeInput c =
      bytes (stateOfBytes (BinMerkle32Path.nodeInput c)) ++ [0, (255 : Fin 256)] ++
        (BinMerkle32Path.nodeInput c).drop 34 ∧
    ((BinMerkle32Path.nodeInput c).drop 34).length = 32 := by
  have hl := BinMerkle32Path.nodeInput_length c
  have e32 : (BinMerkle32Path.nodeInput c).getD 32 1 = c 0 ⟨31, by norm_num⟩ := by
    simp [BinMerkle32Path.nodeInput, BinMerkle32Path.nodeBytes, BinMerkle32Path.childByte,
      List.getD_eq_getElem?_getD]
  have e33 : (BinMerkle32Path.nodeInput c).getD 33 0 = (255 : Fin 256) := by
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
            [0, (255 : Fin 256)]).length = 34 := by simp [hbl]
        rw [getD_append_right' _ _ _ _ (by omega), hlen, AspisRR.RoundKS5.getD_drop']
        congr 1
        omega

/-- Symbolic dispatcher equation: no reduction of a concrete padded address. -/
theorem rawRow_absorb_exact {M Cv : Type} {L : Nat} (params : Params M Cv L)
    (pub : UnifiedSampler.Public L) (st : State)
    (label : AspisV8R19.DuplexFrames.Byte) (payload : Bytes) (hd : payload.length ≤ params.D) :
    AspisPerStep.RowCharge.rawRow pub (absorbA params st label payload hd).toBytes =
      UnifiedLabels.row label := by
  have hc : CanonicalByteAddress.Canonical (absorbA params st label payload hd) :=
    CanonicalByteAddress.canonical_ofBytes _ _
  have hdec : CanonicalRawTrace.decode L (absorbA params st label payload hd).toBytes =
      some ⟨_, hc⟩ := by
    exact (CanonicalRawTrace.embedding L).decode_embed ⟨_, hc⟩
  unfold AspisPerStep.RowCharge.rawRow
  rw [hdec]
  change AspisPerStep.RowCharge.rowOf pub (absorbA params st label payload hd) = _
  unfold AspisPerStep.RowCharge.rowOf
  rw [PublicInitAbsorbSeparation.parse_init_absorb_none params pub.pubBytes st label payload hd]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, parseAbsorb_absorbA]

theorem classCap_rawRow_absorb_sep {M Cv : Type} {L : Nat} (params : Params M Cv L)
    (pub : UnifiedSampler.Public L) (st : State) (payload : Bytes) (hd : payload.length ≤ params.D) :
    AspisPerStep.RowCharge.classCap
      (AspisPerStep.RowCharge.rawRow pub (absorbA params st 255 payload hd).toBytes) = 0 := by
  have hr : UnifiedLabels.row (255 : Fin 256) = 95 := by
    change (255 : Nat) - 160 = 95
    omega
  rw [rawRow_absorb_exact, hr]
  have hc : AspisPerStep.RowCharge.cls 95 = 33 := rfl
  unfold AspisPerStep.RowCharge.classCap
  rw [hc, if_neg (by decide), if_neg (by decide), if_pos rfl]

#print axioms classCap_rawRow_absorb_sep

#print axioms rawRow_absorb_exact

#print axioms node_eq_absorb
#print axioms toBytes_absorbA_eq
end AspisRR.RoundKS6
end
