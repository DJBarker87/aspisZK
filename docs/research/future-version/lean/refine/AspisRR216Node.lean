import AspisRR216Anchor
import AspisRR163Tree

/-! Round 216, item 1 (continued): the honest node input.

* `shiftS left`: the state formed by the byte `0x12` followed by the first 31 bytes of `left`.
* `stateOfBytes_nodeAddress`: the first 32 bytes of the node address `0x12 ++ left ++ right` form
  the state `shiftS left`.
* `node_decodes_class` (the decodable byte class): `decFinal (nodeAddress left right) T` decodes
  at some table only if byte 31 of `left` is 0 and byte 0 of `right` lies in `161 .. 199`.
* `node_decodes_anchor`: it decodes at `T` only if some cell of `T` has the answer `shiftS left`.
* `advance_dead`, `challenge_dead`: the duplex advance input `bytes s ++ [2]` and the challenge
  (squeeze) input `bytes s ++ [1]` are rejected at every table.

Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 CanonicalAddressEmbedding

/-- The byte `0x12` followed by the first 31 bytes of `l`, as a state. -/
def shiftS (l : State) : State := fun j =>
  if h : j.val = 0 then (0x12 : AspisV8R19.DuplexFrames.Byte)
  else l ⟨j.val - 1, by have := j.isLt; omega⟩

theorem bytes_getElem? (l : State) (k : Nat) (hk : k < 32) :
    (bytes l)[k]? = some (l ⟨k, hk⟩) := by
  unfold bytes
  rw [List.getElem?_ofFn]
  simp [hk]

theorem nodeAddress_getD_left (l r : State) (k : Nat) (hk : k < 32) (d : AspisV8R19.DuplexFrames.Byte) :
    (AspisRR.Fixed.nodeAddress l r).getD (k + 1) d = l ⟨k, hk⟩ := by
  simp only [AspisRR.Fixed.nodeAddress, List.append_assoc, List.getD_eq_getElem?_getD, List.nil_append,
    List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [bytes_length]; exact hk), bytes_getElem? l k hk]
  rfl

theorem nodeAddress_getD_right (l r : State) (k : Nat) (hk : k < 32) (d : AspisV8R19.DuplexFrames.Byte) :
    (AspisRR.Fixed.nodeAddress l r).getD (34 + k) d = r ⟨k, hk⟩ := by
  have e : 34 + k = (33 + k) + 1 := by omega
  rw [e]
  simp only [AspisRR.Fixed.nodeAddress, List.getD_eq_getElem?_getD, List.nil_append,
    List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by
    simp only [List.length_append,bytes_length,List.length_singleton]; omega)]
  simp only [List.length_append,bytes_length,List.length_singleton,Nat.reduceAdd]
  rw [show 33 + k - 33 = k by omega, bytes_getElem? r k hk]
  rfl

theorem nodeAddress_getD_zero (l r : State) (d : AspisV8R19.DuplexFrames.Byte) :
    (AspisRR.Fixed.nodeAddress l r).getD 0 d = 0x12 := by
  simp [AspisRR.Fixed.nodeAddress]

theorem stateOfBytes_nodeAddress (l r : State) :
    stateOfBytes (AspisRR.Fixed.nodeAddress l r) = shiftS l := by
  funext j
  unfold stateOfBytes shiftS
  by_cases hj : j.val = 0
  · rw [dite_eq_left_of_eq_true (by simp [hj])]
    calc (AspisRR.Fixed.nodeAddress l r).getD j.val 0
        = (AspisRR.Fixed.nodeAddress l r).getD 0 0 := by rw [hj]
      _ = 0x12 := nodeAddress_getD_zero l r 0
  · rw [dite_eq_right_of_eq_false (by simp [hj])]
    obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
    have hk32 : k < 32 := by have := j.isLt; omega
    calc (AspisRR.Fixed.nodeAddress l r).getD j.val 0
        = (AspisRR.Fixed.nodeAddress l r).getD (k + 1) 0 := by rw [hk]
      _ = l ⟨k, hk32⟩ := nodeAddress_getD_left l r k hk32 0
      _ = _ := by congr 1; exact Fin.ext (by simp; omega)

theorem node_not_init (l r : State) : (AspisRR.Fixed.nodeAddress l r).getD 0 0 ≠ 85 := by
  rw [nodeAddress_getD_zero]
  decide

/-- THE DECODABLE CLASS of an honest node input. -/
theorem node_decodes_class (l r : State) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.nodeAddress l r) T ≠ none) :
    l ⟨31, by norm_num⟩ = 0 ∧ 161 ≤ (r ⟨0, by norm_num⟩).val ∧
      (r ⟨0, by norm_num⟩).val ≤ 199 := by
  rcases AspisRR.RoundKS5.decFinal_shape _ T h with h0 | ⟨_, h32, h33a, h33b⟩
  · exfalso
    rw [nodeAddress_getD_zero] at h0
    exact absurd h0 (by decide)
  · have e33 : (AspisRR.Fixed.nodeAddress l r).getD 33 0 = 255 := by
      change (bytes l ++ [255] ++ bytes r).getD 32 0 = 255
      rw [List.append_assoc,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [bytes_length]),bytes_length]
      rfl
    rw [e33] at h33b
    norm_num at h33b

/-- A node input decodes only at a table that holds a cell whose answer is `shiftS left`. -/
theorem node_decodes_anchor (l r : State) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.nodeAddress l r) T ≠ none) :
    ∃ b, T b = some (shiftS l) := by
  have := decFinal_anchor _ T (node_not_init l r) h
  rwa [stateOfBytes_nodeAddress] at this

/-- The duplex advance input is rejected at every table. -/
theorem advance_dead (s : State) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.advanceInput s) T = none := by
  have e : (advanceA BinHonestStartFrames.p s).toBytes = AspisRR.Fixed.advanceInput s := by
    simp only [advanceA, Addr.toBytes_ofBytes]
    rfl
  rw [← e]
  exact AspisRows40.Starts.aspis_advance AspisRows40.FinalByte.fin s T

/-- The challenge (squeeze) input is rejected at every table. -/
theorem challenge_dead (s : State) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.challengeInput s) T = none := by
  have e : (squeezeA BinHonestStartFrames.p s).toBytes = AspisRR.Fixed.challengeInput s := by
    simp only [squeezeA, Addr.toBytes_ofBytes]
    rfl
  rw [← e]
  exact AspisRows40.Starts.aspis_squeeze AspisRows40.FinalByte.fin s T

#print axioms nodeAddress_getD_left
#print axioms nodeAddress_getD_right
#print axioms stateOfBytes_nodeAddress
#print axioms node_not_init
#print axioms node_decodes_class
#print axioms node_decodes_anchor
#print axioms advance_dead
#print axioms challenge_dead
end AspisRR.Round216
end
