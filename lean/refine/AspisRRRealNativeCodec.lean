import R1MixedLeafEncoding
import R1FoldedLeafCodec

/-! Byte 31 of every native leaf payload (C1, C2, folded) is the top byte of a
canonical little-endian M31 limb, hence below 128.  Byte 31 of the payload is
byte 33 of the salted leaf address `0x10 :: tag :: payload ++ salt`, the label
position of an absorb frame.  Codec facts only: nothing here says which bytes
a simulator or prover actually emits. -/
set_option autoImplicit false
namespace AspisRR.RealNativeCodec
open AspisR1 AspisR1.RetainedFieldByteCodec AspisR1.ExactLeafFieldCodec
open AspisR1.MixedLeafEncoding AspisR1.FoldedLeafCodec AspisR1.StrictWideByteCodec
open AspisR1.WideExactLimbCodec

/-- Index into a fixed-width concatenation. -/
theorem getD_flatMap_ofFn {α : Type} (enc : α → List (Fin 256)) (k : Nat)
    (hk : ∀ a, (enc a).length = k) :
    ∀ (n : Nat) (f : Fin n → α) (i : Fin n) (j : Nat), j < k →
      ((List.ofFn f).flatMap enc).getD (k * i.val + j) 0 = (enc (f i)).getD j 0 := by
  intro n
  induction n with
  | zero => intro f i; exact i.elim0
  | succ n ih =>
    intro f i j hj
    rw [List.ofFn_succ, List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hk]; exact hj),
        ← List.getD_eq_getElem?_getD]
    | succ i' =>
      have hle : (enc (f 0)).length ≤ k * (i'.succ).val + j := by
        rw [hk, Fin.val_succ, Nat.mul_succ]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hk]
      have e : k * (i'.succ).val + j - k = k * i'.val + j := by
        rw [Fin.val_succ, Nat.mul_succ]; omega
      rw [e, ← List.getD_eq_getElem?_getD]
      exact ih (fun i => f i.succ) i' j hj

theorem getD_ofFn {n : Nat} (f : Fin n → Fin 256) (i : Nat) (h : i < n) :
    (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h]

/-- The top byte of a canonical M31 word is below 128. -/
theorem m31_top (v : M31Value) : (encodeM31LE v 3).val < 128 := by
  have h := congrArg Fin.val (decodeWordLE_encodeWordLE (m31AsRawWord v))
  have hv : (m31AsRawWord v).val = v.val := rfl
  have hlt := v.isLt
  rw [hv] at h
  simp only [decodeWordLE] at h
  have h3 := (encodeWordLE (m31AsRawWord v) 0).isLt
  unfold encodeM31LE
  norm_num [m31Modulus, rawCandidateCount] at hlt
  omega

theorem qm31_top (l : QM31Limbs) : (encodeQM31LE l 15).val < 128 := by
  have e : encodeQM31LE l 15 = encodeM31LE (l 3) 3 := rfl
  rw [e]
  exact m31_top _

theorem encodeM31_byte3 (x : M31Exact) : ((encodeM31 x).getD 3 0).val < 128 := by
  unfold encodeM31 AspisR1.ListFieldCodec.encodeM31Bytes
  rw [getD_ofFn _ 3 (by norm_num)]
  exact m31_top _

theorem encodeQM31_byte15 (x : QM31Exact) : ((encodeQM31 x).getD 15 0).val < 128 := by
  unfold encodeQM31 AspisR1.ListFieldCodec.encodeQM31Bytes
  rw [getD_ofFn _ 15 (by norm_num)]
  exact qm31_top _

/-- C1 payload (480 bytes): byte 31 is the top byte of the slot-0 coefficient 7. -/
theorem c1_byte31 (c : C1) : ((encodeC1 c).getD 31 0).val < 128 := by
  unfold encodeC1
  have e1 : (31 : Nat) = 120 * (0 : Fin 4).val + 31 := rfl
  rw [e1, getD_flatMap_ofFn encodeC1Slot 120 encodeC1Slot_length 4 c 0 31 (by norm_num)]
  unfold encodeC1Slot
  have hl : 31 < ((List.ofFn (c 0).1).flatMap encodeM31).length := by
    simp [List.length_flatMap, List.length_ofFn, encodeM31_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, ← List.getD_eq_getElem?_getD]
  have e2 : (31 : Nat) = 4 * (7 : Fin 26).val + 3 := rfl
  rw [e2, getD_flatMap_ofFn encodeM31 4 encodeM31_length 26 (c 0).1 7 3 (by norm_num)]
  exact encodeM31_byte3 _

/-- C2 payload (128 bytes): byte 31 is the top byte of limb 3 of slot 0's second QM31. -/
theorem c2_byte31 (c : C2) : ((encodeC2 c).getD 31 0).val < 128 := by
  unfold encodeC2
  have e1 : (31 : Nat) = 32 * (0 : Fin 4).val + 31 := rfl
  rw [e1, getD_flatMap_ofFn encodeC2Slot 32 encodeC2Slot_length 4 c 0 31 (by norm_num)]
  unfold encodeC2Slot
  have e2 : (31 : Nat) = 16 * (1 : Fin 2).val + 15 := rfl
  rw [e2, getD_flatMap_ofFn encodeQM31 16 encodeQM31_length 2 (c 0) 1 15 (by norm_num)]
  exact encodeQM31_byte15 _

/-- Folded payload (128 bytes): byte 31 is the top byte of limb 3 of the high
QM31 of the first wide value. -/
theorem folded_byte31 (v : Folded) : ((encodeFolded v).getD 31 0).val < 128 := by
  unfold encodeFolded AspisR1.FixedWidthDecoder.encode
  have e1 : (31 : Nat) = 32 * (0 : Fin 4).val + 31 := rfl
  rw [e1, getD_flatMap_ofFn encodeWide 32 encodeWide_length 4 v 0 31 (by norm_num)]
  unfold encodeWide
  rw [getD_ofFn _ 31 (by norm_num)]
  have e : encodeWideLE (pairExactEquiv.symm (v 0)) ⟨31, by norm_num⟩ =
      encodeQM31LE (pairExactEquiv.symm (v 0)).2 15 := rfl
  rw [e]
  exact qm31_top _

theorem c1_length (c : C1) : (encodeC1 c).length = 480 := encodeC1_length c
theorem c2_length (c : C2) : (encodeC2 c).length = 128 := encodeC2_length c
theorem folded_length (v : Folded) : (encodeFolded v).length = 128 := encodeFolded_length v

#print axioms getD_flatMap_ofFn
#print axioms m31_top
#print axioms c1_byte31
#print axioms c2_byte31
#print axioms folded_byte31
end AspisRR.RealNativeCodec
