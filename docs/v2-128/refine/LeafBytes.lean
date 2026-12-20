import Root
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

-- Ported from AspisParserScalar.lean at 1b85fbcc301.
theorem usize_add_result (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z := by
  change UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1
theorem usize_mul_result (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = .ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

theorem usize_wrapping_add_eq (x y z : Usize) (h : x.val + y.val = z.val) :
    Usize.wrapping_add x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_add_val_eq, h]
  exact Nat.mod_eq_of_lt (UScalar.hSize z)


theorem first_len : C1_LEAF_BYTES = Result.ok 512#usize := by
  unfold C1_LEAF_BYTES C1_POINT_BYTES BASE_COLS F_BYTES
  rw [usize_mul_result _ _ 108#usize (by decide),bind_ok,usize_add_result _ _ 128#usize (by decide),bind_ok,usize_mul_result _ _ 512#usize (by decide)]

theorem second_len : C2_LEAF_BYTES = Result.ok 160#usize := by
  unfold C2_LEAF_BYTES C2_POINT_BYTES F_BYTES
  rw [usize_mul_result _ _ 40#usize (by decide),bind_ok,usize_mul_result _ _ 160#usize (by decide)]

theorem folded_len : FOLDED_LEAF_BYTES = Result.ok 160#usize := by
  unfold FOLDED_LEAF_BYTES G_BYTES
  exact usize_mul_result _ _ _ rfl

theorem fold_offset : batch_leaf_into_f5.FOLD_OFF = Result.ok 736#usize := by
  rw [batch_leaf_into_f5.FOLD_OFF,first_len,bind_ok,second_len,bind_ok]
  rw [usize_add_result _ _ 672#usize (by decide),bind_ok,usize_add_result _ _ 736#usize (by decide)]

theorem leaf_slice (q : Slice U8) (i j : Usize) (h : i.val ≤ j.val) (hj : j.val ≤ q.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      q { start := i, «end» := j } = Result.ok s ∧
      bytes s.val = slice (bytes q.val) i.val (j.val-i.val) := by
  simp [core.slice.index.SliceIndexRangeUsizeSlice.index,Slice.length,List.slice,h,hj,bytes,slice]

theorem key_three (a b c : Slice U8) :
    keyBytes (Array.to_slice (Array.make 3#usize [a,b,c])) =
      bytes a.val ++ bytes b.val ++ bytes c.val := by
  simp [keyBytes]


#print axioms usize_add_result
#print axioms usize_mul_result
#print axioms usize_wrapping_add_eq
#print axioms first_len
#print axioms second_len
#print axioms folded_len
#print axioms fold_offset
#print axioms leaf_slice
#print axioms key_three
end
end V2.Refine
