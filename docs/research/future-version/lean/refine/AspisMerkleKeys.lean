import AspisMerkleLeaves
import OraclePortFrozenOrderSlot
import Mathlib.Data.Nat.Bitwise

/-! Scalar key encoding and consecutive-sibling tests. Sorting and the emitted
key-generation loops require their own invariants. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

def packKey (index : U32) (pos : Usize) : U64 :=
  U64.wrapping_shl (core.convert.num.FromU64U32.from index) 8#u32 |||
    UScalar.cast .U64 pos

/-- S1 verifier:10717: widening a u32 leaves room for all eight shifted bits. -/
theorem key_shift_no_wrap (index : U32) :
    (U64.wrapping_shl (core.convert.num.FromU64U32.from index) 8#u32).val =
      index.val * 256 := by
  change ((core.convert.num.FromU64U32.from index).bv <<< (8 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq, Nat.reducePow,
    core.convert.num.FromU64U32.from]
  have hi := index.bv.isLt
  change (index.val * 256) % 2^64 = _
  exact Nat.mod_eq_of_lt (by change index.val < 2^32 at hi; omega)

theorem packKey_val (index : U32) (pos : Usize) (hp : pos.val < 22) :
    (packKey index pos).val = index.val * 256 + pos.val := by
  change (U64.wrapping_shl (core.convert.num.FromU64U32.from index) 8#u32).val |||
    (UScalar.cast .U64 pos).val = _
  rw [key_shift_no_wrap, UScalar.cast_val_eq]
  have hm : pos.val % 2^64 = pos.val := Nat.mod_eq_of_lt (by omega)
  change index.val * 256 ||| pos.val % 2^64 = _
  rw [hm]
  simpa [Nat.mul_comm] using
    (Nat.two_pow_add_eq_or_of_lt (show pos.val < 2^8 by omega) index.val).symm

theorem packKey_order (i j : U32) (a b : Usize)
    (ha : a.val < 22) (hb : b.val < 22) :
    (packKey i a).val ≤ (packKey j b).val ↔
      i.val < j.val ∨ i.val = j.val ∧ a.val ≤ b.val := by
  rw [packKey_val i a ha, packKey_val j b hb]
  omega

/-- Sortedness rules out the odd-index XOR predecessor. -/
theorem sibling_test (i j : U32) (ascending : i.val < j.val) :
    j = i ^^^ 1#u32 ↔ AspisR1.OraclePortFrozenOrder.paired i.val j.val := by
  have eqIff : j = i ^^^ 1#u32 ↔ j.val = (i ^^^ 1#u32).val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  rw [eqIff]
  have hxor : (i ^^^ 1#u32).val = i.val ^^^ 1 := by simp
  have he : Even i.val ↔ i.val % 2 = 0 := Nat.even_iff
  rcases Nat.even_or_odd i.val with even | odd
  · rw [hxor, Nat.xor_one_of_even even]
    simp [AspisR1.OraclePortFrozenOrder.paired, he.mp even]
  · rw [hxor, Nat.xor_one_of_odd odd]
    have hmod : i.val % 2 ≠ 0 := by have ho := Nat.odd_iff.mp odd; omega
    simp [AspisR1.OraclePortFrozenOrder.paired, hmod]
    omega

/-- Decoding the emitted high bits recovers the complete u32 index. -/
theorem key_index (index : U32) (pos : Usize) (hp : pos.val < 22) :
    (UScalar.cast .U32 (U64.wrapping_shr (packKey index pos) 8#u32)).val = index.val := by
  rw [UScalar.cast_val_eq]
  change ((packKey index pos).bv >>> (8 : Nat)).toNat % 2^32 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((packKey index pos).val / 256) % 2^32 = _
  rw [packKey_val index pos hp]
  have hi := index.bv.isLt
  change index.val < 2^32 at hi
  omega

/-- Decoding the emitted low bits recovers the original query position. -/
theorem key_position (index : U32) (pos : Usize) (hp : pos.val < 22) :
    (UScalar.cast .Usize (packKey index pos &&& 255#u64)).val = pos.val := by
  rw [UScalar.cast_val_eq]
  rw [UScalar.val_and]
  change ((packKey index pos).val &&& (2^8-1)) % 2^UScalarTy.Usize.numBits = _
  rw [Nat.and_two_pow_sub_one_eq_mod, packKey_val index pos hp]
  have hb := pos.hSize
  simp only [UScalar.size_def] at hb
  have hm : (index.val*256+pos.val) % 2^8 = pos.val := by omega
  rw [hm, Nat.mod_eq_of_lt hb]

#print axioms key_index
#print axioms key_position

#print axioms key_shift_no_wrap
#print axioms packKey_val
#print axioms packKey_order
#print axioms sibling_test
end AspisRefine.Merkle
