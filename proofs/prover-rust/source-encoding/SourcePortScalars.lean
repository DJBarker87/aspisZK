import SourcePortResult
import PlatformWord
import Mathlib.Data.ZMod.Basic
namespace PVSourcePort
open Aeneas Aeneas.Std Result
 theorem wrapping_add_nat {ty} (a b : UScalar ty) :
    (UScalar.wrapping_add a b).val = (a.val + b.val) % (2 ^ ty.numBits) := by
  rw [UScalar.wrapping_add_val_eq, UScalar.size_def]
 theorem wrapping_sub_nat {ty} (a b : UScalar ty) :
    (UScalar.wrapping_sub a b).val =
      (a.val + (2 ^ ty.numBits - b.val)) % (2 ^ ty.numBits) := by
  rw [UScalar.wrapping_sub_val_eq, UScalar.size_def]
 theorem wrapping_mul_nat {ty} (a b : UScalar ty) :
    (UScalar.wrapping_mul a b).val = (a.val * b.val) % (2 ^ ty.numBits) := by
  rw [UScalar.wrapping_mul_val_eq, UScalar.size_def]
 theorem wrapping_shr_nat {ty} (a : UScalar ty) (s : U32) :
    (UScalar.wrapping_shr a s).val = a.val / 2 ^ (s.val % ty.numBits) := by
  change (a.bv.ushiftRight (s.val % ty.numBits)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl
 theorem wrapping_shl_nat {ty} (a : UScalar ty) (s : U32) :
    (UScalar.wrapping_shl a s).val =
      (a.val * 2 ^ (s.val % ty.numBits)) % 2 ^ ty.numBits := by
  change (a.bv <<< (s.val % ty.numBits)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl
 theorem cast_nat {src} (tgt : UScalarTy) (a : UScalar src) :
    (UScalar.cast tgt a).val = a.val % 2 ^ tgt.numBits := UScalar.cast_val_eq tgt a
 theorem usize_add_nat (_PlatformWord64 : PlatformWord) (a b : Usize) :
    (Usize.wrapping_add a b).val = (a.val + b.val) % 2^System.Platform.numBits := by
  simpa [UScalarTy.numBits] using wrapping_add_nat a b
 theorem usize_next (_PlatformWord64 : PlatformWord)
    (a : Usize) (h : a.val + 1 < 2^32) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 :=
  PlatformWord.usize_wrapping_add_one a h
 theorem wrapping_add_zmod {ty} (a b : UScalar ty) :
    ((UScalar.wrapping_add a b).val : ZMod (2^ty.numBits)) =
      (a.val : ZMod (2^ty.numBits)) + b.val := by
  rw [wrapping_add_nat]
  simp
 theorem wrapping_mul_zmod {ty} (a b : UScalar ty) :
    ((UScalar.wrapping_mul a b).val : ZMod (2^ty.numBits)) =
      (a.val : ZMod (2^ty.numBits)) * b.val := by
  rw [wrapping_mul_nat]
  simp
#print axioms wrapping_add_nat
#print axioms wrapping_sub_nat
#print axioms wrapping_mul_nat
#print axioms wrapping_shr_nat
#print axioms wrapping_shl_nat
#print axioms cast_nat
#print axioms usize_add_nat
#print axioms usize_next
#print axioms wrapping_add_zmod
#print axioms wrapping_mul_zmod
end PVSourcePort
