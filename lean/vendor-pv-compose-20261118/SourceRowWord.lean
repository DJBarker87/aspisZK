import SourceCells
import SourcePortScalars

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis

theorem row_double_index (word64 : PlatformWord64) (d : Usize) (hd : d.val < 5) :
    (Usize.wrapping_mul 2#usize d).val = 2*d.val := by
  have hs : UScalar.size .Usize = 2^64 := by
    simp [UScalar.size_def,UScalarTy.numBits,word64]
  have h2 : (2#usize).val = 2 := by scalar_tac
  rw [Usize.wrapping_mul_val_eq,hs,h2,Nat.mod_eq_of_lt (by omega)]

theorem row_shift_index (word64 : PlatformWord64) (d : Usize) (hd : d.val < 5) :
    (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d)).val = 2*d.val := by
  rw [PVSourcePort.cast_nat,row_double_index word64 d hd]
  change (2*d.val)%4294967296 = 2*d.val
  exact Nat.mod_eq_of_lt (by omega)

/-- Interpretation of precisely one digit's shifts and two-bit mask.
Only d,t<5 are required; the input word need not be a canonical field word. -/
theorem row_piece_value (word64 : PlatformWord64) (j d t : Usize)
    (hd : d.val < 5) (ht : t.val < 5) :
    (Usize.wrapping_shl
      ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize)
      (UScalar.cast .U32 (Usize.wrapping_mul 2#usize t))).val =
        (j.val/4^d.val%4)*4^t.val := by
  have bits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
  have dpow : 2^(2*d.val) = 4^d.val := Nat.pow_mul 2 2 d.val
  have tpow : 2^(2*t.val) = 4^t.val := Nat.pow_mul 2 2 t.val
  have shr : (Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))).val =
      j.val/4^d.val := by
    unfold Usize.wrapping_shr
    rw [PVSourcePort.wrapping_shr_nat,row_shift_index word64 d hd,bits,
      Nat.mod_eq_of_lt (by omega),dpow]
  have mask : ((Usize.wrapping_shr j (UScalar.cast .U32 (Usize.wrapping_mul 2#usize d))) &&& 3#usize).val =
      j.val/4^d.val%4 := by
    have h3 : (3#usize).val = 3 := by scalar_tac
    have hand : ∀ a b : Usize, (a &&& b).val = a.val &&& b.val :=
      fun a b => BitVec.toNat_and _ _
    rw [hand]
    rw [shr,h3]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have hp : 4^t.val ≤ 256 := Nat.pow_le_pow_of_le (a := 4) (n := t.val) (m := 4) (by omega) (by omega)
  have hm : j.val/4^d.val%4 < 4 := Nat.mod_lt _ (by omega)
  have hsmall : (j.val/4^d.val%4)*4^t.val < 2^64 := by
    calc
      _ ≤ (j.val/4^d.val%4)*256 := Nat.mul_le_mul_left _ hp
      _ < 2^64 := by omega
  unfold Usize.wrapping_shl
  rw [PVSourcePort.wrapping_shl_nat,row_shift_index word64 t ht,bits,
    Nat.mod_eq_of_lt (show 2*t.val < 64 by omega),tpow,mask,Nat.mod_eq_of_lt hsmall]

theorem word_or_val (a b : Usize) : (a ||| b).val = a.val ||| b.val :=
  BitVec.toNat_or _ _

#print axioms row_double_index
#print axioms row_shift_index
#print axioms row_piece_value
#print axioms word_or_val
end PVSim.SourceGuard
