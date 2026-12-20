import KeyPasses
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format

def pack (x y : U64) := U64.wrapping_shl x 8#u32 ||| y

def rowCode (q : U32) (i : Usize) :=
  pack (core.convert.num.FromU64U32.from q) (UScalar.cast .U64 i)

def rowFold (k : U64) := pack (U64.wrapping_shr k 10#u32) (k &&& 255#u64)

theorem pack_val (x y : U64) (hx : x.val < 4294967296) (hy : y.val < 256) :
    (pack x y).val = 256*x.val+y.val := by
  have sh : (U64.wrapping_shl x 8#u32).val = x.val <<< 8 := by
    change (x.bv <<< (8:ℕ)).toNat = x.val <<< 8
    rw [BitVec.toNat_shiftLeft]
    change (x.val <<< 8) % 18446744073709551616 = _
    rw [Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    omega
  rw [pack,UScalar.val_or,sh,← Nat.shiftLeft_add_eq_or_of_lt (show y.val < 2^8 from hy),
    Nat.shiftLeft_eq,Nat.mul_comm]

theorem row_code (q : U32) (i : Usize) (hi : i.val < 21) :
    (rowCode q i).val = 256*q.val+i.val := by
  have cast : (UScalar.cast .U64 i).val = i.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show i.val < 18446744073709551616 by omega)
  have e := core.convert.num.FromU64U32.from_val_eq q
  have h := U32.le_max q
  rw [rowCode,pack_val _ _ (by omega) (by omega),cast,e]

theorem row_low (k : U64) : (k &&& 255#u64).val = k.val%256 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod k.val 8

theorem row_fold (k : U64) (q i : ℕ) (eq : k.val = 256*q+i)
    (hq : q < 4294967296) (hi : i < 21) : (rowFold k).val = 256*(q/4)+i := by
  have sh : (U64.wrapping_shr k 10#u32).val = k.val/1024 := by
    change (k.bv.ushiftRight 10).toNat = _
    rw [BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have lo := row_low k
  rw [rowFold,pack_val _ _ (by omega) (by omega),sh,lo]
  omega

theorem unpack_code (k : U64) (q i : ℕ) (eq : k.val = 256*q+i)
    (hq : q < 4294967296) (hi : i < 21) :
    (UScalar.cast .U32 (U64.wrapping_shr k 8#u32)).val = q ∧
    (UScalar.cast .Usize (k &&& 255#u64)).val = i := by
  have sh : (U64.wrapping_shr k 8#u32).val = k.val/256 := by
    change (k.bv.ushiftRight 8).toNat = _
    rw [BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have lo := row_low k
  have lb := UScalar.hSize 21#usize
  rw [UScalar.size_def,UScalar.ofNatCore_val_eq] at lb
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show (U64.wrapping_shr k 8#u32).val < 4294967296 by omega),
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show (k &&& 255#u64).val < 2 ^ UScalarTy.Usize.numBits by omega)]
  constructor <;> omega

#print axioms pack_val
#print axioms row_code
#print axioms row_low
#print axioms row_fold
#print axioms unpack_code
end
end V2.Refine
