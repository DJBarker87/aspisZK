import I3PackedWordBounds
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem u64_wrap_add_small (a b : U64) (h : a.val+b.val<2^64) :
    (U64.wrapping_add a b).val=a.val+b.val := by
  rw [U64.wrapping_add_val_eq]
  simpa only [UScalar.size_def,UScalarTy.numBits] using Nat.mod_eq_of_lt h

theorem u64_wrap_mul_small (a b : U64) (h : a.val*b.val<2^64) :
    (U64.wrapping_mul a b).val=a.val*b.val := by
  rw [U64.wrapping_mul_val_eq]
  simpa only [UScalar.size_def,UScalarTy.numBits] using Nat.mod_eq_of_lt h

theorem u64_wrap_sub_small (a b : U64) (h : b.val≤a.val) :
    (U64.wrapping_sub a b).val=a.val-b.val := by
  have ha := a.bv.isLt
  have hb := b.bv.isLt
  change a.val<2^64 at ha
  change b.val<2^64 at hb
  rw [U64.wrapping_sub_val_eq]
  simp only [UScalar.size_def,UScalarTy.numBits]
  omega

#print axioms u64_wrap_add_small
#print axioms u64_wrap_mul_small
#print axioms u64_wrap_sub_small
end I3
