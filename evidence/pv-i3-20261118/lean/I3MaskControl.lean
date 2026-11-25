import I3SelectorsPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def maskTail (mask : U16) : U16 := mask &&& U16.wrapping_sub mask 1#u16

theorem maskTail_decreases (mask : U16) (hm : mask≠0#u16) : (maskTail mask).val<mask.val := by
  have positive : 0 < mask.val := by
    by_contra hn
    have he : mask=0#u16 := UScalar.eq_of_val_eq (by simp; omega)
    exact hm he
  have hsub : (U16.wrapping_sub mask 1#u16).val=mask.val-1 := by
    rw [U16.wrapping_sub_val_eq]
    simp only [show (1#u16).val=1 from rfl,UScalar.size_def,UScalarTy.numBits]
    have bound := mask.bv.isLt
    change mask.val<2^16 at bound
    omega
  have hand : (maskTail mask).val≤(U16.wrapping_sub mask 1#u16).val := by
    rw [maskTail,UScalar.val_and]
    exact Nat.and_le_right
  omega

#print axioms maskTail_decreases
end I3
