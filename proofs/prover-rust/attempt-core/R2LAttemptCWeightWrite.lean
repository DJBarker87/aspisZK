import R2LAttemptCIndexed
import R2LAttemptCInactive

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev WeightColumn := Array aspis_core.field.M31 112#usize

/-- A raw write has exactly one bounds check. -/
def weightWrite (column : WeightColumn) (address : Usize)
    (word : aspis_core.field.M31) : Result WeightColumn :=
  if address.val < 112 then ok (column.set address word) else fail .arrayOutOfBounds

theorem weight_write_spec (column : WeightColumn) (address : Usize)
    (word : aspis_core.field.M31) :
    Array.update column address word = weightWrite column address word := by
  by_cases bound : address.val < 112
  · rw [guard_update_ok column address word bound]
    simp only [weightWrite, bound, ite_true]
  · have length : column.val.length = 112 := column.property
    have absent : column.val[address.val]? = none := by
      simp only [List.getElem?_eq_none_iff]; omega
    simp only [Array.update, Array.getElem?_Usize_eq, absent, weightWrite, bound, ite_false]

/-- All four source writes, including malformed wrapping offsets and the first
reached bounds failure. No arithmetic or canonicality premise is used. -/
theorem guard_write_limbs_spec (column : WeightColumn) (address : Usize)
    (value : aspis_core.field.QM31) :
    prover.guard_write_limbs column address value = (do
      let c1 ← weightWrite column address value.c0.a
      let c2 ← weightWrite c1 (Usize.wrapping_add address 1#usize) value.c0.b
      let c3 ← weightWrite c2 (Usize.wrapping_add address 2#usize) value.c1.a
      weightWrite c3 (Usize.wrapping_add address 3#usize) value.c1.b) := by
  simp only [prover.guard_write_limbs, weight_write_spec, lift, bind_ok]

/-- A successor below an arbitrary native upper bound cannot wrap. This avoids
restricting the weight-kind specification to the two ordinary caller limits. -/
theorem usize_successor_below (i limit : Usize) (entered : i.val < limit.val) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have bound : limit.val < Usize.size := by scalar_tac
  rw [Nat.mod_eq_of_lt (by simp; omega)]
  simp

#print axioms weight_write_spec
#print axioms guard_write_limbs_spec
#print axioms usize_successor_below
end PTOP.R2L.C
end
