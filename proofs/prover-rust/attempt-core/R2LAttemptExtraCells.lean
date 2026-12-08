import R2LAttemptGuardPivot

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Full scaling result, including out-of-range indices, with the exact
written word and all untouched cells represented by the native array set. -/
theorem extra_mask_scale_cell_spec (column : Array aspis_core.field.M31 5#usize)
    (inverse : aspis_core.field.M31) (i : Usize) :
    prover.extra_mask_scale_cell column inverse i =
      if i.val < 5 then
        ok (column.set i (guardProductWord column[i.val]! inverse))
      else fail .arrayOutOfBounds := by
  simp only [prover.extra_mask_scale_cell, guard_product_word_spec, bind_ok]
  by_cases hi : i.val < 5
  · simp only [hi, ite_true]
    rw [I2.idx_ok29 column i hi, bind_ok]
    obtain ⟨out, hout⟩ := I2.upd_ex29 column i (guardProductWord column[i.val]! inverse) hi
    rw [hout]
    exact congrArg Result.ok (I2.update_return_eq_set _ _ _ _ hout)
  · simp only [hi, ite_false]
    have hl : column.val.length = 5 := column.property
    have hn : column.val[i.val]? = none := by
      simp only [List.getElem?_eq_none_iff]
      omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hn, bind_fail]

/-- Complete elimination-cell result, including raw-word wrapping and index
failure. The exact emitted function is equated with the independent cell formula. -/
theorem extra_mask_subtract_cell_spec (column pivot : Array aspis_core.field.M31 5#usize)
    (factor : aspis_core.field.M31) (i : Usize) :
    prover.extra_mask_subtract_cell column pivot factor i =
      if i.val < 5 then
        ok (column.set i (guardDifferenceWord column[i.val]!
          (guardProductWord factor pivot[i.val]!)))
      else fail .arrayOutOfBounds := by
  simp only [prover.extra_mask_subtract_cell, guard_product_word_spec, guard_difference_word_spec,
    bind_tc_eq, bind_ok]
  by_cases hi : i.val < 5
  · simp only [hi, ite_true]
    rw [I2.idx_ok29 column i hi, bind_ok, I2.idx_ok29 pivot i hi, bind_ok]
    obtain ⟨out, hout⟩ := I2.upd_ex29 column i
      (guardDifferenceWord column[i.val]! (guardProductWord factor pivot[i.val]!)) hi
    rw [hout]
    exact congrArg Result.ok (I2.update_return_eq_set _ _ _ _ hout)
  · simp only [hi, ite_false]
    have hl : column.val.length = 5 := column.property
    have hn : column.val[i.val]? = none := by
      simp only [List.getElem?_eq_none_iff]
      omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hn, bind_fail]

#print axioms extra_mask_scale_cell_spec
#print axioms extra_mask_subtract_cell_spec
end PTOP.R2L
end
