import CompilerRowPoseidonStmtTotal29a

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Pure canonical product word, independent of the emitted multiplication. -/
def guardProductWord (a b : U32) : U32 :=
  UScalar.ofNatCore ((a.val * b.val) % 2147483647) (by
    have h := Nat.mod_lt (a.val * b.val) (show 0 < 2147483647 by decide)
    change (a.val * b.val) % 2147483647 < 2^32
    omega)

/-- The existing I2 supplier supplies totality even for noncanonical words.
No canonical-input or platform hypothesis is needed for this result equation. -/
theorem guard_product_word_spec (a b : U32) :
    aspis_core.field.M31.mul a b = ok (guardProductWord a b) := by
  obtain ⟨z, hz⟩ := I2.mul_ex29 a b
  have hv := (I2.stmt_mul_val29 a b z hz).1
  have he : z = guardProductWord a b := by
    apply UScalar.eq_of_val_eq
    exact hv
  exact hz.trans (congrArg Result.ok he)

/-- All input and output array failures survive. The arithmetic is specified
as a natural-number modular product, rather than a second emitted computation. -/
theorem guard_scale_cell_step (column : Array aspis_core.field.M31 112#usize)
    (inverse : aspis_core.field.M31) (i : Usize) :
    prover.guard_scale_cell column inverse i = (do
      let m ← Array.index_usize column i
      Array.update column i (guardProductWord m inverse)) := by
  simp only [prover.guard_scale_cell, guard_product_word_spec, bind_ok]

/-- In-range scaling always returns, including noncanonical original inputs. -/
theorem guard_scale_cell_total (column : Array aspis_core.field.M31 112#usize)
    (inverse : aspis_core.field.M31) (i : Usize) (hi : i.val < 112) :
    ∃ out, prover.guard_scale_cell column inverse i = ok out := by
  obtain ⟨m, hm⟩ := I2.idx_ex29 column i hi
  obtain ⟨out, hout⟩ := I2.upd_ex29 column i (guardProductWord m inverse) hi
  exact ⟨out, by rw [guard_scale_cell_step, hm, bind_ok, hout]⟩

/-- Full scaling result, including out-of-range indices, with the exact
written word and all untouched cells represented by the native array set. -/
theorem guard_scale_cell_spec (column : Array aspis_core.field.M31 112#usize)
    (inverse : aspis_core.field.M31) (i : Usize) :
    prover.guard_scale_cell column inverse i =
      if i.val < 112 then
        ok (column.set i (guardProductWord column[i.val]! inverse))
      else fail .arrayOutOfBounds := by
  rw [guard_scale_cell_step]
  by_cases hi : i.val < 112
  · simp only [hi, ite_true]
    rw [I2.idx_ok29 column i hi, bind_ok]
    obtain ⟨out, hout⟩ := I2.upd_ex29 column i (guardProductWord column[i.val]! inverse) hi
    rw [hout]
    exact congrArg Result.ok (I2.update_return_eq_set _ _ _ _ hout)
  · simp only [hi, ite_false]
    have hl : column.val.length = 112 := column.property
    have hn : column.val[i.val]? = none := by
      simp only [List.getElem?_eq_none_iff]
      omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hn, bind_fail]

/-- Raw subtraction uses the source wrapping-word convention on malformed
inputs as well as canonical field words. -/
def guardDifferenceWord (a b : U32) : U32 :=
  let s := U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b
  if s >= aspis_core.field.P then U32.wrapping_sub s aspis_core.field.P else s

theorem guard_difference_word_spec (a b : U32) :
    aspis_core.field.M31.sub a b = ok (guardDifferenceWord a b) := by
  simp only [aspis_core.field.M31.sub, guardDifferenceWord, lift, bind_ok]
  split <;> rfl

/-- Complete elimination-cell result, including raw-word wrapping and index
failure. The exact emitted function is equated with the independent cell formula. -/
theorem guard_subtract_cell_spec (column pivot : Array aspis_core.field.M31 112#usize)
    (factor : aspis_core.field.M31) (i : Usize) :
    prover.guard_subtract_cell column pivot factor i =
      if i.val < 112 then
        ok (column.set i (guardDifferenceWord column[i.val]!
          (guardProductWord factor pivot[i.val]!)))
      else fail .arrayOutOfBounds := by
  simp only [prover.guard_subtract_cell, guard_product_word_spec, guard_difference_word_spec,
    bind_tc_eq, bind_ok]
  by_cases hi : i.val < 112
  · simp only [hi, ite_true]
    rw [I2.idx_ok29 column i hi, bind_ok, I2.idx_ok29 pivot i hi, bind_ok]
    obtain ⟨out, hout⟩ := I2.upd_ex29 column i
      (guardDifferenceWord column[i.val]! (guardProductWord factor pivot[i.val]!)) hi
    rw [hout]
    exact congrArg Result.ok (I2.update_return_eq_set _ _ _ _ hout)
  · simp only [hi, ite_false]
    have hl : column.val.length = 112 := column.property
    have hn : column.val[i.val]? = none := by
      simp only [List.getElem?_eq_none_iff]
      omega
    simp only [Array.index_usize, Array.getElem?_Usize_eq, hn, bind_fail]

#print axioms guard_difference_word_spec
#print axioms guard_subtract_cell_spec
#print axioms guard_product_word_spec
#print axioms guard_scale_cell_spec
#print axioms guard_scale_cell_total
end PTOP.R2L
end
