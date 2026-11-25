import TranslatedCells12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem tuple_cells_tagged12 (platform : I1.PlatformWord64) row start count tuple
    (hr : row.val < 1024)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count false = ok tuple) :
    aspis_statement.pool_v1.pair_trace.tuple_cells (UScalar.cast .Usize tuple.row) start count false = ok tuple := by
  have old := h
  rw [legacy_tuple_cells_eq_forest10] at old
  obtain ⟨limbs,hl,he⟩ := tuple_cells_bank row start count false tuple old
  have eq : UScalar.cast .Usize tuple.row = row := by
    rw [he]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
    rw [show row.val % 2^UScalarTy.U16.numBits = row.val by simp only [UScalarTy.numBits]; omega]
    rw [Nat.mod_eq_of_lt (by omega)]
  simpa only [eq] using h

theorem translated_tagged_cells12 (platform : I1.PlatformWord64) row start count original out
    (hr : row.val < 976) (hc : count.val ≤ 16)
    (h : aspis_statement.pool_v1.pair_trace.tuple_cells row start count false = ok original)
    (ht : translate_aux_tuple original = ok out) :
    aspis_statement.pool_v1.pair_trace.tuple_cells (UScalar.cast .Usize out.row) start count false = ok out := by
  have call := translated_cells12 platform row start count original out hr hc h ht
  apply tuple_cells_tagged12 platform _ _ _ _ ?_ call
  rw [shifted_row_val12 platform row hr]
  split_ifs <;> omega

theorem translate_row_val12 original out (hr : original.row.val < 976)
    (h : translate_aux_tuple original = ok out) :
    out.row.val = if 864 ≤ original.row.val then original.row.val+48 else original.row.val := by
  obtain ⟨mapped,hm,rm,lm⟩ := translate_tuple_map12 original
  have eq : mapped = out := Result.ok_injective (hm.symm.trans h)
  subst mapped
  rw [rm]
  split_ifs
  · simp only [U16.wrapping_add,UScalar.wrapping_add_val_eq,UScalar.size_def,UScalarTy.numBits,show (48#u16).val=48 from rfl]
    omega
  · rfl

theorem shifted_literal12 (platform : I1.PlatformWord64) row new
    (hr : row.val < 976)
    (he : new.val = if 864 ≤ row.val then row.val+48 else row.val) : shiftedRow12 row = new := by
  apply UScalar.eq_of_val_eq
  exact (shifted_row_val12 platform row hr).trans he.symm

#print axioms tuple_cells_tagged12
#print axioms translated_tagged_cells12
#print axioms translate_row_val12
#print axioms shifted_literal12
end I2
