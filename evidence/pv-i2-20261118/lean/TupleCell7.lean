import TupleReturns7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Successful native cell reads, with the exact emitted bank and offset. -/
theorem tuple_cell_return7 trace (bank : PoolV1PairTraceBankV1) (row : U16) (col : U8) offset out
    (shape : I1.BankShape (bankByKind trace.stable.c1 trace.late bank))
    (hc : (UScalar.cast .Usize col).val < 16)
    (hr : (UScalar.cast .Usize row).val < 1024)
    (hadd : aspis_core.field.M31.add
      (((bankByKind trace.stable.c1 trace.late bank)[(UScalar.cast .Usize col).val]!).val[(UScalar.cast .Usize row).val]!) offset = ok out) :
    tuple_limb_value trace (.Cell {bank := bank,cell := {row := row,column := col}} offset) = ok out := by
  have helper (b : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
      (hb : I1.BankShape b) (ha : aspis_core.field.M31.add
        ((b[(UScalar.cast .Usize col).val]!).val[(UScalar.cast .Usize row).val]!) offset = ok out) :
      (do let v ← Array.index_usize b (UScalar.cast .Usize col)
          let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v (UScalar.cast .Usize row)
          aspis_core.field.M31.add m offset) = ok out := by
    obtain ⟨v,hv,_⟩ := spec_return7 _ _ (Array.index_usize_spec b (UScalar.cast .Usize col) (by simpa [Array.length] using hc))
    have ve := index_read _ _ _ hv
    have cm : v ∈ b.val := by
      rw [ve,Array.getElem!_Nat_eq]
      have cb : (UScalar.cast .Usize col).val < b.val.length := by simpa [Array.length] using hc
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem cb)]
      exact List.getElem_mem cb
    have len := (hb v cm).1
    have rb : (UScalar.cast .Usize row).val < v.length := by simpa [alloc.vec.Vec.length,len] using hr
    obtain ⟨m,hm,_⟩ := spec_return7 _ _ (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize row) rb)
    have hm' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31) v (UScalar.cast .Usize row) = ok m := by
      simpa only [alloc.vec.Vec.index_slice_index] using hm
    have me := (vec_index_read v _ m hm').2
    rw [hv]
    simp only [bind_ok]
    rw [hm']
    simp only [bind_ok]
    simpa only [me,ve] using ha
  cases bank <;> simp only [bankByKind] at shape hadd
  · simpa only [tuple_limb_value,lift,bind_ok] using helper trace.stable.c1 shape hadd
  · simpa only [tuple_limb_value,lift,bind_ok] using helper trace.late shape hadd

#print axioms tuple_cell_return7
end I2
