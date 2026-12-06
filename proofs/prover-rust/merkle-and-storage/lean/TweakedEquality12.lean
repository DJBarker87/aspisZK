import TupleValues12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem tweaked_tuple_equal12 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) rt st rf sf tweaked plain
    (hrt : rt.val < 1024) (hrf : rf.val < 1024) (hst : st.val ≤ 8) (hsf : sf.val ≤ 8)
    (ht : aspis_statement.pool_v1.pair_trace.tuple_cells rt st 8#usize true = ok tweaked)
    (hp : aspis_statement.pool_v1.pair_trace.tuple_cells rf sf 8#usize false = ok plain)
    (reads : ∀ k, k<8 → aspis_core.field.M31.add (bankWord9 c (st.val+k) rt.val)
      (tupleOffset9 true k) = ok (bankWord9 c (sf.val+k) rf.val)) :
    ∃ out, tuple_value c.trace tweaked = ok out ∧ tuple_value c.trace plain = ok out := by
  have ht' := ht
  rw [legacy_tuple_cells_eq_forest10] at ht'
  have tr := tuple_cells_read9 platform c hcan rt st true tweaked hrt hst ht'
    (fun k => bankWord9 c (sf.val+k) rf.val) (by
      intro lane hl
      have add := wrap_add_small platform st lane (by omega)
      simpa only [add,bankWord9] using reads lane.val hl)
  have pr := tuple_cells_values12 platform c hcan rf sf 8#usize plain hrf (by decide)
    (by change sf.val+8≤16; omega) hp
  apply tuple_returns_equal9 platform c.trace tweaked plain
    (fun k => if k<8 then bankWord9 c (sf.val+k) rf.val else aspis_core.field.M31.ZERO) tr
  simpa only [show (8#usize).val=8 from rfl] using pr

#print axioms tweaked_tuple_equal12
end I2
