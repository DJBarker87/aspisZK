import RegistryTupleTotal10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem registry_tuple_cells_total10 (row start count : Usize) (hc : count.val ≤ 16) tweak :
    ∃ tuple, aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak = ok tuple ∧
      tuple.row = UScalar.cast .U16 row := by
  have total : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak ⦃
      tuple => tuple.row = UScalar.cast .U16 row ⦄ := by
    unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells
    split_ifs <;> simp only [bind_tc_eq,bind_ok]
    all_goals
      apply spec_bind (registry_tuple_loop_total10 row start count hc tweak _ _)
      intro limbs _
      simp [lift,bind_tc_eq,bind_ok,spec_ok]
  exact spec_return7 _ _ total

theorem legacy_tuple_cells_eq_forest10 (row start count : Usize) tweak :
    aspis_statement.pool_v1.pair_trace.tuple_cells row start count tweak =
      aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start count tweak := by
  unfold aspis_statement.pool_v1.pair_trace.tuple_cells
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells bank_for_row
    aspis_statement.pool_v1.pair_trace.tuple_cells_loop
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop
    aspis_statement.pool_v1.pair_trace.tuple_cells_loop.body
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body
  rfl

theorem legacy_tuple_cells_total10 (row start count : Usize) (hc : count.val ≤ 16) tweak :
    ∃ tuple, aspis_statement.pool_v1.pair_trace.tuple_cells row start count tweak = ok tuple ∧
      tuple.row = UScalar.cast .U16 row := by
  rw [legacy_tuple_cells_eq_forest10]
  exact registry_tuple_cells_total10 row start count hc tweak

theorem legacy_aux_tuple_total10 (row start count : Usize) (hc : count.val ≤ 16) :
    ∃ tuple, aux_tuple row start count = ok tuple ∧ tuple.row = UScalar.cast .U16 row := by
  unfold aux_tuple
  exact legacy_tuple_cells_total10 row start count hc false

#print axioms registry_tuple_cells_total10
#print axioms legacy_tuple_cells_eq_forest10
#print axioms legacy_tuple_cells_total10
#print axioms legacy_aux_tuple_total10
end I2
