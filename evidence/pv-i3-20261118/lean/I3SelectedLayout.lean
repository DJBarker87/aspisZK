import I3PointClaims
import I3CopyOracleReadback
import I3UsizeLiteralAddition
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem selected_h1_column :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN=ok 26#usize := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_H1_COLUMN
  simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS]
  exact usize_add_literal _ _ _ rfl (by decide)

theorem selected_g_column :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN=ok 27#usize := by
  simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.SELECTED_G_COLUMN,selected_h1_column,bind_ok]
  exact usize_add_literal _ _ _ rfl (by decide)

theorem selected_column_count :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1=ok 28#usize := by
  simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1,
    aspis_statement.pool_v1.pair_forest_semantic_terminal.POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS]
  rw [usize_add_literal 16#usize 10#usize 26#usize rfl (by decide)]
  simp only [bind_ok]
  exact usize_add_literal _ _ _ rfl (by decide)

#print axioms selected_h1_column
#print axioms selected_g_column
#print axioms selected_column_count
end I3
