import RegistryDimensions10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false

theorem legacy_value_start10 : POOL_V1_PAIR_VALUE_AUX_ROW_START = ok 960#usize := by
  unfold POOL_V1_PAIR_VALUE_AUX_ROW_START POOL_V1_PAIR_PATH_AUX_ROW_END
    POOL_V1_PAIR_PATH_AUX_BLOCKS POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [usize_mul_small10 6#usize 16#usize (by decide),legacy_aux_start10]
  simp only [bind_tc_eq,bind_ok]
  rw [usize_add_small10 _ _ (by simp [usizen9])]
  congr 1

theorem legacy_input_occupancy10 : POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = ok 969#usize := by
  unfold POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW
  rw [legacy_value_start10]
  simp only [bind_tc_eq,bind_ok]
  rw [usize_add_small10 960#usize 9#usize (by decide)]
  congr 1

theorem legacy_output_occupancy10 : POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = ok 970#usize := by
  unfold POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW
  rw [legacy_value_start10]
  simp only [bind_tc_eq,bind_ok]
  rw [usize_add_small10 960#usize 10#usize (by decide)]
  congr 1

#print axioms legacy_value_start10
#print axioms legacy_input_occupancy10
#print axioms legacy_output_occupancy10
end I2
