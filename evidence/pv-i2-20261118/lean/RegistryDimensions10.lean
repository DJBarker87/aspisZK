import RegistryChecked10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false

theorem legacy_aux_start10 : POOL_V1_PAIR_PATH_AUX_ROW_START = ok 864#usize := by
  unfold POOL_V1_PAIR_PATH_AUX_ROW_START POOL_V1_PAIR_POSEIDON_ROW_END
    POOL_V1_PAIR_POSEIDON_BLOCKS POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS
    POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [usize_add_small10 34#usize 20#usize (by decide)]
  simp only [bind_tc_eq,bind_ok]
  rw [usize_mul_small10 _ 16#usize (by simp [usizen9])]
  congr 1

#print axioms legacy_aux_start10
end I2
