import CompilerRowMergedBank23
import RegistryChecked10
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pair_trace_rows23 (platform : I1.PlatformWord64) :
    ∃ z, aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS = ok z ∧ z.val = 1024 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS
  have hs : (1#usize <<< 10#i32 : Result Usize) = UScalar.shiftLeft_IScalar (1#usize) (10#i32) := rfl
  refine ⟨usizen9 1024, ?_, usizen9_val 1024 (by omega)⟩
  rw [hs]
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalarTy.Usize_numBits_eq, platform, I1.PlatformWord64]
  apply UScalar.eq_of_val_eq
  rw [usizen9_val 1024 (by omega)]
  have hp : System.Platform.numBits = 64 := platform
  simp [UScalar.val, BitVec.toNat_shiftLeft, hp]

theorem pair_poseidon_blocks23 :
    ∃ z, aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS = ok z ∧ z.val = 54 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS
  have h := usize_add_small10 aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS
    (by simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS])]
  simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS]



theorem pair_poseidon_row_end23 :
    ∃ z, aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END = ok z ∧ z.val = 864 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END
  obtain ⟨b,hb,vb⟩ := pair_poseidon_blocks23
  rw [hb]
  simp only [bind_ok]
  have h := usize_mul_small10 b aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    (by simp [vb,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
  refine ⟨_,h,?_⟩
  rw [usizen9_val _ (by simp [vb,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])]
  simp [vb,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]

theorem pair_value_aux_start23 :
    ∃ z, aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START = ok z ∧ z.val = 960 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END
  obtain ⟨e,he,ve⟩ := pair_poseidon_row_end23
  have hm := usize_mul_small10 aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    (by simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
  have vm : (usizen9 (aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS.val *
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS.val)).val = 96 := by
    rw [usizen9_val _ (by simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])]
    simp [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  simp only [hm,bind_ok,aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START,he]
  have ha := usize_add_small10 e (usizen9 (aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS.val *
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS.val)) (by rw [vm,ve]; omega)
  refine ⟨_,ha,?_⟩
  rw [usizen9_val _ (by rw [vm,ve]; omega),vm,ve]

#print axioms pair_trace_rows23
#print axioms pair_poseidon_row_end23
#print axioms pair_value_aux_start23
end I2
