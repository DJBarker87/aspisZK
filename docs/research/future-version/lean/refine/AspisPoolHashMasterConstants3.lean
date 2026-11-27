import AspisPoolHashMasterShape3

/-! Master header constants and scalar byte shapes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12
open aspis_statement.pool_v1.pair_forest_accounts

 def bindingBytes3 : Array U8 32#usize :=
  Array.make 32#usize
    ([65#u8,83#u8,80#u8,73#u8,83#u8,70#u8,79#u8,82#u8,69#u8,83#u8,84#u8,56#u8,
      2#u8,2#u8,2#u8,8#u8,1#u8,20#u8,1#u8] ++ List.replicate 13 (0#u8)) (by simp)

 theorem cast8_3 : UScalar.cast .U8 (8#usize) = 8#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  decide

 theorem cast20_3 : UScalar.cast .U8 (20#usize) = 20#u8 := by
  apply UScalar.eq_of_val_eq
  simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
  decide

 theorem binding_success3 : POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING = .ok bindingBytes3 := by
  unfold POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING POOL_V1_PAIR_FOREST_LANE_COUNT
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  rw [cast8_3,cast20_3]
  simp only [lift,bind_ok,POOL_V1_PAIR_FOREST_MASTER_VERSION,POOL_V1_PAIR_FOREST_LANE_VERSION,
    POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION]
  rfl

 theorem policy_offset3 : MASTER_POLICY_OFFSET = .ok (208#usize) := by
  unfold MASTER_POLICY_OFFSET MASTER_IDENTITY_OFFSET aspis_statement.pool_v1.format.POOL_V1_IDENTITY_BYTES
  exact AspisRefine.Parser.usize_add_result _ _ _ (by scalar_tac)

 theorem u64_zero_bytes3 : core.num.U64.to_le_bytes (0#u64) = zeroBytes3 (8#usize) := by
  apply Aeneas.Std.Array.ext
  simp [core.num.U64.to_le_bytes,BitVec.toLEBytes,Array.repeat]
  decide

#print axioms cast8_3
#print axioms cast20_3
#print axioms binding_success3
#print axioms policy_offset3
#print axioms u64_zero_bytes3
end AspisRefine.PoolHash3
end
