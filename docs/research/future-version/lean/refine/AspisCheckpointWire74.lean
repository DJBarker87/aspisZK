import AspisCheckpointEntry74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix74
open Aeneas Aeneas.Std AspisX2

def checkpointWire74 : Array U8 8#usize :=
  Array.make 8#usize [65#u8,83#u8,56#u8,67#u8,1#u8,8#u8,1#u8,0#u8]

theorem checkpoint_wire_encoded74 :
    pair_forest.encode_pair_forest_checkpoint_instruction_v1 = .ok checkpointWire74 := by
  unfold pair_forest.encode_pair_forest_checkpoint_instruction_v1 checkpointWire74
  simp [pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_INSTRUCTION_MAGIC,
    instruction.POOL_V1_INSTRUCTION_VERSION,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    Array.index_usize, Array.make, lift, bind_tc_eq, UScalar.cast]
  rfl

theorem checkpoint_wire_decodes74 (row : AspisContracts.CoreArraySliceOps.poolSharedSliceArrayNe74) :
    pair_forest.decode_pair_forest_checkpoint_instruction_v1 (Array.to_slice checkpointWire74) = .ok (.Ok ()) :=
  checkpoint_instruction74 row checkpointWire74 checkpoint_wire_encoded74

#print axioms checkpoint_wire_encoded74
#print axioms checkpoint_wire_decodes74
end AspisRefine.BorrowFix74
end
