import AspisPoolHashCheckpointEncode4
import AspisPoolHashCheckpointTail4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_decode4 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (c : Checkpoint18) (hm : NonzeroBytes18 c.master) (hd : NonzeroBytes18 c.deployment_domain)
    (root : CanonicalWords11 c.global_root) (sequences : ∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) :
    decode_pool_v1_pair_forest_checkpoint_v1 (Array.to_slice (checkpointImage4 c)) = .ok (.Ok c) := by
  obtain ⟨magic,version,count,encoding,bump,reserved,master,domain,sequence,rootRead⟩ := checkpoint_parts4 c
  obtain ⟨_,scan,rfl⟩ := spec_result (sequences_loop3 c.lane_sequences sequences 0#usize (by scalar_tac))
  have sequenceScan : any_lane_sequence_above_capacity c.lane_sequences = .ok false := scan
  unfold decode_pool_v1_pair_forest_checkpoint_v1
  simp only [array_len12,POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    checkpoint_tail4,zero_byte_scan3,magic,compare_self3 row,version,POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION,count,
    POOL_V1_PAIR_FOREST_LANE_COUNT,cast8_3,encoding,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    reserved,master,domain,sequence,rootRead,copy_array_slice10,core.result.Result.unwrap,
    shared_array_slice2,decode_encoded2 _ root,u64_bytes_roundtrip,bump,
    nonzero_compare3 _ hm,nonzero_compare3 _ hd,lift,bind_ok]
  unfold CHECKPOINT_MASTER_OFFSET CHECKPOINT_DOMAIN_OFFSET CHECKPOINT_SEQUENCE_OFFSET
    CHECKPOINT_GLOBAL_ROOT_OFFSET CHECKPOINT_LANE_SEQUENCES_OFFSET
  simp only [master,domain,sequence,rootRead,copy_array_slice10,core.result.Result.unwrap,
    shared_array_slice2,decode_encoded2 _ root,u64_bytes_roundtrip,bump,
    nonzero_compare3 _ hm,nonzero_compare3 _ hd,bind_ok,Bool.false_eq_true,ite_false,
    checkpoint_sequences4,sequenceScan,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift]

theorem checkpoint_codec4 : CheckpointCodecGoal18 := by
  intro row c hm hd root sequences
  exact ⟨_,checkpoint_encode4 c hm hd root sequences,checkpoint_decode4 row c hm hd root sequences⟩

#print axioms checkpoint_decode4
#print axioms checkpoint_codec4
end AspisRefine.PoolHash4
end
