import AspisPoolHashCheckpointWrite4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix18 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_encode4 (c : Checkpoint18) (hm : NonzeroBytes18 c.master)
    (hd : NonzeroBytes18 c.deployment_domain) (root : CanonicalWords11 c.global_root)
    (sequences : ∀ n ∈ c.lane_sequences.val, n.val ≤ 1048576) :
    encode_pool_v1_pair_forest_checkpoint_v1 c = .ok (.Ok (checkpointImage4 c)) := by
  have canonical := canonical_check c.global_root root
  obtain ⟨_,scan,rfl⟩ := spec_result (sequences_loop3 c.lane_sequences sequences 0#usize (by scalar_tac))
  have sequenceScan : any_lane_sequence_above_capacity c.lane_sequences = .ok false := scan
  have hs : encode_pool_v1_pair_forest_checkpoint_v1 c ⦃ fun out => out = .Ok (checkpointImage4 c) ⦄ := by
    unfold encode_pool_v1_pair_forest_checkpoint_v1
    simp only [nonzero_compare3 _ hm,nonzero_compare3 _ hd,bind_ok,Bool.false_eq_true,ite_false,
      canonical,ite_true,sequenceScan,lift]
    unfold POOL_V1_PAIR_FOREST_LANE_COUNT CHECKPOINT_MASTER_OFFSET CHECKPOINT_DOMAIN_OFFSET
      CHECKPOINT_SEQUENCE_OFFSET CHECKPOINT_GLOBAL_ROOT_OFFSET CHECKPOINT_LANE_SEQUENCES_OFFSET
    rw [cast8_3,digest_encoder_returns]
    simp only [lift,bind_ok]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    have header : index_mut_back4 s14 = checkpointPartial4 c 0 (by omega) := by
      apply Aeneas.Std.Array.ext
      simp_all only [Array.set_val_eq]
      simp [-List.reduceReplicate,checkpointPartial4,checkpointHead4,Array.make_val,Array.repeat_val,
        Array.to_slice,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,
        POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC,POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,replicate_set_head3,
        List.take_of_length_le]
    have loopOk := checkpoint_write_loop4 c 0#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at loopOk
    rw [header,loopOk]
    simp only [bind_ok,spec_ok]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms checkpoint_encode4
end AspisRefine.PoolHash4
end
