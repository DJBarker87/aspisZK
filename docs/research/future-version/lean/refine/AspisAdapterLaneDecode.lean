import AspisAdapterDecodeAccounts

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile

/-- Fixed format size, with ordinary bounded usize multiplication/addition. -/
theorem lane_account_bytes : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok 768#usize := by
  rw [POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_HEADER_BYTES,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH, POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
  rw [Parser.usize_mul_result 32#usize 20#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [Parser.usize_add_result 48#usize 640#usize 688#usize (by decide)]
  simp only [bind_ok]
  exact Parser.usize_add_result 80#usize 688#usize 768#usize (by decide)

/-- The source-release decoder uses precisely lane_frontier on its tree suffix
and decoded next index. No frontier is reconstructed from a different image. -/
theorem lane_decoder_frontier (bytes : Slice U8) (lane : PoolV1PairForestLaneStateV1)
    (h : r1_pool_adapter.decode_lane_from_pool_release bytes = .ok (.Ok lane)) :
    ∃ size tree capacity rootBytes,
      POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok size ∧
      Slice.len bytes = size ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        bytes {start := POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES} = .ok tree ∧
      Slice.index_usize bytes 5#usize = .ok lane.lane_id ∧
      Slice.index_usize bytes 72#usize = .ok lane.bump ∧
      POOL_V1_PAIR_CAPACITY = .ok capacity ∧ lane.tree.next_leaf_index ≤ capacity ∧
      aspis_statement.atomic_statement.decode_digest_canonical rootBytes = .ok (.Ok lane.tree.root) ∧
      r1_pool_adapter.lane_frontier tree lane.tree.next_leaf_index = .ok (.Ok lane.tree.frontier) := by
  unfold r1_pool_adapter.decode_lane_from_pool_release at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact ⟨_,_,_,_,(by assumption),
      (by apply UScalar.val_eq_imp; simpa using (show ¬ (Slice.len bytes != _) = true from by assumption)),
      (by assumption),(by assumption),(by assumption),(by assumption),
      le_of_not_gt (by assumption),
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption)⟩

/-- The whole off-length domain is a clean account-data rejection. -/
theorem lane_decoder_wrong_length (bytes : Slice U8) (size : Usize)
    (hs : POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok size)
    (hlen : Slice.len bytes ≠ size) :
    r1_pool_adapter.decode_lane_from_pool_release bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData) := by
  unfold r1_pool_adapter.decode_lane_from_pool_release
  rw [hs]
  simp only [bind_ok]
  rw [ite_eq_left (by simpa using hlen)]

theorem lane_decoder_wrong_length_exact (bytes : Slice U8)
    (hlen : Slice.len bytes ≠ 768#usize) :
    r1_pool_adapter.decode_lane_from_pool_release bytes =
      .ok (.Err solana_program_error.ProgramError.InvalidAccountData) :=
  lane_decoder_wrong_length bytes 768#usize lane_account_bytes hlen

#print axioms lane_account_bytes
#print axioms lane_decoder_wrong_length_exact
#print axioms lane_decoder_frontier
#print axioms lane_decoder_wrong_length
end AspisRefine.Adapter
