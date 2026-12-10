import E2EPoolCostProofs
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
open AspisX2 Aeneas Aeneas.Std Result ControlFlow Error
open AspisE2E.PoolCost
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3

theorem sim_validate_zero
    (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : self.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots self empty) 0 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.validate_with_empty_roots
  simcost_steps [sim_aspis_statement_pool_v1_incremental_merkle_IncrementalMerkleTreeV1_reconstruct_nonfull_root]
  all_goals first | omega | contradiction

theorem sim0_encode_with_empty_roots
    (self : aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : self.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty)
      (aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots self empty) 0 := by
  unfold C.aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots
    aspis_statement.pool_v1.incremental_merkle.IncrementalMerkleTreeV1.encode_with_empty_roots
  simcost_steps [sim_validate_zero self empty h]
  all_goals first | omega | contradiction | assumption

theorem sim0_encode_lane
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (pair_empty_roots : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : lane.tree.next_leaf_index = 0#u64) :
    SimCost (C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots)
      (aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1 lane pair_empty_roots) 0 := by
  unfold C.aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_lane_state_v1
  simcost_steps [sim0_encode_with_empty_roots lane.tree pair_empty_roots h]
  all_goals first | omega | contradiction | assumption

theorem genesis_state_zero (master : solana_pubkey.Pubkey) (lane_id bump : Std.U8)
    (x : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (h : pair_forest.genesis_lane_state master lane_id bump = Result.ok x) :
    x.tree.next_leaf_index = 0#u64 := by
  unfold pair_forest.genesis_lane_state at h
  obtain ⟨x1, -, h1⟩ := bind_ok_inv' _ _ _ h
  obtain ⟨x2, -, h2⟩ := bind_ok_inv' _ _ _ h1
  obtain ⟨x3, -, h3⟩ := bind_ok_inv' _ _ _ h2
  obtain ⟨x4, -, h4⟩ := bind_ok_inv' _ _ _ h3
  have e := Result.ok_injective h4
  subst e
  rfl

theorem sim_gb_test (expected_master : solana_pubkey.Pubkey)
    (lane_id : Std.U8) (lane_bump : Std.U8) :
    SimCost (C.pair_forest.genesis_lane_image_box_v1 expected_master lane_id lane_bump)
      (pair_forest.genesis_lane_image_box_v1 expected_master lane_id lane_bump) 0 := by
  unfold C.pair_forest.genesis_lane_image_box_v1 pair_forest.genesis_lane_image_box_v1
  refine SimCost.bindV (N1 := 0) (N2 := 0)
    (V := fun x => x.tree.next_leaf_index = 0#u64) (SimCost.lift _) ?_ (fun x hx => ?_) (by omega)
  · intro x hx; exact genesis_state_zero _ _ _ x hx
  · simcost_steps [sim0_encode_lane x _ hx]
    all_goals first | omega | contradiction | assumption
