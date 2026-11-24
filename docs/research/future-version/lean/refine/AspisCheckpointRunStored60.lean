import AspisCheckpointPlanValue60

/-! Round 60, part 2b. `checkpoint_stored59` and `checkpoint_run_stored59` with the whole next master (from `plan_value60`): from a successful run of `process_pair_forest_checkpoint_with_runtime_v1`,
the checkpoint image written is the encoding of `Stored59 G pool deployment bump seq laneSeq` (`seq` the decoded master's next checkpoint sequence), and the master image written is the encoding of
`{ mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq }` where `nx` is the checked successor of `seq`. The proofs are the round 59 proofs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash60
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57 AspisRefine.PoolHash59
attribute [local instance] Classical.propDecidable

theorem checkpoint_stored60 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (ck : solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = .ok (.Ok planned)) :
    ∃ (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls : Array LaneState59 8#usize)
      (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8) (laneSeq : Array U64 8#usize) (nx : U64),
    pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 program master.key lanes = .ok (.Ok ls) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (addr, bump) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1
      (Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq) =
      .ok (.Ok planned.checkpoint_image) ∧
    (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (ls.val[i.val]'(by simp)).tree.next_leaf_index) ∧
    U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
      { mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq } =
      .ok (.Ok planned.next_master_image) ∧
    planned.master = master.key ∧ planned.checkpoint = addr := by
  obtain ⟨mv, ls, G, addr, bump, plan, hm, hl, glob, hplan, g1, b1, s1, m1, nm1, haddr, hck, hnm, hmk, hck'⟩ :=
    plan_stage_rows59 eachRef mapRow program master lanes ck planned h
  obtain ⟨laneSeq, hcv, hlane, hnmc, hlast, hid, nx, hnx, hnmFull⟩ := plan_value60 mv ls G bump plan hplan
  refine ⟨mv, ls, G, addr, bump, laneSeq, nx, hm, hl, glob, haddr, ?_, hlane, hnx, ?_, hmk, hck'⟩
  · simp only [Stored59]
    rw [← hcv]
    exact hck
  · rw [← hnmFull]
    exact hnm

theorem checkpoint_run_stored60 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59) (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r =
      .ok (.Ok (), out)) :
    ∃ (ai ai1 : solana_account_info.AccountInfo) (lanes : Slice solana_account_info.AccountInfo)
      (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (len : Usize)
      (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls : Array LaneState59 8#usize)
      (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8) (laneSeq : Array U64 8#usize) (nx : U64),
    Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok ai ∧
    Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ai1 ∧
    ai1.key = addr ∧ planned.master = ai.key ∧ planned.checkpoint = addr ∧
    pair_forest.write_checkpoint_accounts_v1 ai1 ai len planned.checkpoint_image planned.next_master_image = .ok (.Ok ()) ∧
    pair_forest.decode_checkpoint_master_box_v1 program ai = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 program ai.key lanes = .ok (.Ok ls) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    pair_forest.pool_v1_pair_forest_checkpoint_address program ai.key mv.next_checkpoint_sequence = .ok (addr, bump) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1
      (Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq) =
      .ok (.Ok planned.checkpoint_image) ∧
    (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (ls.val[i.val]'(by simp)).tree.next_leaf_index) ∧
    U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
      { mv with has_checkpoint := true, next_checkpoint_sequence := nx, last_checkpoint_lane_sequences := laneSeq } =
      .ok (.Ok planned.next_master_image) := by
  obtain ⟨ai, ai1, lanes, planned, prep, created, len, hai, hai1, hplan, hprep, _, _, hwrite⟩ :=
    checkpoint_run_plan59 inst program accounts data rent r out h
  obtain ⟨mv, ls, G, addr, bump, laneSeq, nx, hm, hl, glob, haddr, hck, hlane, hnx, hnm, hmk, hck'⟩ :=
    checkpoint_stored60 eachRef mapRow program ai lanes ai1 planned hplan
  have key := fresh_key59 eqRow ai1 program planned.checkpoint _ prep hprep
  rw [hck'] at key
  exact ⟨ai, ai1, lanes, planned, len, mv, ls, G, addr, bump, laneSeq, nx, hai, hai1, key, hmk, hck', hwrite, hm, hl, glob,
    haddr, hck, hlane, hnx, hnm⟩

#print axioms checkpoint_stored60
#print axioms checkpoint_run_stored60
end AspisRefine.PoolHash60
end
