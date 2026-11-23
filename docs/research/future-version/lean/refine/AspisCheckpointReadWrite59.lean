import AspisCheckpointPlanValue59
import AspisCheckpointPlanRows59
import AspisWithdrawOwner56
import AspisDepositClosedGoals12
import contracts.SdkAddressDerivation_poolFind10
import contracts.SdkTypeModels_poolAsRef10

/-! Round 59, part 3. What the emitted checkpoint instruction stores, set against what the round 56 withdrawal reads.

Positive: `same_account59` (the checkpoint account the withdrawal derives from `CheckpointSeeds19` with the stored master bytes, sequence and bump is the address the checkpoint instruction computed:
the adopted rows `poolFind10` and `poolAsRef10`); `read_image59` (a decoded value equal to the stored value has the stored image: the encoder is a function).
`checkpoint_stored59` (the plan stage, run with the two array rows): the global root `G` of the stored value is `Global57` of the decoded lane roots, the value is
`Stored59 G pool deployment bump seq laneSeq` with `laneSeq[i] = lanes[i].tree.next_leaf_index`, and the written image is its encoding.

Negative, against the round 56 tower (`CheckpointValue56`, `MasterValue12`): the master the emitted checkpoint writes has `has_checkpoint = true` (`master_checkpointed_not_M12`), so it is never the value
`MasterValue12 ..` (`has_checkpoint := false`) that `tx_class56_withdrawalV1` fixes as the withdrawal's master; the checkpoint value it stores has `lane_sequences[i] = lanes[i].tree.next_leaf_index`,
so for a lane at index 2 (the tower's `indexTwo`) the stored value is never `CheckpointValue56 g m d b` (`checkpoint_value56_unreachable59`; `CheckpointValue56` has all eight lane sequences 1); and from a master whose
next checkpoint sequence is 0 (as `MasterValue12`) the stored checkpoint sequence is 0, not the 1 of `CheckpointValue56` (`checkpoint_value56_sequence59`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57
open AspisRefine.BorrowFix19 AspisRefine.BorrowFix18

/-- The checkpoint value as the plan stage stores it. -/
def Stored59 (g : Digest12) (master deployment : Array U8 32#usize) (bump : U8) (seq : U64) (laneSeq : Array U64 8#usize) :
    aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointV1 :=
  ⟨bump, master, deployment, seq, g, laneSeq⟩

theorem same_account59 (find : AspisContracts.SdkAddressDerivation.poolFind10)
    (asRef : AspisContracts.SdkTypeModels.poolAsRef10)
    (program masterKey : solana_pubkey.Pubkey) (mb : Array U8 32#usize)
    (hmb : solana_pubkey.Pubkey.to_bytes masterKey = .ok mb) (seq : U64) (addr : solana_pubkey.Pubkey) (bump : U8)
    (haddr : pair_forest.pool_v1_pair_forest_checkpoint_address program masterKey seq = .ok (addr, bump)) :
    solana_pubkey.Pubkey.create_program_address (CheckpointSeeds19 mb seq bump) program = .ok (.Ok addr) := by
  unfold pair_forest.pool_v1_pair_forest_checkpoint_address at haddr
  obtain ⟨s, hs, haddr⟩ := bind_ok_inv59 _ _ _ haddr
  have hs' := asRef masterKey mb hmb
  rw [hs'] at hs
  have hsEq : s = Array.to_slice mb := (Result.ok_injective hs).symm
  subst hsEq
  simp only [Aeneas.Std.lift, bind_ok] at haddr
  exact find _ program addr bump haddr (CheckpointSeeds19 mb seq bump) (by
    simp [CheckpointSeeds19, Array.to_slice, Array.make])

theorem read_image59 (wc stored : Checkpoint18) (c img : Array U8 192#usize)
    (hw : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 wc = .ok (.Ok c))
    (hs : aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 stored = .ok (.Ok img))
    (same : wc = stored) : c = img := by
  subst same
  rw [hw] at hs
  have := Result.ok_injective hs
  injection this

theorem checkpoint_stored59 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (ck : solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = .ok (.Ok planned)) :
    ∃ (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls : Array LaneState59 8#usize)
      (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8) (laneSeq : Array U64 8#usize)
      (nextMaster : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1),
    pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 program master.key lanes = .ok (.Ok ls) ∧
    Global57 (fun i => (ls.val[i.val]'(by simp)).tree.root) G ∧
    pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (addr, bump) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1
      (Stored59 G mv.identity.pool mv.identity.deployment_domain bump mv.next_checkpoint_sequence laneSeq) =
      .ok (.Ok planned.checkpoint_image) ∧
    (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (ls.val[i.val]'(by simp)).tree.next_leaf_index) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 nextMaster =
      .ok (.Ok planned.next_master_image) ∧
    nextMaster.has_checkpoint = true ∧ nextMaster.last_checkpoint_lane_sequences = laneSeq ∧
    nextMaster.identity = mv.identity ∧
    planned.master = master.key ∧ planned.checkpoint = addr := by
  obtain ⟨mv, ls, G, addr, bump, plan, hm, hl, glob, hplan, g1, b1, s1, m1, nm1, haddr, hck, hnm, hmk, hck'⟩ :=
    plan_stage_rows59 eachRef mapRow program master lanes ck planned h
  obtain ⟨laneSeq, hcv, hlane, hnmc, hlast, hid⟩ := plan_value59 mv ls G bump plan hplan
  refine ⟨mv, ls, G, addr, bump, laneSeq, plan.next_master, hm, hl, glob, haddr, ?_, hlane, hnm, hnmc, hlast, hid, hmk, hck'⟩
  simp only [Stored59]
  rw [← hcv]
  exact hck

/-- The master the emitted checkpoint writes is never the round 56 withdrawal master. -/
theorem master_checkpointed_not_M12 (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump0 : U8)
    (nextMaster : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (checkpointed : nextMaster.has_checkpoint = true) :
    nextMaster ≠ MasterValue12 pool mint token deployment registry authority binding asset bump0 := by
  intro h
  rw [h] at checkpointed
  simp [MasterValue12] at checkpointed

/-- The stored checkpoint value of a lane at index 2 is never `CheckpointValue56`. -/
theorem checkpoint_value56_unreachable59 (laneSeq : Array U64 8#usize) (lanes : Array LaneState59 8#usize)
    (lane : Fin 8) (hseq : ∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index)
    (two : (lanes.val[lane.val]'(by simp)).tree.next_leaf_index = 2#u64)
    (g : Digest12) (m d : Array U8 32#usize) (b : U8) (g' : Digest12) (m' d' : Array U8 32#usize) (b' : U8) (seq : U64) :
    Stored59 g' m' d' b' seq laneSeq ≠ BorrowFix56.CheckpointValue56 g m d b := by
  intro h
  have hl : laneSeq = Array.repeat 8#usize (1#u64) := by
    have := congrArg (fun c => c.lane_sequences) h
    simpa [Stored59, BorrowFix56.CheckpointValue56] using this
  have e1 := hseq lane
  rw [two, hl] at e1
  have key : ∀ k : Fin 8, (Array.repeat 8#usize (1#u64)).val[k.val]'(by simp) ≠ 2#u64 := by
    intro k
    fin_cases k <;> decide
  exact key lane e1

/-- From a master whose next checkpoint sequence is 0 the stored checkpoint sequence is 0, not 1. -/
theorem checkpoint_value56_sequence59 (laneSeq : Array U64 8#usize) (g' : Digest12) (m' d' : Array U8 32#usize) (b' : U8)
    (g : Digest12) (m d : Array U8 32#usize) (b : U8) :
    Stored59 g' m' d' b' 0#u64 laneSeq ≠ BorrowFix56.CheckpointValue56 g m d b := by
  intro h
  have := congrArg (fun c => c.checkpoint_sequence) h
  simp [Stored59, BorrowFix56.CheckpointValue56] at this

#print axioms same_account59
#print axioms read_image59
#print axioms checkpoint_stored59
#print axioms master_checkpointed_not_M12
#print axioms checkpoint_value56_unreachable59
#print axioms checkpoint_value56_sequence59
end AspisRefine.PoolHash59
end
