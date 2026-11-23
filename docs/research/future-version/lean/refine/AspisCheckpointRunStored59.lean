import AspisCheckpointReadWrite59
import contracts.SdkTypeModels_poolPubkeyEq

/-! Round 59, part 4. A successful run of the emitted checkpoint instruction, read to the end: the account written, its key, and the value stored.

`fresh_key59`: with the adopted row `poolPubkeyEq`, success of `plan_fresh_program_pda account program expected bytes` gives `account.key = expected`.
`checkpoint_run_stored59`: from `process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = .ok (.Ok (), out)` and the two array rows (drafts, hypotheses): the master account `ai = accounts[0]` and the checkpoint account `ai1 = accounts[9]` (accounts as
the emitted code reads them); the key of `ai1` is the address `addr` the instruction computed from the decoded master's next checkpoint sequence; the final call wrote the images `planned.checkpoint_image` and `planned.next_master_image` to `ai1` and `ai`;
the checkpoint image is the encoding of `Stored59 G pool deployment bump seq laneSeq` where `Global57` of the decoded lane roots gives `G`, `seq` is the decoded master's next checkpoint sequence and `laneSeq[i]` is lane `i`'s `tree.next_leaf_index`;
the next master image is the encoding of a master with `has_checkpoint = true` and `last_checkpoint_lane_sequences = laneSeq`. What `write_checkpoint_accounts_v1` leaves in the accounts' data is not described here (the write relation of the physical model is not applied). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57
attribute [local instance] Classical.propDecidable

theorem fresh_key59 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (account : solana_account_info.AccountInfo) (program expected : solana_pubkey.Pubkey) (bytes : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (h : processor.plan_fresh_program_pda account program expected bytes = .ok (.Ok prep)) :
    account.key = expected := by
  unfold processor.plan_fresh_program_pda at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv59 _ _ _ h
  by_contra hne
  have e := eqRow account.key expected
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, e, bind_ok] at hb
  simp [hne] at hb
  subst hb
  split at h
  · obtain ⟨pe, _, h⟩ := bind_ok_inv59 _ _ _ h
    simp at h
  · rename_i hf
    exact absurd rfl hf

theorem checkpoint_run_stored59 (eachRef : AspisContracts.CoreArraySliceOps.arrayEachRef59)
    (mapRow : AspisContracts.CoreArraySliceOps.arrayMapPool59) (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r =
      .ok (.Ok (), out)) :
    ∃ (ai ai1 : solana_account_info.AccountInfo) (lanes : Slice solana_account_info.AccountInfo)
      (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (len : Usize)
      (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls : Array LaneState59 8#usize)
      (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8) (laneSeq : Array U64 8#usize)
      (nextMaster : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1),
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
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 nextMaster =
      .ok (.Ok planned.next_master_image) ∧
    nextMaster.has_checkpoint = true ∧ nextMaster.last_checkpoint_lane_sequences = laneSeq := by
  obtain ⟨ai, ai1, lanes, planned, prep, created, len, hai, hai1, hplan, hprep, _, _, hwrite⟩ :=
    checkpoint_run_plan59 inst program accounts data rent r out h
  obtain ⟨mv, ls, G, addr, bump, laneSeq, nm, hm, hl, glob, haddr, hck, hlane, hnm, hnmc, hlast, _, hmk, hck'⟩ :=
    checkpoint_stored59 eachRef mapRow program ai lanes ai1 planned hplan
  have key := fresh_key59 eqRow ai1 program planned.checkpoint _ prep hprep
  rw [hck'] at key
  exact ⟨ai, ai1, lanes, planned, len, mv, ls, G, addr, bump, laneSeq, nm, hai, hai1, key, hmk, hck', hwrite, hm, hl, glob,
    haddr, hck, hlane, hnm, hnmc, hlast⟩

#print axioms fresh_key59
#print axioms checkpoint_run_stored59
end AspisRefine.PoolHash59
end
