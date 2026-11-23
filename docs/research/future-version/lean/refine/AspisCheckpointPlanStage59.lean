import AspisCheckpointPlan57
import AspisGlobalOk59

/-! Round 59, part 2b. The plan stage of the emitted checkpoint instruction, read from the success of `plan_pair_forest_checkpoint_accounts_v1`.

`plan_stage59`: from `plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = .ok (.Ok planned)` there are the decoded master value `mv`, the eight decoded lane states `ls`, the output `a` of `each_ref`,
the array `roots` returned by `map`, the global root `G`, the checkpoint address and bump `(addr, bump)`, the plan `plan` and a fresh-PDA preparation `prep` with: each emitted call returned exactly that value;
`pool_v1_pair_forest_global_root_v1 roots = .ok G`; `plan_pool_v1_pair_forest_checkpoint_v1 mv ls G bump = .ok (.Ok plan)`; `planned.next_master_image` and `planned.checkpoint_image` are the encodings of `plan.next_master`
and `plan.checkpoint`; `planned.master = master.key`, `planned.checkpoint = addr`, `planned.lane_sequences = plan.checkpoint.lane_sequences`. No external is evaluated and no row is used: `each_ref` and `map` appear as the
values they returned.
`plan_stage_rows59` adds the two array rows (hypotheses): the roots array is the array of the decoded lanes' tree roots, `Global57 (fun i => ls[i].tree.root) G` holds, and the stored checkpoint value has
`global_root = G` (`plan_checkpoint57`), the master's next checkpoint sequence as its sequence, and `lane_sequences` the per-lane `tree.next_leaf_index` in lane order (checked below by `plan_lane_sequence59`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57

abbrev LaneState59 := aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1

theorem branch_cont59 {T E : Type} (r : core.result.Result T E)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T)
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok cf) (v : T)
    (hv : cf = .Continue v) : r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := Result.ok_injective h
    subst hv
    cases this
    rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have := Result.ok_injective h
    subst hv
    cases this

theorem map_err_ok59 {T E F O : Type} (inst : core.ops.function.FnOnce O E F) (r : core.result.Result T E) (o : O)
    (r' : core.result.Result T F) (h : core.result.Result.map_err inst r o = .ok r') (v : T) (hv : r' = .Ok v) :
    r = .Ok v := by
  cases r with
  | Ok x =>
    simp only [core.result.Result.map_err] at h
    have := Result.ok_injective h
    subst hv
    cases this
    rfl
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨m, _, h⟩ := bind_ok_inv59 _ _ _ h
    have := Result.ok_injective h
    subst hv
    cases this

theorem plan_stage59
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (lanes : Slice solana_account_info.AccountInfo) (ck : solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (h : pair_forest.plan_pair_forest_checkpoint_accounts_v1 program master lanes ck = .ok (.Ok planned)) :
    ∃ (mv : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1) (ls a : Array LaneState59 8#usize)
      (roots : Array Digest12 8#usize) (G : Digest12) (addr : solana_pubkey.Pubkey) (bump : U8)
      (plan : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestCheckpointPlanV1)
      (prep : processor.FreshPdaPreparationV1),
    Slice.len lanes = aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT ∧
    pair_forest.decode_checkpoint_master_box_v1 program master = .ok (.Ok mv) ∧
    pair_forest.decode_checkpoint_lanes_box_v1 program master.key lanes = .ok (.Ok ls) ∧
    core.array.Array.each_ref ls = .ok a ∧
    core.array.Array.map
      pair_forest.plan_pair_forest_checkpoint_accounts_v1.closure.Insts.CoreOpsFunctionFnMutTupleShared0PoolV1PairForestLaneStateV1ArrayM318
      a () = .ok roots ∧
    pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok G ∧
    pair_forest.pool_v1_pair_forest_checkpoint_address program master.key mv.next_checkpoint_sequence = .ok (addr, bump) ∧
    aspis_statement.pool_v1.pair_forest_accounts.plan_pool_v1_pair_forest_checkpoint_v1 mv ls G bump = .ok (.Ok plan) ∧
    processor.plan_fresh_program_pda ck program addr
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES = .ok (.Ok prep) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1 plan.next_master =
      .ok (.Ok planned.next_master_image) ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint =
      .ok (.Ok planned.checkpoint_image) ∧
    planned.master = master.key ∧ planned.checkpoint = addr ∧ planned.lane_sequences = plan.checkpoint.lane_sequences := by
  unfold pair_forest.plan_pair_forest_checkpoint_accounts_v1 at h
  dsimp only at h
  split at h
  · split at h <;> simp at h
  rename_i hlen
  obtain ⟨r, hr, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i mv
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i ls
  obtain ⟨a, ha, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨roots, hroots, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨G, hG, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨⟨addr, bump⟩, haddr, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i plan
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i prep
  obtain ⟨r6, hr6, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨r7, hr7, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf5, hcf5, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i img
  obtain ⟨r8, hr8, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨r9, hr9, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf6, hcf6, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact absurd h (from_residual_not_ok57 _ _ _)
  rename_i cimg
  have hr1' := branch_cont59 _ _ hcf1 _ rfl
  have hr2' := branch_cont59 _ _ hcf2 _ rfl
  have hr3' := map_err_ok59 _ _ _ _ hr4 plan (branch_cont59 _ _ hcf3 _ rfl)
  have hr4' := branch_cont59 _ _ hcf4 _ rfl
  have hr6' := map_err_ok59 _ _ _ _ hr7 img (branch_cont59 _ _ hcf5 _ rfl)
  have hr8' := map_err_ok59 _ _ _ _ hr9 cimg (branch_cont59 _ _ hcf6 _ rfl)
  have he := Result.ok_injective h
  injection he with he
  subst he
  have hlen' : Slice.len lanes = aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT := by
    by_contra hne
    exact hlen (by simpa using hne)
  rw [hr1'] at hr1
  rw [hr2'] at hr2
  rw [hr3'] at hr3
  rw [hr4'] at hr5
  rw [hr6'] at hr6
  rw [hr8'] at hr8
  exact ⟨mv, ls, a, roots, G, addr, bump, plan, prep, hlen', hr1, hr2, ha, hroots, hG, haddr, hr3, hr5, hr6, hr8,
    rfl, rfl, rfl⟩

#print axioms plan_stage59
end AspisRefine.PoolHash59
end
