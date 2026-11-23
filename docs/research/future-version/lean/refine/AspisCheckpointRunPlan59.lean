import AspisCheckpointPlanStage59

/-! Round 59, part 2d. A successful run of `process_pair_forest_checkpoint_with_runtime_v1` passes through the plan stage and ends in the write of the planned images.

`checkpoint_run_plan59`: from `process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r = .ok (.Ok (), out)`: the master account `ai` is `accounts[0]`, the checkpoint account `ai1` is `accounts[9]`,
`lanes` is the slice range `accounts[1..9]` as the emitted code computes it, the plan call `plan_pair_forest_checkpoint_accounts_v1 program ai lanes ai1` returned `.Ok planned`, the fresh-PDA preparation of `ai1` at
`planned.checkpoint` returned `.Ok prep`, the create call returned `.Ok created` and the final runtime state `out`, the zeroed-length check returned `.Ok len`, and the final call
`write_checkpoint_accounts_v1 ai1 ai len planned.checkpoint_image planned.next_master_image` returned `.Ok ()`. The images written are therefore exactly the ones the plan stage encoded
(`plan_stage59`). The index calls and the range call are shown as the values they returned; nothing about them is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash59
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash57

theorem break_absurd59 {T E F R : Type} (inst : core.convert.From F E) (residual : core.result.Result Never E)
    (rt : R) (x : T) (out : R)
    (h : Aeneas.Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T inst residual)
      (fun r => Result.ok (r, rt)) = .ok (core.result.Result.Ok x, out)) : False := by
  obtain ⟨r, hr, h⟩ := bind_ok_inv59 _ _ _ h
  have he := Result.ok_injective h
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1, _⟩ := he
  subst he1
  exact from_residual_not_ok57 _ _ _ hr

theorem checkpoint_run_plan59 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r out : R)
    (h : pair_forest.process_pair_forest_checkpoint_with_runtime_v1 inst program accounts data rent r =
      .ok (.Ok (), out)) :
    ∃ (ai ai1 : solana_account_info.AccountInfo) (lanes : Slice solana_account_info.AccountInfo)
      (planned : pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : processor.FreshPdaPreparationV1)
      (created : Option account_write.AccountCopyV1) (len : Usize),
    Slice.index_usize accounts pair_forest.FOREST_MASTER_ACCOUNT_INDEX = .ok ai ∧
    Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok ai1 ∧
    pair_forest.plan_pair_forest_checkpoint_accounts_v1 program ai lanes ai1 = .ok (.Ok planned) ∧
    processor.plan_fresh_program_pda ai1 program planned.checkpoint
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES = .ok (.Ok prep) ∧
    pair_forest.create_checkpoint_account_if_needed_v1 inst program accounts planned prep r = .ok (.Ok created, out) ∧
    pair_forest.checkpoint_zeroed_data_len_v1 program ai1 created rent = .ok (.Ok len) ∧
    pair_forest.write_checkpoint_accounts_v1 ai1 ai len planned.checkpoint_image planned.next_master_image =
      .ok (.Ok ()) := by
  unfold pair_forest.process_pair_forest_checkpoint_with_runtime_v1 at h
  obtain ⟨r0, hr0, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  obtain ⟨r1, hr1, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  obtain ⟨r2, hr2, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf2, hcf2, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  obtain ⟨ai, hai, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨lanes, hlanes, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨ai1, hai1, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨ai2, hai2, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨ai3, hai3, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨r3, hr3, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf3, hcf3, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  obtain ⟨r4, hr4, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf4, hcf4, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  rename_i planned
  obtain ⟨r5, hr5, h⟩ := bind_ok_inv59 _ _ _ h
  obtain ⟨cf5, hcf5, h⟩ := bind_ok_inv59 _ _ _ h
  split at h
  swap
  · exact (break_absurd59 _ _ _ _ _ h).elim
  rename_i prep
  obtain ⟨⟨r6, rt1⟩, hr6, h⟩ := bind_ok_inv59 _ _ _ h
  cases r6 with
  | Err err => simp at h
  | Ok created =>
  obtain ⟨r7, hr7, h⟩ := bind_ok_inv59 _ _ _ h
  cases r7 with
  | Err err => simp at h
  | Ok len =>
  obtain ⟨r8, hr8, h⟩ := bind_ok_inv59 _ _ _ h
  have he := Result.ok_injective h
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  subst he1 he2
  exact ⟨ai, ai1, lanes, planned, prep, created, len, hai, hai1, by rw [branch_cont59 _ _ hcf4 _ rfl] at hr4; exact hr4,
    by rw [branch_cont59 _ _ hcf5 _ rfl] at hr5; exact hr5, hr6, hr7, hr8⟩

#print axioms break_absurd59
#print axioms checkpoint_run_plan59
end AspisRefine.PoolHash59
end
