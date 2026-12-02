import AspisVaultTokenOpcodes

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2

theorem deposit_identity_safe (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      .ok (.Ok p)) : SafeIx p.instruction := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    apply transfer_bytes_safe
    · assumption
    · assumption
    · assumption
    · exact .inl (by unfold vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT; rfl)

theorem deposit_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (start count : Usize) (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count = .ok (.Ok p)) :
    SafeIx p.instruction := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  accepted_steps h
  all_goals exact deposit_identity_safe _ _ _ _ _ _ h

theorem withdrawal_identity_safe (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) : SafeIx p.instruction := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals exact checked_transfer_safe _ _ _ _ _ _ _ _ _ _ h

def SafePlan (plan : Option vault.LegacyWithdrawalTransferPlanV1) : Prop :=
  ∀ p, plan = some p → SafeIx p.instruction

theorem terminal_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok plan)) : SafePlan plan := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    intro p hp
    cases hp
    all_goals exact withdrawal_identity_safe _ _ _ _ _ _ _ _ (by assumption)

/-- The fee transfer is built by the same checked vault transfer planner as the
withdrawal, from the statement payout account, so its instruction is safe. -/
theorem terminal_fee_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (withdrawal : Bool)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAccount master request start hints
      withdrawal = .ok (.Ok plan)) : SafeIx plan.instruction := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  accepted_steps h
  all_goals
    first
    | exact withdrawal_identity_safe _ _ _ _ _ _ _ _ h
    | (simp only [bind_ok, Result.ok.injEq, reduceCtorEq,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h)

#check @deposit_identity_safe
#print axioms deposit_identity_safe
#check @deposit_plan_safe
#print axioms deposit_plan_safe
#check @withdrawal_identity_safe
#print axioms withdrawal_identity_safe
#check @terminal_plan_safe
#print axioms terminal_fee_plan_safe
#print axioms terminal_plan_safe
end AspisRefine.Pool.VaultConfig
