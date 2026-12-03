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

theorem native_deposit_identity_safe (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (rent : solana_rent.Rent) (p : vault.NativeDepositTransferPlanV1)
    (h : vault.plan_native_deposit_transfer_from_identity_v1 program pool identity accounts amount rent =
      .ok (.Ok p)) : SafeIx p.instruction := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact .inl (.transfer _ _ _ (by assumption))

def SafeDepositPlan (plan : pair_forest.DepositTransferPlanV1) : Prop :=
  match plan with
  | .Spl p => SafeIx p.instruction
  | .Native p => SafeIx p.instruction

private theorem result_ok_of_branch {A E : Type} {r : core.result.Result A E} {a : A}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue a)) : r = .Ok a := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

theorem deposit_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (start count : Usize) (is_native : Bool) (rent : solana_rent.Rent)
    (p : pair_forest.DepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count is_native rent = .ok (.Ok p)) :
    SafeDepositPlan p := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  cases is_native
  · simp only [Bool.false_eq_true, ite_false] at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      exact deposit_identity_safe _ _ _ _ _ _ (by assumption)
  · simp only [ite_true] at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      exact native_deposit_identity_safe _ _ _ _ _ _ _ (by assumption)

theorem adjust_deposit_plan_safe (plan plan1 : pair_forest.DepositTransferPlanV1)
    (upd : Option U64) (hs : SafeDepositPlan plan)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 plan upd = .ok (.Ok plan1)) :
    SafeDepositPlan plan1 := by
  cases plan with
  | Spl p =>
    unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he; exact hs
  | Native p =>
    unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he; exact hs

theorem withdrawal_identity_safe (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) : SafeIx p.instruction := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals exact checked_transfer_safe _ _ _ _ _ _ _ _ _ _ h

def SafePlan (plan : Option pair_forest.TerminalWithdrawalPlanV1) : Prop :=
  ∀ p, plan = some (.Spl p) → SafeIx p.instruction

theorem terminal_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (is_native : Bool) (rent : solana_rent.Rent)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints
      is_native rent = .ok (.Ok plan)) : SafePlan plan := by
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
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal is_native : Bool) (rent : solana_rent.Rent)
    (plan : pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAccount master request start hints
      withdrawal is_native rent = .ok (.Ok plan)) : SafePlan (some plan) := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := core.result.Result.Ok.inj (Result.ok_injective h)
       cases he
       intro p hp
       cases hp
       all_goals exact withdrawal_identity_safe _ _ _ _ _ _ _ _ (by assumption))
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
