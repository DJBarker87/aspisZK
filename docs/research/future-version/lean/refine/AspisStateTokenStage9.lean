import AspisStateTokenLogs9

/-! Status: target not yet established. Transfer plans tied to root positions.
EntryOwner8 and RuntimeAtomic6 are UNADOPTED, unused. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30

/-- The deposit planner's parsed writable accounts lifted to the root slice. -/
theorem deposit_root_tokens9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (rent : solana_rent.Rent)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count false rent = .ok (.Ok (.Spl p))) :
    ∃ source vaultAccount,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok source ∧
      Slice.index_usize accounts (Usize.wrapping_add start 3#usize) = .ok vaultAccount ∧
      ReadToken9 source ∧ ReadToken9 vaultAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key) := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  simp only [Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok] at h
  accepted_steps h
  all_goals
    have hpe := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective h))
    cases hpe
    cases ‹core.result.Result vault.LegacyDepositTransferPlanV1 solana_program_error.ProgramError› with
    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at *
    | Ok p' =>
      have hp' := core.ops.control_flow.ControlFlow.Continue.inj
        (Result.ok_injective ‹core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok p') = _›)
      cases hp'
      obtain ⟨source,vaultAccount,hs,hv,rs,rv,hw⟩ := deposit_plan_tokens9 metas _ _ _ _ _ _ (by assumption)
      exact ⟨source,vaultAccount,
        (range_account_index accounts _ start _ 1#usize source (by assumption) hs).2,
        (range_account_index accounts _ start _ 3#usize vaultAccount (by assumption) hv).2,
        rs,rv,hw⟩

/-- The terminal withdrawal planner uses the same root-relative token positions
as its computed signed settlement CPI. The private-transfer branch is excluded
by the actual returned `some (.Spl p)`, not by an extra branch premise. -/
theorem withdrawal_root_tokens9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints
      false rent = .ok (.Ok (some (.Spl p)))) :
    ∃ vaultAccount destAccount,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok vaultAccount ∧
      Slice.index_usize accounts (Usize.wrapping_add start 2#usize) = .ok destAccount ∧
      ReadToken9 vaultAccount ∧ ReadToken9 destAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key) := by
  cases hp : request.public with
  | PrivateTransfer payment =>
    simp only [pair_forest.plan_terminal_withdrawal_v1,hp] at h
    simp at h
  | Withdrawal payment =>
    simp only [pair_forest.plan_terminal_withdrawal_v1,hp,Bool.false_eq_true,ite_false,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨tokens,hr,h⟩ := bind_ok_inv _ _ _ h
    pool_take
    pool_try
    pool_take
    pool_take
    obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok planned =>
      have he : planned = p := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch] using h
      subst planned
      obtain ⟨v,d,hv,hd,rv,rd,hw⟩ := withdrawal_plan_tokens9 eqRow metas _ _ _ _ _ _ _ _ hplan
      exact ⟨v,d,
        (range_account_index accounts tokens start _ 1#usize v hr hv).2,
        (range_account_index accounts tokens start _ 2#usize d hr hd).2,rv,rd,hw⟩

/-- Source-derived exclusion for the root's exact accepted deposit plan.
The entry byte interpretation is used only to exclude token keys; the later
transfer may be interpreted on any actual physical predecessor. -/
theorem deposit_root_writable_exclusion9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (rent : solana_rent.Rent)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count false rent = .ok (.Ok (.Spl p))) :
    ∀ key, Fold8.ExistingMarker8 program entry key → ¬ instructionWritable p.instruction key := by
  obtain ⟨s,v,_,_,rs,rv,hw⟩ := deposit_root_tokens9 metas program accounts inputs start count rent p h
  intro key marker writable
  rcases (hw key).mp writable with same | same
  · subst key; exact read_token_not_marker9 entry borrow program s rs marker
  · subst key; exact read_token_not_marker9 entry borrow program v rv marker

/-- The corresponding withdrawal exclusion uses the exact accepted plan. -/
theorem withdrawal_root_writable_exclusion9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints
      false rent = .ok (.Ok (some (.Spl p)))) :
    ∀ key, Fold8.ExistingMarker8 program entry key → ¬ instructionWritable p.instruction key := by
  obtain ⟨v,d,_,_,rv,rd,hw⟩ := withdrawal_root_tokens9 eqRow metas program accounts masterAccount master request start hints rent p h
  intro key marker writable
  rcases (hw key).mp writable with same | same
  · subst key; exact read_token_not_marker9 entry borrow program v rv marker
  · subst key; exact read_token_not_marker9 entry borrow program d rd marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_root_tokens9
#check @withdrawal_root_tokens9
#check @deposit_root_writable_exclusion9
#check @withdrawal_root_writable_exclusion9
#print axioms deposit_root_tokens9
#print axioms withdrawal_root_tokens9
#print axioms deposit_root_writable_exclusion9
#print axioms withdrawal_root_writable_exclusion9
end AspisRefine.State.Fold9
end
