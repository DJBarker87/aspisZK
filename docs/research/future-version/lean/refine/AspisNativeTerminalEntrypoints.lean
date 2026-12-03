import AspisNativeEntrypoints

/-! Top-level entrypoint Layer-1 theorems for native-SOL terminal operations
against the frozen Pool emission (`pool-native-sol-20261202`):
- `native_withdraw_entrypoint_layer1`: native-SOL withdrawal (no fee) from
  `pair_forest.process_pair_forest_terminal_with_host_v1`.
- `native_transfer_fee_entrypoint_layer1`: native-SOL private transfer with fee from
  `pair_forest.process_pair_forest_terminal_with_host_v1`.
- `native_withdraw_fee_entrypoint_layer1`: native-SOL withdrawal with fee from
  `pair_forest.process_pair_forest_terminal_with_host_v1`.
- `native_private_transfer_no_fee_entrypoint`: native-SOL private transfer with no fee
  (no vault lamport transfer occurs). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2

/-- Unpack `pair_forest.plan_terminal_withdrawal_v1` for a native-SOL withdrawal request. -/
theorem plan_terminal_withdrawal_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (rent : solana_rent.Rent)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hPub : request.public = .Withdrawal pub)
    (h : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
      master request token_start hints true rent = .ok (.Ok wplan)) :
    ∃ (vault_account dest_account : solana_account_info.AccountInfo)
      (destination : solana_pubkey.Pubkey)
      (vbhv : vault.VaultBumpHintsV1)
      (wp : vault.NativeWithdrawalTransferPlanV1),
      wplan = some (.Native wp) ∧
      Slice.index_usize accounts token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints = .ok vbhv ∧
      vault.plan_native_withdrawal_transfer_from_identity_v1 program_id
        master_account.key master.identity vault_account dest_account destination pub.amount
        (some vbhv) rent = .ok (.Ok wp) := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  rw [hPub] at h
  simp only [ite_true] at h
  obtain ⟨ai, hAi, h⟩ := bind_ok_inv _ _ _ h
  simp only [lift, bind_ok] at h
  obtain ⟨ai1, hAi1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨p, hP, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨vbhv, hVbhv, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hEq
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    have hEq : some (pair_forest.TerminalWithdrawalPlanV1.Native val) = wplan :=
      core.result.Result.Ok.inj (ok_inj h)
    exact ⟨ai, ai1, p, vbhv, val, hEq.symm, hAi, hAi1, hP, hVbhv, hR⟩

/-- Unpack `pair_forest.plan_terminal_withdrawal_v1` for a private-transfer request. -/
theorem plan_terminal_withdrawal_private_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (is_native : Bool) (rent : solana_rent.Rent)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (hPub : request.public = .PrivateTransfer pub)
    (h : pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
      master request token_start hints is_native rent = .ok (.Ok wplan)) :
    wplan = none := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  rw [hPub] at h
  exact (core.result.Result.Ok.inj (ok_inj h)).symm

/-- Unpack `pair_forest.plan_terminal_fee_v1` when `is_native = true`. -/
theorem plan_terminal_fee_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (fplan : pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program_id accounts master_account
      master request token_start hints withdrawal true rent = .ok (.Ok fplan)) :
    ∃ (fee_amount : U32) (payoutBytes : Array U8 32#usize)
      (vault_account payout_account : solana_account_info.AccountInfo)
      (payout : solana_pubkey.Pubkey)
      (vbhv : vault.VaultBumpHintsV1)
      (fp : vault.NativeWithdrawalTransferPlanV1),
      fplan = .Native fp ∧
      pair_forest.terminal_fee_v1 request = .ok (fee_amount, payoutBytes) ∧
      Slice.index_usize accounts token_start = .ok vault_account ∧
      Slice.index_usize accounts
        (Std.Usize.wrapping_add token_start (if withdrawal then 2#usize else 1#usize)) =
        .ok payout_account ∧
      solana_pubkey.Pubkey.new_from_array payoutBytes = .ok payout ∧
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints = .ok vbhv ∧
      vault.plan_native_withdrawal_transfer_from_identity_v1 program_id
        master_account.key master.identity vault_account payout_account payout fee_amount
        (some vbhv) rent = .ok (.Ok fp) := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨fee_amount, payoutBytes⟩, hFee, h⟩ := bind_ok_inv _ _ _ h
  simp only [ite_true] at h
  obtain ⟨ai, hAi, h⟩ := bind_ok_inv _ _ _ h
  cases withdrawal with
  | true =>
    simp only [ite_true, lift, bind_ok] at h ⊢
    obtain ⟨ai1, hAi1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, hP, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, hVbhv, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
      cases ok_inj hEq
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      have hEq : pair_forest.TerminalWithdrawalPlanV1.Native val = fplan :=
        core.result.Result.Ok.inj (ok_inj h)
      exact ⟨fee_amount, payoutBytes, ai, ai1, p, vbhv, val, hEq.symm, hFee, hAi, hAi1, hP, hVbhv, hR⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at h ⊢
    obtain ⟨ai1, hAi1, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨p, hP, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨vbhv, hVbhv, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
      cases ok_inj hEq
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      have hEq : pair_forest.TerminalWithdrawalPlanV1.Native val = fplan :=
        core.result.Result.Ok.inj (ok_inj h)
      exact ⟨fee_amount, payoutBytes, ai, ai1, p, vbhv, val, hEq.symm, hFee, hAi, hAi1, hP, hVbhv, hR⟩

/-- Unpack `pair_forest.plan_terminal_fee_after_withdrawal_v1` when `has_fee = false`. -/
theorem plan_terminal_fee_after_no_fee_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal is_native : Bool)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
      master request token_start hints withdrawal false is_native wplan rent = .ok (.Ok fplan)) :
    fplan = none := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  simp only [Bool.false_eq_true, ite_false] at h
  exact (core.result.Result.Ok.inj (ok_inj h)).symm

/-- Unpack `pair_forest.plan_terminal_fee_after_withdrawal_v1` when `has_fee = true`,
`is_native = true`, and `withdrawal_plan = none`. -/
theorem plan_terminal_fee_after_none_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool)
    (fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
      master request token_start hints withdrawal true true none rent = .ok (.Ok fplan)) :
    ∃ (fp : vault.NativeWithdrawalTransferPlanV1),
      fplan = some (.Native fp) ∧
      pair_forest.plan_terminal_fee_v1 program_id accounts master_account
        master request token_start hints withdrawal true rent = .ok (.Ok (.Native fp)) := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  simp only [ite_true] at h
  obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hEq
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    have hEq : some val = fplan := core.result.Result.Ok.inj (ok_inj h)
    obtain ⟨_, _, _, _, _, _, fp, hVal, _⟩ :=
      plan_terminal_fee_native_spec program_id accounts master_account master request
        token_start hints withdrawal rent val hR
    subst hVal
    exact ⟨fp, hEq.symm, hR⟩

/-- Unpack `pair_forest.plan_terminal_fee_after_withdrawal_v1` when `has_fee = true`,
`is_native = true`, `withdrawal = true`, and `withdrawal_plan = some (.Native wplan)`. -/
theorem plan_terminal_fee_after_some_native_spec
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (master_account : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (rent : solana_rent.Rent)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
      master request token_start hints true true true (some (.Native wplan)) rent =
      .ok (.Ok fplan)) :
    ∃ (rawFee fp : vault.NativeWithdrawalTransferPlanV1),
      fplan = some (.Native fp) ∧
      pair_forest.plan_terminal_fee_v1 program_id accounts master_account
        master request token_start hints true true rent = .ok (.Ok (.Native rawFee)) := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  simp only [ite_true] at h
  obtain ⟨r, hR, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases ok_inj hEq
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, _, _, _, _, rawFee, hVal, _⟩ :=
      plan_terminal_fee_native_spec program_id accounts master_account master request
        token_start hints true rent val hR
    subst hVal
    obtain ⟨o1, _, h⟩ := bind_ok_inv _ _ _ h
    cases o1 with
    | none =>
      obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
      cases ok_inj hEq
    | some vMid =>
      obtain ⟨o2, _, h⟩ := bind_ok_inv _ _ _ h
      cases o2 with
      | none =>
        obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
        cases ok_inj hEq
      | some vFinal =>
        obtain ⟨rMin, _, h⟩ := bind_ok_inv _ _ _ h
        by_cases hLt : vFinal < rMin
        · simp only [if_pos hLt] at h
          obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
          cases ok_inj hEq
        · simp only [if_neg hLt] at h
          have hEq : some (pair_forest.TerminalWithdrawalPlanV1.Native
              { rawFee with vault_before := vMid, vault_after := vFinal }) = fplan :=
            core.result.Result.Ok.inj (ok_inj h)
          exact ⟨rawFee, { rawFee with vault_before := vMid, vault_after := vFinal }, hEq.symm, hR⟩

/-- Top-level entrypoint Layer-1 theorem for a native-SOL withdrawal (no fee)
from `pair_forest.process_pair_forest_terminal_with_host_v1`. -/
theorem native_withdraw_entrypoint_layer1
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
      (before acc.key).copied_lamports = lam)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub) ∧ inputs.has_fee = false) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account vault_account dest_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account ∧
      let after := post vault_account dest_account wplan.amount before
      0 < pub.amount.val ∧
      wplan.amount.val = pub.amount.val * NATIVE_SOL_UNIT ∧
      vault_account.key ≠ dest_account.key ∧
      (after vault_account.key).copied_lamports.val + pub.amount.val * NATIVE_SOL_UNIT =
        (before vault_account.key).copied_lamports.val ∧
      (after dest_account.key).copied_lamports.val =
        (before dest_account.key).copied_lamports.val + pub.amount.val * NATIVE_SOL_UNIT ∧
      (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
      (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
      (∀ k, k ≠ vault_account.key → k ≠ dest_account.key → after k = before k) ∧
      rentMin ≤ (after vault_account.key).copied_lamports.val ∧
      (∀ (outstanding : Nat),
        pub.amount.val ≤ outstanding →
        NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
        NativeVaultSolvency program_id rentMin (outstanding - pub.amount.val) (after vault_account.key)) := by
  obtain ⟨inputs, master_account, is_native, layout, wplan, fplan, runtime1, runtime2,
    hLoad, hMaster0, hNat, hWPlan, hFPlan, hSetW, hSetF⟩ :=
    terminal_entrypoint_stages inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := ok_inj (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hNoFee⟩ := hKind inputs hLoad
  obtain ⟨vault_account, dest_account, destination, vbhv, wp, hWpEq, hVIdx, hDIdx, _, _, hPlanW⟩ :=
    plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints rent wplan pub hPub hWPlan
  subst hWpEq
  rw [hNoFee] at hFPlan
  have hFpNone : fplan = none :=
    plan_terminal_fee_after_no_fee_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints inputs.withdrawal true (some (.Native wp))
      fplan rent hFPlan
  subst hFpNone
  have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account dest_account destination pub.amount (some vbhv) rent wp hPlanW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hDBefore, _⟩ := hSpec
  have hL1 := native_withdraw_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account dest_account layout.token_start
    destination pub.amount (some vbhv) rent runtime1 runtime2 wp post before rentMin
    hRow hRentEq hVIdx hDIdx hPlanW hSetW
    (hBeforeSync vault_account wp.vault_before hVBefore)
    (hBeforeSync dest_account wp.destination_before hDBefore)
  exact ⟨inputs, master_account, vault_account, dest_account, layout, pub, wp,
    hLoad, hPub, hMaster0, hVIdx, hDIdx, hL1⟩

/-- Top-level entrypoint Layer-1 theorem for a native-SOL private transfer with fee
from `pair_forest.process_pair_forest_terminal_with_host_v1`. -/
theorem native_transfer_fee_entrypoint_layer1
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
      (before acc.key).copied_lamports = lam)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .PrivateTransfer pub) ∧
      inputs.withdrawal = false ∧ inputs.has_fee = true) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account vault_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      inputs.request.public = .PrivateTransfer pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account ∧
      let after := post vault_account payout_account fplan.amount before
      0 < pub.fee_amount.val ∧
      fplan.amount.val = pub.fee_amount.val * NATIVE_SOL_UNIT ∧
      vault_account.key ≠ payout_account.key ∧
      (after vault_account.key).copied_lamports.val + pub.fee_amount.val * NATIVE_SOL_UNIT =
        (before vault_account.key).copied_lamports.val ∧
      (after payout_account.key).copied_lamports.val =
        (before payout_account.key).copied_lamports.val + pub.fee_amount.val * NATIVE_SOL_UNIT ∧
      (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
      (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
      rentMin ≤ (after vault_account.key).copied_lamports.val ∧
      (∀ (outstanding : Nat),
        pub.fee_amount.val ≤ outstanding →
        NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
        NativeVaultSolvency program_id rentMin (outstanding - pub.fee_amount.val) (after vault_account.key)) := by
  obtain ⟨inputs, master_account, is_native, layout, wplan, fplan, runtime1, runtime2,
    hLoad, hMaster0, hNat, hWPlan, hFPlan, _, hSetF⟩ :=
    terminal_entrypoint_stages inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := ok_inj (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hNotW, hHasFee⟩ := hKind inputs hLoad
  have hWpNone : wplan = none :=
    plan_terminal_withdrawal_private_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints true rent wplan pub hPub hWPlan
  subst hWpNone
  rw [hNotW, hHasFee] at hFPlan
  obtain ⟨fp, hFpEq, hFeePlan⟩ :=
    plan_terminal_fee_after_none_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints false fplan rent hFPlan
  subst hFpEq
  rw [hNotW] at hSetF
  obtain ⟨feeAmt, payoutBytes, vault_account, payout_account, payout, vbhv, fp', hFpEq',
    hTermFee, hVIdx, hPIdx, _, _, hPlanF⟩ :=
    plan_terminal_fee_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints false rent (.Native fp) hFeePlan
  cases hFpEq'
  have hFeeAmtEq : feeAmt = pub.fee_amount := by
    unfold pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    exact (Prod.mk.inj (ok_inj hTermFee)).1.symm
  subst hFeeAmtEq
  have hSpec := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhv) rent fp hPlanF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hVBefore, hPBefore, _⟩ := hSpec
  have hL1 := native_transfer_fee_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account payout_account layout.token_start
    payout pub.fee_amount (some vbhv) rent runtime2 runtimeOut fp post before rentMin
    hRow hRentEq hVIdx hPIdx hPlanF hSetF
    (hBeforeSync vault_account fp.vault_before hVBefore)
    (hBeforeSync payout_account fp.destination_before hPBefore)
  exact ⟨inputs, master_account, vault_account, payout_account, layout, pub, fp,
    hLoad, hPub, hMaster0, hVIdx, hPIdx, hL1⟩

/-- Top-level entrypoint Layer-1 theorem for a native-SOL withdrawal with fee
from `pair_forest.process_pair_forest_terminal_with_host_v1`. -/
theorem native_withdraw_fee_entrypoint_layer1
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (post : TransferLamportsPostState) (before : NativePhysicalState) (rentMin : Nat)
    (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
    (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
    (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
      solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
      (before acc.key).copied_lamports = lam)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hNative : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub) ∧
      inputs.withdrawal = true ∧ inputs.has_fee = true) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (wplan rawFee fplan : vault.NativeWithdrawalTransferPlanV1),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      Slice.index_usize accounts layout.token_start = .ok vault_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account ∧
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account ∧
      ((dest_account.key = payout_account.key →
          (before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) →
        let mid := post vault_account dest_account wplan.amount before
        let after := post vault_account payout_account fplan.amount mid
        0 < pub.amount.val ∧ 0 < pub.fee_amount.val ∧
        wplan.amount.val = pub.amount.val * NATIVE_SOL_UNIT ∧
        fplan.amount.val = pub.fee_amount.val * NATIVE_SOL_UNIT ∧
        (after vault_account.key).copied_lamports.val + (pub.amount.val + pub.fee_amount.val) * NATIVE_SOL_UNIT =
          (before vault_account.key).copied_lamports.val ∧
        (after vault_account.key).copied_owner = (before vault_account.key).copied_owner ∧
        (after vault_account.key).copied_data = (before vault_account.key).copied_data ∧
        rentMin ≤ (after vault_account.key).copied_lamports.val ∧
        (∀ (outstanding : Nat),
          pub.amount.val + pub.fee_amount.val ≤ outstanding →
          NativeVaultSolvency program_id rentMin outstanding (before vault_account.key) →
          NativeVaultSolvency program_id rentMin
            (outstanding - (pub.amount.val + pub.fee_amount.val)) (after vault_account.key))) := by
  obtain ⟨inputs, master_account, is_native, layout, wplan, fplan, runtime1, runtime2,
    hLoad, hMaster0, hNat, hWPlan, hFPlan, hSetW, hSetF⟩ :=
    terminal_entrypoint_stages inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  have hNatTrue : is_native = true := ok_inj (hNat.symm.trans (hNative inputs hLoad))
  subst hNatTrue
  obtain ⟨⟨pub, hPub⟩, hIsW, hHasFee⟩ := hKind inputs hLoad
  obtain ⟨vault_account, dest_account, destination, vbhvW, wp, hWpEq, hVIdx, hDIdx, _, hVbhvW, hPlanW⟩ :=
    plan_terminal_withdrawal_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints rent wplan pub hPub hWPlan
  subst hWpEq
  rw [hIsW, hHasFee] at hFPlan
  obtain ⟨rawFee, fp, hFpEq, hRawFeeLink⟩ :=
    plan_terminal_fee_after_some_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints wp fplan rent hFPlan
  subst hFpEq
  rw [hIsW] at hSetF
  obtain ⟨feeAmt, payoutBytes, vault_account', payout_account, payout, vbhvF, rawFee', hRawEq',
    hTermFee, hVIdx', hPIdx, _, hVbhvF, hPlanRawF⟩ :=
    plan_terminal_fee_native_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints true rent (.Native rawFee) hRawFeeLink
  cases hRawEq'
  have hVaEq : vault_account' = vault_account := ok_inj (hVIdx'.symm.trans hVIdx)
  rw [hVaEq] at hPlanRawF
  have hVbEq : vbhvF = vbhvW := ok_inj (hVbhvF.symm.trans hVbhvW)
  rw [hVbEq] at hPlanRawF
  have hFeeAmtEq : feeAmt = pub.fee_amount := by
    unfold pair_forest.terminal_fee_v1 at hTermFee
    rw [hPub] at hTermFee
    exact (Prod.mk.inj (ok_inj hTermFee)).1.symm
  rw [hFeeAmtEq] at hPlanRawF
  have hSpecW := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account dest_account destination pub.amount (some vbhvW) rent wp hPlanW
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWVBefore, hWDBefore, _⟩ := hSpecW
  have hSpecF := plan_native_withdrawal_spec pkNe pkEq program_id master_account.key
    inputs.master.identity vault_account payout_account payout pub.fee_amount (some vbhvW) rent rawFee hPlanRawF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFPBefore, _⟩ := hSpecF
  refine ⟨inputs, master_account, vault_account, dest_account, payout_account, layout, pub,
    wp, rawFee, fp, hLoad, hPub, hMaster0, hVIdx, hDIdx, hPIdx, ?_⟩
  intro hAliasNoOverflow
  exact native_withdraw_fee_layer1 inst pkNe pkEq program_id master_account.key
    inputs.master.identity accounts master_account vault_account dest_account payout_account
    inputs.master inputs.request layout.token_start destination payout pub.amount pub.fee_amount
    (some vbhvW) inputs.hints rent runtime1 runtime2 runtimeOut wp rawFee fp post before rentMin
    hRow hRentEq hVIdx hDIdx hPIdx hPlanW hPlanRawF hFPlan hRawFeeLink hSetW hSetF
    (hBeforeSync vault_account wp.vault_before hWVBefore)
    (hBeforeSync dest_account wp.destination_before hWDBefore)
    (hBeforeSync payout_account rawFee.destination_before hFPBefore)
    hAliasNoOverflow

/-- Top-level entrypoint theorem for a native-SOL private transfer with no fee:
both withdrawal and fee plans are `none`, so no vault lamport transfer occurs. -/
theorem native_private_transfer_no_fee_entrypoint
    {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
      inst hostInst program_id accounts instruction_data current_slot rent runtime host =
      .ok (.Ok (), runtimeOut, hostOut))
    (hKind : ∀ inputs,
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .PrivateTransfer pub) ∧ inputs.has_fee = false) :
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (master_account : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (runtime1 : R),
      pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master_account
        layout.token_start none = .ok (.Ok (), runtimeOut) := by
  obtain ⟨inputs, master_account, is_native, layout, wplan, fplan, runtime1, runtime2,
    hLoad, hMaster0, _, hWPlan, hFPlan, hSetW, hSetF⟩ :=
    terminal_entrypoint_stages inst hostInst program_id accounts instruction_data current_slot
      rent runtime runtimeOut host hostOut hEntry
  obtain ⟨⟨pub, hPub⟩, hNoFee⟩ := hKind inputs hLoad
  have hWpNone : wplan = none :=
    plan_terminal_withdrawal_private_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints is_native rent wplan pub hPub hWPlan
  subst hWpNone
  rw [hNoFee] at hFPlan
  have hFpNone : fplan = none :=
    plan_terminal_fee_after_no_fee_spec program_id accounts master_account inputs.master
      inputs.request layout.token_start inputs.hints inputs.withdrawal is_native none fplan rent hFPlan
  subst hFpNone
  subst hSetF
  exact ⟨inputs, master_account, layout, runtime1, hLoad, hMaster0, hSetW⟩

#print axioms plan_terminal_withdrawal_native_spec
#print axioms plan_terminal_withdrawal_private_spec
#print axioms plan_terminal_fee_native_spec
#print axioms plan_terminal_fee_after_no_fee_spec
#print axioms plan_terminal_fee_after_none_native_spec
#print axioms plan_terminal_fee_after_some_native_spec
#print axioms native_withdraw_entrypoint_layer1
#print axioms native_transfer_fee_entrypoint_layer1
#print axioms native_withdraw_fee_entrypoint_layer1
#print axioms native_private_transfer_no_fee_entrypoint
end AspisRefine.NativeSol
