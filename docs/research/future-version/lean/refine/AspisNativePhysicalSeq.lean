import AspisNativeTerminalEntrypoints
import AspisVaultTransactionSequence13

/-! Layer-2 and sequence solvency theorems for native-SOL pools over physical
observed transactions (`ObservedTransaction13` and `Transactions13`), parallel
to `layer2_all_kinds41` / `layer2_all_kinds_fee31` / `sequence_solvency58` /
`sequence_solvency_fee58` for SPL token pools.

Every transaction class that can appear in a physical sequence is connected
directly to the top-level Pool entrypoints
(`process_pair_forest_deposit_with_runtime_v1`,
`process_pair_forest_terminal_with_host_v1`) or the corrected V2 boundary/runtime rows
(`AccountWriteBoundary.transferLamportsPoolFnV2`,
`SolanaRuntime.nativeVaultOutsideRuleV2`).

Also proves `pool_initialize_dichotomy`, showing that every pool created by
`pair_forest.process_pair_forest_initialize_with_runtime_v1` is either a
native-SOL pool (covered here) or a legacy SPL-token pool (covered by
`sequence_solvency58` / `sequence_solvency_fee58`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2
open AspisRefine.Pool.VaultConfig.Sequence13

/-- Note-unit ledger threading across a list of `(deposited, withdrawn)` pairs
aligned with a physical transaction sequence `ts : List ObservedTransaction13`. -/
def NativeDeltaLedgerThread : List (Nat × Nat) → Nat → Nat → Prop
  | [], cur, final => cur = final
  | (d, w) :: rest, cur, final =>
      w ≤ cur ∧ NativeDeltaLedgerThread rest (cur + d - w) final

def sumDeposited : List (Nat × Nat) → Nat
  | [] => 0
  | (d, _) :: rest => d + sumDeposited rest

def sumWithdrawn : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumWithdrawn rest

/-- Recursive predicate asserting that no instruction or nested cross-program
invocation in an `Execution21` tree invokes `pool`. -/
def executionNoCallTo (pool : solana_pubkey.Pubkey) : AspisRefine.Payment.Execution21 → Prop
  | .atom _ _ => True
  | .call ix _ _ _ _ _ body => ix.program_id ≠ pool ∧ executionNoCallTo pool body
  | .seq first second => executionNoCallTo pool first ∧ executionNoCallTo pool second

/-- Predicate asserting that no root instruction or nested CPI anywhere in a
`Transaction21` invokes `pool`. -/
def txNoCallTo (pool : solana_pubkey.Pubkey) (tx : AspisRefine.Payment.Transaction21) : Prop :=
  ∀ e ∈ tx.instructions, executionNoCallTo pool e

/-- Physical observed-transaction classification for a native-SOL Pool sequence:
1. `nativeDeposit`: committed tx running `process_pair_forest_deposit_with_runtime_v1`
   with `is_native_sol_identity_v1 = .ok true`.
2. `nativeWithdraw`: committed tx running `process_pair_forest_terminal_with_host_v1`
   for a native-SOL withdrawal without fee, under `transferLamportsPoolFnV2`.
3. `nativeTransferFee`: committed tx running `process_pair_forest_terminal_with_host_v1`
   for a native-SOL private transfer with fee, under `transferLamportsPoolFnV2`.
4. `nativeWithdrawFee`: committed tx running `process_pair_forest_terminal_with_host_v1`
   for a native-SOL withdrawal with fee, under `transferLamportsPoolFnV2`.
5. `outsideDonation`: committed foreign tx (with `txNoCallTo program_id t.1`) touching `vaultKey` under
   `SolanaRuntime.nativeVaultOutsideRuleV2` (foreign programs can only add lamports
   and preserve owner and 0-byte data when `0 < before.lamports`).
6. `nonVaultTx`: committed tx that does not modify `vaultKey` (including native
   private transfers with no fee, checkpoints, and unrelated transactions).
7. `failedTx`: aborted tx (`t.1.committed = false`) whose rollback leaves `vaultKey`
   unchanged (a Pool PDA has no private key and cannot sign as fee payer). -/
inductive NativeObservedTxClass
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13) (dep wit : Nat) : Prop where
  | nativeDeposit
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (rent : solana_rent.Rent)
      (runtime runtimeOut : R)
      (hCommitted : t.1.committed = true)
      (hEntry : pair_forest.process_pair_forest_deposit_with_runtime_v1
        inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut))
      (hNative : ∀ inputs,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hDep : ∀ inputs,
        pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        dep = inputs.amount.val)
      (hWit : wit = 0)
      (hPhysical : ∀ (master : solana_account_info.AccountInfo)
          (plan1 : vault.NativeDepositTransferPlanV1) (runtime1 : R)
          (source_after vault_after : account_write.AccountCopyV1)
          (infos : Array solana_account_info.AccountInfo 3#usize) (bump : U8),
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok master →
        vault.pool_v1_native_vault_address program_id master.key = .ok (plan1.vault, bump) →
        inst.invoke_copy_two_v1 runtime1 plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
          .ok (.Ok (source_after, vault_after), runtimeOut) →
        plan1.vault = vaultKey ∧
        (t.1.before vaultKey).copied_lamports = plan1.vault_before ∧
        t.1.after vaultKey = vault_after) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | nativeWithdraw
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hNative : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .Withdrawal pub) ∧ inputs.has_fee = false)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .Withdrawal pub →
        wit = pub.amount.val)
      (hAfter : ∀ (vault_account dest_account : solana_account_info.AccountInfo)
          (layout : pair_forest.PairForestSpendLayoutV1)
          (wplan : vault.NativeWithdrawalTransferPlanV1),
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
        wplan.amount.val = wit * NATIVE_SOL_UNIT →
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account dest_account wplan.amount t.1.before) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | nativeTransferFee
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hNative : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .PrivateTransfer pub) ∧
        inputs.withdrawal = false ∧ inputs.has_fee = true)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .PrivateTransfer pub →
        wit = pub.fee_amount.val)
      (hAfter : ∀ (vault_account payout_account : solana_account_info.AccountInfo)
          (layout : pair_forest.PairForestSpendLayoutV1)
          (fplan : vault.NativeWithdrawalTransferPlanV1),
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payout_account →
        fplan.amount.val = wit * NATIVE_SOL_UNIT →
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account payout_account fplan.amount t.1.before) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | nativeWithdrawFee
      {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (hostInst : pair_forest.PairForestTerminalHostV1 H)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (accounts : Slice solana_account_info.AccountInfo)
      (instruction_data : Slice U8) (current_slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : R) (host hostOut : H)
      (post : TransferLamportsPostState)
      (hCommitted : t.1.committed = true)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hBeforeSync : ∀ (acc : solana_account_info.AccountInfo) (lam : U64),
        solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
        (t.1.before acc.key).copied_lamports = lam)
      (hEntry : pair_forest.process_pair_forest_terminal_with_host_v1
        inst hostInst program_id accounts instruction_data current_slot rent runtime host =
        .ok (.Ok (), runtimeOut, hostOut))
      (hNative : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
      (hKind : ∀ inputs,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        (∃ pub, inputs.request.public = .Withdrawal pub) ∧
        inputs.withdrawal = true ∧ inputs.has_fee = true)
      (hDep : dep = 0)
      (hWit : ∀ inputs pub,
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
        inputs.request.public = .Withdrawal pub →
        wit = pub.amount.val + pub.fee_amount.val)
      (hAfter : ∀ (vault_account dest_account payout_account : solana_account_info.AccountInfo)
          (layout : pair_forest.PairForestSpendLayoutV1)
          (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
          (wplan fplan : vault.NativeWithdrawalTransferPlanV1),
        Slice.index_usize accounts layout.token_start = .ok vault_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
        Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payout_account →
        (dest_account.key = payout_account.key →
          (t.1.before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
        vault_account.key = vaultKey ∧
        t.1.after = post vault_account payout_account fplan.amount
          (post vault_account dest_account wplan.amount t.1.before)) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | outsideDonation
      (hCommitted : t.1.committed = true)
      (hNoPool : txNoCallTo program_id t.1)
      (hRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
        program_id vaultKey t.1.committed (txNoCallTo program_id t.1) t.1.before t.1.after)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | nonVaultTx
      (hCommitted : t.1.committed = true)
      (hUnchanged : t.1.after vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit
  | failedTx
      (hAborted : t.1.committed = false)
      (hRollback : t.1.rolledBack vaultKey = t.1.before vaultKey)
      (hDep : dep = 0)
      (hWit : wit = 0) :
      NativeObservedTxClass program_id vaultKey rentMin t dep wit

/-- Layer-2 single-transaction solvency theorem for native-SOL pools across all
seven physical observed-transaction classes (`nativeDeposit`, `nativeWithdraw`,
`nativeTransferFee`, `nativeWithdrawFee`, `outsideDonation`, `nonVaultTx`, `failedTx`). -/
theorem native_layer2_all_kinds
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin outstanding dep wit : Nat)
    (t : ObservedTransaction13)
    (hRentPos : 0 < rentMin)
    (hCls : NativeObservedTxClass program_id vaultKey rentMin t dep wit)
    (hInv : NativeVaultSolvency program_id rentMin outstanding (t.1.before vaultKey))
    (hWitLe : wit ≤ outstanding) :
    NativeVaultSolvency program_id rentMin (outstanding + dep - wit) (t.1.after vaultKey) ∧
    (t.1.before vaultKey).copied_lamports.val + dep * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + wit * NATIVE_SOL_UNIT := by
  cases hCls with
  | nativeDeposit inst pkNe vecEmpty accounts instruction_data rent runtime runtimeOut
      _ hEntry hNative hDep hWit hPhysical =>
    obtain ⟨inputs, master, plan1, runtime1, source_after, vault_after, infos, bump, _,
      hLoad, hMaster, hAddr, _, _, _, _, hCpi, _, hVAdd, _, hSolv⟩ :=
      native_deposit_entrypoint_layer1 inst pkNe vecEmpty program_id accounts instruction_data
        rent runtime runtimeOut hEntry hNative
    obtain ⟨_, hBeforeV, hAfterV⟩ :=
      hPhysical master plan1 runtime1 source_after vault_after infos bump hMaster hAddr hCpi
    have hDepEq := hDep inputs hLoad
    rw [hDepEq, hWit, Nat.sub_zero, hAfterV]
    refine ⟨hSolv rentMin outstanding (t.1.before vaultKey) hBeforeV hInv, ?_⟩
    rw [hBeforeV, Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdraw inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, layout, pub, wplan,
      hLoad, hPub, _, hVIdx, hDIdx, _, hWAmt, _, hDeb, _, _, _, _, _, hSolv⟩ :=
      native_withdraw_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hWAmtWit : wplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hWAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter vault_account dest_account layout wplan hVIdx hDIdx hWAmtWit
    rw [hDep, Nat.add_zero, hWitEq, hAfterEq, ← hVK]
    refine ⟨hSolv outstanding (by omega) (by rw [hVK]; exact hInv), ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeTransferFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, payout_account, layout, pub, fplan,
      hLoad, hPub, _, hVIdx, hPIdx, _, hFAmt, _, hDeb, _, _, _, _, hSolv⟩ :=
      native_transfer_fee_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hFAmtWit : fplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hFAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter vault_account payout_account layout fplan hVIdx hPIdx hFAmtWit
    rw [hDep, Nat.add_zero, hWitEq, hAfterEq, ← hVK]
    refine ⟨hSolv outstanding (by omega) (by rw [hVK]; exact hInv), ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdrawFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, payout_account, layout, pub,
      wplan, rawFee, fplan, hLoad, hPub, _, hVIdx, hDIdx, hPIdx, hBody⟩ :=
      native_withdraw_fee_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    obtain ⟨hAlias, hVK, hAfterEq⟩ :=
      hAfter vault_account dest_account payout_account layout pub wplan fplan hVIdx hDIdx hPIdx
    obtain ⟨_, _, _, _, hDeb, _, _, _, hSolv⟩ := hBody hAlias
    rw [hDep, Nat.add_zero, hWitEq, hAfterEq, ← hVK]
    refine ⟨hSolv outstanding (by omega) (by rw [hVK]; exact hInv), ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | outsideDonation hCommitted hNoPool hRule hDep hWit =>
    have hPos : 0 < (t.1.before vaultKey).copied_lamports.val := by have := hInv.2; omega
    obtain ⟨hOwnAfter, hDataAfter, hLamLe⟩ := hRule hCommitted hNoPool hInv.1.1 hInv.1.2 hPos
    rw [hDep, hWit, Nat.add_zero, Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨⟨hOwnAfter, hDataAfter⟩, Nat.le_trans hInv.2 hLamLe⟩, hLamLe⟩
  | nonVaultTx _ hUnchanged hDep hWit =>
    rw [hDep, hWit, Nat.add_zero, Nat.sub_zero, hUnchanged, Nat.zero_mul, Nat.add_zero]
    exact ⟨hInv, Nat.le_refl _⟩
  | failedTx hAborted hRollback hDep hWit =>
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      unfold AspisRefine.Payment.Transaction21.after
      rw [hAborted]
      exact hRollback
    rw [hDep, hWit, Nat.add_zero, Nat.sub_zero, hAfterEq, Nat.zero_mul, Nat.add_zero]
    exact ⟨hInv, Nat.le_refl _⟩

/-- Inductive physical-sequence solvency theorem from an arbitrary starting `startOut`. -/
theorem native_physical_sequence_solvency_from
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState)
    (startOut finalOut : Nat)
    (hRentPos : 0 < rentMin)
    (hThread : Transactions13 ts before after)
    (hLedger : NativeDeltaLedgerThread deltas startOut finalOut)
    (hClasses : List.Forall₂ (fun t dw => NativeObservedTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas)
    (hStartInv : NativeVaultSolvency program_id rentMin startOut (before vaultKey)) :
    NativeVaultSolvency program_id rentMin finalOut (after vaultKey) ∧
    finalOut + sumWithdrawn deltas = startOut + sumDeposited deltas ∧
    (before vaultKey).copied_lamports.val + sumDeposited deltas * NATIVE_SOL_UNIT ≤
      (after vaultKey).copied_lamports.val + sumWithdrawn deltas * NATIVE_SOL_UNIT := by
  induction hClasses generalizing before startOut with
  | nil =>
    rcases hThread with rfl
    rcases hLedger with rfl
    simp only [sumDeposited, sumWithdrawn, Nat.add_zero, Nat.zero_mul]
    exact ⟨hStartInv, trivial, Nat.le_refl _⟩
  | @cons t dw ts deltas hHead hTail ih =>
    rcases dw with ⟨d, w⟩
    rcases hThread with ⟨rfl, hRestThread⟩
    rcases hLedger with ⟨hLe, hRestLedger⟩
    obtain ⟨hMidInv, hStepCons⟩ :=
      native_layer2_all_kinds program_id vaultKey rentMin startOut d w t hRentPos hHead hStartInv hLe
    obtain ⟨hEndInv, hEndLed, hEndCons⟩ :=
      ih t.1.after (startOut + d - w) hRestThread hRestLedger hMidInv
    refine ⟨hEndInv, ?_, ?_⟩
    · simp only [sumDeposited, sumWithdrawn]
      omega
    · simp only [sumDeposited, sumWithdrawn, Nat.add_mul]
      omega

/-- Headline sequence solvency theorem for native-SOL pools over physical observed
transactions (`ObservedTransaction13` / `Transactions13`):
starting from an initialized 0-byte Pool-owned native vault PDA with
`0 < rentMin ≤ (before vaultKey).copied_lamports.val` and `0` outstanding notes,
across any finite physical transaction sequence whose steps fall in
`NativeObservedTxClass`:
1. `NativeVaultSolvency program_id rentMin finalOut (after vaultKey)` holds
   (owner remains `program_id`, data remains empty, and
   `rentMin + finalOut * 10^6 ≤ (after vaultKey).copied_lamports.val`);
2. `finalOut + sumWithdrawn deltas = sumDeposited deltas`;
3. `(before vaultKey).copied_lamports.val + sumDeposited deltas * 10^6 ≤ (after vaultKey).copied_lamports.val + sumWithdrawn deltas * 10^6`. -/
theorem native_physical_sequence_solvency
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin finalOut : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hLedger : NativeDeltaLedgerThread deltas 0 finalOut)
    (hClasses : List.Forall₂ (fun t dw => NativeObservedTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas) :
    NativeVaultSolvency program_id rentMin finalOut (after vaultKey) ∧
    finalOut + sumWithdrawn deltas = sumDeposited deltas ∧
    (before vaultKey).copied_lamports.val + sumDeposited deltas * NATIVE_SOL_UNIT ≤
      (after vaultKey).copied_lamports.val + sumWithdrawn deltas * NATIVE_SOL_UNIT := by
  have hStartInv := native_vault_init_solvent program_id rentMin (before vaultKey) hInitShape hInitRent
  have hRes := native_physical_sequence_solvency_from program_id vaultKey rentMin ts deltas
    before after 0 finalOut hRentPos hThread hLedger hClasses hStartInv
  simpa only [Nat.zero_add] using hRes

/-- Pool-creation dichotomy: every pool successfully created by
`pair_forest.process_pair_forest_initialize_with_runtime_v1` is either:
- a native-SOL pool (`is_native_initialize_instruction_v1 = .ok true`, initialized via
  `process_pair_forest_native_initialize_with_runtime_v1`, covered by the native-SOL
  Layer-1 / Layer-2 / sequence theorems), OR
- a legacy SPL-token pool (`is_native_initialize_instruction_v1 = .ok false`, passing
  `processor.require_token_program_account` and `pair_forest.require_forest_mint_account`,
  covered by `sequence_solvency58` and `sequence_solvency_fee58`). -/
theorem pool_initialize_dichotomy
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : R)
    (hInit : pair_forest.process_pair_forest_initialize_with_runtime_v1
      inst program_id accounts instruction_data rent runtime = .ok (.Ok (), runtimeOut)) :
    (pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok true ∧
      ∃ initReq,
        pair_forest.decode_forest_initialization_box_v1 instruction_data = .ok (.Ok initReq) ∧
        pair_forest.process_pair_forest_native_initialize_with_runtime_v1
          inst program_id accounts initReq rent runtime = .ok (.Ok (), runtimeOut)) ∨
    (pair_forest.is_native_initialize_instruction_v1 instruction_data = .ok false ∧
      ∃ initReq mintAcc tokenProgAcc,
        pair_forest.decode_forest_initialization_box_v1 instruction_data = .ok (.Ok initReq) ∧
        Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok mintAcc ∧
        Slice.index_usize accounts pair_forest.FOREST_INIT_TOKEN_PROGRAM_ACCOUNT_INDEX = .ok tokenProgAcc ∧
        processor.require_token_program_account tokenProgAcc = .ok (.Ok ()) ∧
        pair_forest.require_forest_mint_account initReq mintAcc = .ok (.Ok ())) := by
  unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at hInit
  obtain ⟨b, hB, hInit⟩ := bind_ok_inv _ _ _ hInit
  cases b with
  | true =>
    simp only [ite_true] at hInit
    obtain ⟨r, hR, hInit⟩ := bind_ok_inv _ _ _ hInit
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hInit
      obtain ⟨r1, hR1, hEq⟩ := bind_ok_inv _ _ _ hInit
      obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hR1
      have h1 := ok_inj h1; subst h1
      cases (Prod.mk.inj (ok_inj hEq)).1
    | Ok initReq =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
      exact Or.inl ⟨hB, initReq, hR, hInit⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hInit
    obtain ⟨r0, _, hInit⟩ := bind_ok_inv _ _ _ hInit
    cases r0 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hInit
      obtain ⟨r1, hR1, hEq⟩ := bind_ok_inv _ _ _ hInit
      obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hR1
      have h1 := ok_inj h1; subst h1
      cases (Prod.mk.inj (ok_inj hEq)).1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
      obtain ⟨r1, _, hInit⟩ := bind_ok_inv _ _ _ hInit
      cases r1 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hInit
        obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hInit
        obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hRes
        have h1 := ok_inj h1; subst h1
        cases (Prod.mk.inj (ok_inj hEq)).1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
        obtain ⟨r2, hR2, hInit⟩ := bind_ok_inv _ _ _ hInit
        cases r2 with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hInit
          obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hInit
          obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hRes; have h1 := ok_inj h1; subst h1
          cases (Prod.mk.inj (ok_inj hEq)).1
        | Ok initReq =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
          obtain ⟨mintAcc, hMintIdx, hInit⟩ := bind_ok_inv _ _ _ hInit
          obtain ⟨tokAcc, hTokIdx, hInit⟩ := bind_ok_inv _ _ _ hInit
          obtain ⟨_, _, hInit⟩ := bind_ok_inv _ _ _ hInit
          obtain ⟨_, _, hInit⟩ := bind_ok_inv _ _ _ hInit
          obtain ⟨r3, _, hInit⟩ := bind_ok_inv _ _ _ hInit
          cases r3 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hInit
            obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hInit
            obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hRes; have h1 := ok_inj h1; subst h1
            cases (Prod.mk.inj (ok_inj hEq)).1
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
            obtain ⟨r4, hR4, hInit⟩ := bind_ok_inv _ _ _ hInit
            cases r4 with
            | Err e =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at hInit
              obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hInit
              obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hRes; have h1 := ok_inj h1; subst h1
              cases (Prod.mk.inj (ok_inj hEq)).1
            | Ok u4 =>
              cases u4
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hInit
              obtain ⟨r5, hR5, hInit⟩ := bind_ok_inv _ _ _ hInit
              cases r5 with
              | Err e =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at hInit
                obtain ⟨rRes, hRes, hEq⟩ := bind_ok_inv _ _ _ hInit
                obtain ⟨_, _, h1⟩ := bind_ok_inv _ _ _ hRes; have h1 := ok_inj h1; subst h1
                cases (Prod.mk.inj (ok_inj hEq)).1
              | Ok u5 =>
                cases u5
                exact Or.inr ⟨hB, initReq, mintAcc, tokAcc, hR2, hMintIdx, hTokIdx, hR4, hR5⟩

/-- Additive solvency conclusion for native-SOL pools, in the shape of
`SolvencyConclusion4` for SPL token pools:
`start lamports + native deposits ≤ end lamports + native debits (withdrawals and fees)`.
No `Nat` subtraction and no `amount ≤ outstanding` hypothesis appear. -/
def NativeAdditiveSolvencyConclusion
    (vaultKey : solana_pubkey.Pubkey) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState) : Prop :=
  (before vaultKey).copied_lamports.val + sumDeposited deltas * NATIVE_SOL_UNIT ≤
    (after vaultKey).copied_lamports.val + sumWithdrawn deltas * NATIVE_SOL_UNIT

/-- Single-transaction additive solvency theorem for native-SOL pools across all
seven physical observed-transaction classes (`NativeObservedTxClass`), derived from
the same Layer-2 facts as `native_layer2_all_kinds` but WITHOUT `outstanding` or
`wit ≤ outstanding`. Preserves `NativeVaultShape` and the rent floor `rentMin ≤ lamports`,
with outside donations only increasing vault lamports. -/
theorem native_layer2_all_kinds_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin dep wit : Nat)
    (t : ObservedTransaction13)
    (hRentPos : 0 < rentMin)
    (hCls : NativeObservedTxClass program_id vaultKey rentMin t dep wit)
    (hShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hRent : rentMin ≤ (t.1.before vaultKey).copied_lamports.val) :
    NativeVaultShape program_id (t.1.after vaultKey) ∧
    rentMin ≤ (t.1.after vaultKey).copied_lamports.val ∧
    (t.1.before vaultKey).copied_lamports.val + dep * NATIVE_SOL_UNIT ≤
      (t.1.after vaultKey).copied_lamports.val + wit * NATIVE_SOL_UNIT := by
  cases hCls with
  | nativeDeposit inst pkNe vecEmpty accounts instruction_data rent runtime runtimeOut
      _ hEntry hNative hDep hWit hPhysical =>
    obtain ⟨inputs, master, plan1, runtime1, source_after, vault_after, infos, bump, _,
      hLoad, hMaster, hAddr, _, _, _, _, hCpi, _, hVAdd, _, hSolv⟩ :=
      native_deposit_entrypoint_layer1 inst pkNe vecEmpty program_id accounts instruction_data
        rent runtime runtimeOut hEntry hNative
    obtain ⟨_, hBeforeV, hAfterV⟩ :=
      hPhysical master plan1 runtime1 source_after vault_after infos bump hMaster hAddr hCpi
    have hDepEq := hDep inputs hLoad
    have hInv0 : NativeVaultSolvency program_id rentMin 0 (t.1.before vaultKey) :=
      native_vault_init_solvent program_id rentMin (t.1.before vaultKey) hShape hRent
    have hInv1 := hSolv rentMin 0 (t.1.before vaultKey) hBeforeV hInv0
    rw [hDepEq, hWit, hAfterV]
    refine ⟨hInv1.1, by have := hInv1.2; omega, ?_⟩
    rw [hBeforeV, Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdraw inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, layout, pub, wplan,
      hLoad, hPub, _, hVIdx, hDIdx, _, hWAmt, _, hDeb, _, hOwn, hData, _, hRentAfter, _⟩ :=
      native_withdraw_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hWAmtWit : wplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hWAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter vault_account dest_account layout wplan hVIdx hDIdx hWAmtWit
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeTransferFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, payout_account, layout, pub, fplan,
      hLoad, hPub, _, hVIdx, hPIdx, _, hFAmt, _, hDeb, _, hOwn, hData, hRentAfter, _⟩ :=
      native_transfer_fee_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    have hFAmtWit : fplan.amount.val = wit * NATIVE_SOL_UNIT := by rw [hWitEq]; exact hFAmt
    obtain ⟨hVK, hAfterEq⟩ := hAfter vault_account payout_account layout fplan hVIdx hPIdx hFAmtWit
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | nativeWithdrawFee inst hostInst pkNe pkEq accounts instruction_data current_slot rent
      runtime runtimeOut host hostOut post _ hRow hRentEq hBeforeSync hEntry hNative hKind
      hDep hWit hAfter =>
    obtain ⟨inputs, master_account, vault_account, dest_account, payout_account, layout, pub,
      wplan, rawFee, fplan, hLoad, hPub, _, hVIdx, hDIdx, hPIdx, hBody⟩ :=
      native_withdraw_fee_entrypoint_layer1 inst hostInst pkNe pkEq program_id accounts
        instruction_data current_slot rent runtime runtimeOut host hostOut post t.1.before
        rentMin hRow hRentEq hBeforeSync hEntry hNative hKind
    have hWitEq := hWit inputs pub hLoad hPub
    obtain ⟨hAlias, hVK, hAfterEq⟩ :=
      hAfter vault_account dest_account payout_account layout pub wplan fplan hVIdx hDIdx hPIdx
    obtain ⟨_, _, _, _, hDeb, hOwn, hData, hRentAfter, _⟩ := hBody hAlias
    rw [hDep, hWitEq, hAfterEq, ← hVK]
    rw [← hVK] at hShape
    refine ⟨⟨hOwn.trans hShape.1, by rw [hData]; exact hShape.2⟩, hRentAfter, ?_⟩
    rw [Nat.zero_mul, Nat.add_zero]
    omega
  | outsideDonation hCommitted hNoPool hRule hDep hWit =>
    have hPos : 0 < (t.1.before vaultKey).copied_lamports.val := by omega
    obtain ⟨hOwnAfter, hDataAfter, hLamLe⟩ := hRule hCommitted hNoPool hShape.1 hShape.2 hPos
    rw [hDep, hWit, Nat.zero_mul, Nat.add_zero]
    exact ⟨⟨hOwnAfter, hDataAfter⟩, Nat.le_trans hRent hLamLe, hLamLe⟩
  | nonVaultTx _ hUnchanged hDep hWit =>
    rw [hDep, hWit, hUnchanged, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩
  | failedTx hAborted hRollback hDep hWit =>
    have hAfterEq : t.1.after vaultKey = t.1.before vaultKey := by
      unfold AspisRefine.Payment.Transaction21.after
      rw [hAborted]
      exact hRollback
    rw [hDep, hWit, hAfterEq, Nat.zero_mul, Nat.add_zero]
    exact ⟨hShape, hRent, Nat.le_refl _⟩

/-- Headline ADDITIVE sequence solvency theorem for native-SOL pools over physical
observed transactions (`ObservedTransaction13` / `Transactions13`), in the shape of
`SolvencyConclusion4` for token pools:
starting from an initialized 0-byte Pool-owned native vault PDA with
`0 < rentMin ≤ (before vaultKey).copied_lamports.val`, over ANY sequence of observed
transactions in `NativeObservedTxClass` — WITHOUT `NativeDeltaLedgerThread` and
WITHOUT `amount ≤ outstanding`:
1. `NativeVaultShape program_id (after vaultKey)` holds;
2. `rentMin ≤ (after vaultKey).copied_lamports.val`;
3. `(before vaultKey).copied_lamports.val + sumDeposited deltas * 10^6 ≤
    (after vaultKey).copied_lamports.val + sumWithdrawn deltas * 10^6`
   (with outside donations only helping). -/
theorem native_physical_sequence_solvency_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List ObservedTransaction13) (deltas : List (Nat × Nat))
    (before after : PhysicalAccountState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : Transactions13 ts before after)
    (hClasses : List.Forall₂ (fun t dw => NativeObservedTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas) :
    NativeVaultShape program_id (after vaultKey) ∧
    rentMin ≤ (after vaultKey).copied_lamports.val ∧
    NativeAdditiveSolvencyConclusion vaultKey deltas before after := by
  induction hClasses generalizing before with
  | nil =>
    rcases hThread with rfl
    simp only [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn, Nat.add_zero, Nat.zero_mul]
    exact ⟨hInitShape, hInitRent, Nat.le_refl _⟩
  | @cons t dw ts deltas hHead hTail ih =>
    rcases dw with ⟨d, w⟩
    rcases hThread with ⟨rfl, hRestThread⟩
    obtain ⟨hMidShape, hMidRent, hStepCons⟩ :=
      native_layer2_all_kinds_additive program_id vaultKey rentMin d w t hRentPos hHead hInitShape hInitRent
    obtain ⟨hEndShape, hEndRent, hEndCons⟩ :=
      ih t.1.after hMidShape hMidRent hRestThread
    refine ⟨hEndShape, hEndRent, ?_⟩
    simp only [NativeAdditiveSolvencyConclusion, sumDeposited, sumWithdrawn, Nat.add_mul] at hEndCons ⊢
    omega

/-- Exact relationship between `native_physical_sequence_solvency_additive` and
`native_physical_sequence_solvency`:
`NativeVaultSolvency` for `finalOut` follows from the additive conclusion
`NativeAdditiveSolvencyConclusion` together with the ledger balance equation
`finalOut + sumWithdrawn deltas = startOut + sumDeposited deltas` (which holds
whenever `NativeDeltaLedgerThread deltas startOut finalOut`, or whenever net
withdrawals do not exceed `startOut + sumDeposited deltas`). Thus
`native_physical_sequence_solvency_additive` is strictly stronger on the physical
lamport-conservation side (requiring no `amount ≤ outstanding`), and
`native_physical_sequence_solvency` is recovered by combining it with the ledger
balance identity. -/
theorem native_solvency_from_additive
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin startOut finalOut : Nat)
    (deltas : List (Nat × Nat)) (before after : PhysicalAccountState)
    (hStartSolv : NativeVaultSolvency program_id rentMin startOut (before vaultKey))
    (hEndShape : NativeVaultShape program_id (after vaultKey))
    (hAdditive : NativeAdditiveSolvencyConclusion vaultKey deltas before after)
    (hBalance : finalOut + sumWithdrawn deltas = startOut + sumDeposited deltas) :
    NativeVaultSolvency program_id rentMin finalOut (after vaultKey) := by
  refine ⟨hEndShape, ?_⟩
  have hStartLam := hStartSolv.2
  have hAdd := hAdditive
  unfold NativeAdditiveSolvencyConclusion at hAdd
  have hMul : finalOut * NATIVE_SOL_UNIT + sumWithdrawn deltas * NATIVE_SOL_UNIT =
      startOut * NATIVE_SOL_UNIT + sumDeposited deltas * NATIVE_SOL_UNIT := by
    rw [← Nat.add_mul, ← Nat.add_mul, hBalance]
  omega

#print axioms native_layer2_all_kinds
#print axioms native_physical_sequence_solvency_from
#print axioms native_physical_sequence_solvency
#print axioms native_layer2_all_kinds_additive
#print axioms native_physical_sequence_solvency_additive
#print axioms native_solvency_from_additive
#print axioms pool_initialize_dichotomy
end AspisRefine.NativeSol
