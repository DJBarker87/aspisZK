import AspisNativeDepositLayer1
import AspisNativeWithdrawLayer1

/-! Sequence solvency theorem for the native-SOL Pool, extending sequence solvency
with the native-SOL transaction kinds (`nativeDeposit`, `nativeWithdraw`,
`nativeTransferFee`, `nativeWithdrawFee`), an `outsideDonation` kind (under
`SolanaRuntime.nativeVaultOutsideRuleV2`), and `nonVaultTx`.

Leaves all existing SPL-token sequence theorems (`sequence_solvency58`,
`sequence_solvency_fee58`) untouched. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std Result AspisX2

/-- One observed transaction in a native-SOL sequence, with physical pre/post states
and note-unit accounting deltas (`deposited`, `withdrawn` in note units of `10^6` lamports). -/
structure NativeTxStep where
  before : NativePhysicalState
  after : NativePhysicalState
  deposited : Nat
  withdrawn : Nat

/-- Physical state threading across a list of transactions from `before` to `after`. -/
def NativeTxThread : List NativeTxStep → NativePhysicalState → NativePhysicalState → Prop
  | [], b, a => b = a
  | t :: ts, b, a => b = t.before ∧ NativeTxThread ts t.after a

/-- Valid note-ledger threading: each step's withdrawn note units do not exceed
the currently outstanding note value, updating `outstanding ↦ outstanding + deposited - withdrawn`. -/
def NativeLedgerThread : List NativeTxStep → Nat → Nat → Prop
  | [], cur, final => cur = final
  | t :: ts, cur, final =>
      t.withdrawn ≤ cur ∧ NativeLedgerThread ts (cur + t.deposited - t.withdrawn) final

def totalDeposited : List NativeTxStep → Nat
  | [] => 0
  | t :: ts => t.deposited + totalDeposited ts

def totalWithdrawn : List NativeTxStep → Nat
  | [] => 0
  | t :: ts => t.withdrawn + totalWithdrawn ts

/-- Transaction classification for a native-SOL Pool sequence:
- `nativeDeposit`: accepted native-SOL deposit against the NEW Pool emission;
- `nativeWithdraw`: accepted native-SOL withdrawal (no fee) + `transferLamportsPoolFnV2`;
- `nativeTransferFee`: accepted native-SOL private-transfer fee payout + `transferLamportsPoolFnV2`;
- `nativeWithdrawFee`: accepted native-SOL withdrawal + fee payout + `transferLamportsPoolFnV2`;
- `outsideDonation`: any committed non-Pool transaction under `SolanaRuntime.nativeVaultOutsideRuleV2`
  (foreign programs can only add lamports to a Pool-owned 0-byte vault PDA);
- `nonVaultTx`: unrelated transaction leaving the vault account unchanged. -/
inductive NativeTxClass (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : NativeTxStep) : Prop where
  | nativeDeposit
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (vecEmpty : VecIsEmptyContract)
      (pool : solana_pubkey.Pubkey)
      (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
      (accounts native_accounts : Slice solana_account_info.AccountInfo) (token_start : Usize)
      (amount : U32) (rent : solana_rent.Rent)
      (runtime runtimeOut : R)
      (plan : vault.NativeDepositTransferPlanV1)
      (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } = .ok native_accounts)
      (hPlan : vault.plan_native_deposit_transfer_from_identity_v1
        program_id pool identity native_accounts amount rent = .ok (.Ok plan))
      (hSettle : pair_forest.settle_deposit_transfer_v1 inst program_id runtime accounts token_start
        (.Native plan) = .ok (.Ok (), runtimeOut))
      (hBeforeVault : (t.before vaultKey).copied_lamports = plan.vault_before)
      (hAfterLink : ∀ (infos : Array solana_account_info.AccountInfo 3#usize)
          (source_after vault_after : account_write.AccountCopyV1),
        inst.invoke_copy_two_v1 runtime plan.instruction (Array.to_slice infos) 0#usize 1#usize =
          .ok (.Ok (source_after, vault_after), runtimeOut) →
        t.after vaultKey = vault_after)
      (hDep : t.deposited = amount.val)
      (hWith : t.withdrawn = 0) :
      NativeTxClass program_id vaultKey rentMin t
  | nativeWithdraw
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (pool : solana_pubkey.Pubkey)
      (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
      (accounts : Slice solana_account_info.AccountInfo)
      (master_account vault_account dest_account : solana_account_info.AccountInfo)
      (token_start : Usize) (destination : solana_pubkey.Pubkey)
      (amount : U32) (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
      (runtime runtimeOut : R)
      (plan : vault.NativeWithdrawalTransferPlanV1)
      (post : TransferLamportsPostState)
      (hVaultKey : vault_account.key = vaultKey)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
      (hDestIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account)
      (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
        program_id pool identity vault_account dest_account destination amount bump_hints rent = .ok (.Ok plan))
      (hSettle : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
        token_start (some (.Native plan)) = .ok (.Ok (), runtimeOut))
      (hBeforeVault : (t.before vault_account.key).copied_lamports = plan.vault_before)
      (hBeforeDest : (t.before dest_account.key).copied_lamports = plan.destination_before)
      (hAfter : t.after = post vault_account dest_account plan.amount t.before)
      (hDep : t.deposited = 0)
      (hWith : t.withdrawn = amount.val) :
      NativeTxClass program_id vaultKey rentMin t
  | nativeTransferFee
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (pool : solana_pubkey.Pubkey)
      (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
      (accounts : Slice solana_account_info.AccountInfo)
      (master_account vault_account payout_account : solana_account_info.AccountInfo)
      (token_start : Usize) (payout : solana_pubkey.Pubkey)
      (feeAmount : U32) (bump_hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
      (runtime runtimeOut : R)
      (fplan : vault.NativeWithdrawalTransferPlanV1)
      (post : TransferLamportsPostState)
      (hVaultKey : vault_account.key = vaultKey)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
      (hPayoutIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok payout_account)
      (hPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
        program_id pool identity vault_account payout_account payout feeAmount bump_hints rent = .ok (.Ok fplan))
      (hSettle : pair_forest.settle_terminal_fee_v1 inst runtime accounts master_account
        token_start false (.Native fplan) = .ok (.Ok (), runtimeOut))
      (hBeforeVault : (t.before vault_account.key).copied_lamports = fplan.vault_before)
      (hBeforePayout : (t.before payout_account.key).copied_lamports = fplan.destination_before)
      (hAfter : t.after = post vault_account payout_account fplan.amount t.before)
      (hDep : t.deposited = 0)
      (hWith : t.withdrawn = feeAmount.val) :
      NativeTxClass program_id vaultKey rentMin t
  | nativeWithdrawFee
      {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
      (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
      (pool : solana_pubkey.Pubkey)
      (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
      (accounts : Slice solana_account_info.AccountInfo)
      (master_account vault_account dest_account payout_account : solana_account_info.AccountInfo)
      (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
      (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
      (token_start : Usize)
      (destination payout : solana_pubkey.Pubkey)
      (wAmount fAmount : U32)
      (bump_hints : Option vault.VaultBumpHintsV1)
      (thints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
      (rent : solana_rent.Rent)
      (runtime runtimeMid runtimeOut : R)
      (wplan rawFee fplan : vault.NativeWithdrawalTransferPlanV1)
      (post : TransferLamportsPostState)
      (hVaultKey : vault_account.key = vaultKey)
      (hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post)
      (hRentEq : ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val)
      (hVaultIdx : Slice.index_usize accounts token_start = .ok vault_account)
      (hDestIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok dest_account)
      (hPayoutIdx : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 2#usize) = .ok payout_account)
      (hWPlan : vault.plan_native_withdrawal_transfer_from_identity_v1
        program_id pool identity vault_account dest_account destination wAmount bump_hints rent = .ok (.Ok wplan))
      (hRawFeePlan : vault.plan_native_withdrawal_transfer_from_identity_v1
        program_id pool identity vault_account payout_account payout fAmount bump_hints rent = .ok (.Ok rawFee))
      (hFeeAdj : pair_forest.plan_terminal_fee_after_withdrawal_v1
        program_id accounts master_account master request token_start thints true true true
        (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
      (hRawFeeLink : pair_forest.plan_terminal_fee_v1 program_id accounts master_account master request
        token_start thints true true rent = .ok (.Ok (.Native rawFee)))
      (hSettleW : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master_account
        token_start (some (.Native wplan)) = .ok (.Ok (), runtimeMid))
      (hSettleF : pair_forest.settle_terminal_fee_v1 inst runtimeMid accounts master_account
        token_start true (.Native fplan) = .ok (.Ok (), runtimeOut))
      (hBeforeVault : (t.before vault_account.key).copied_lamports = wplan.vault_before)
      (hBeforeDest : (t.before dest_account.key).copied_lamports = wplan.destination_before)
      (hBeforePayout : (t.before payout_account.key).copied_lamports = rawFee.destination_before)
      (hPayoutNoOverflow : dest_account.key = payout_account.key →
        (t.before payout_account.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64)
      (hAfter : t.after = post vault_account payout_account fplan.amount
        (post vault_account dest_account wplan.amount t.before))
      (hDep : t.deposited = 0)
      (hWith : t.withdrawn = wAmount.val + fAmount.val) :
      NativeTxClass program_id vaultKey rentMin t
  | outsideDonation
      (noPoolCall : Prop)
      (hNoPool : noPoolCall)
      (hRule : AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2 program_id vaultKey true noPoolCall t.before t.after)
      (hDep : t.deposited = 0)
      (hWith : t.withdrawn = 0) :
      NativeTxClass program_id vaultKey rentMin t
  | nonVaultTx
      (hUnchanged : t.after vaultKey = t.before vaultKey)
      (hDep : t.deposited = 0)
      (hWith : t.withdrawn = 0) :
      NativeTxClass program_id vaultKey rentMin t

/-- Single-step preservation of `NativeVaultSolvency` and the lamport conservation inequality
across all six transaction kinds. -/
theorem native_step_solvency
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin outstanding : Nat)
    (t : NativeTxStep)
    (hRentPos : 0 < rentMin)
    (hCls : NativeTxClass program_id vaultKey rentMin t)
    (hInv : NativeVaultSolvency program_id rentMin outstanding (t.before vaultKey))
    (hLe : t.withdrawn ≤ outstanding) :
    NativeVaultSolvency program_id rentMin (outstanding + t.deposited - t.withdrawn) (t.after vaultKey) ∧
    (t.before vaultKey).copied_lamports.val + t.deposited * NATIVE_SOL_UNIT ≤
      (t.after vaultKey).copied_lamports.val + t.withdrawn * NATIVE_SOL_UNIT := by
  cases hCls with
  | nativeDeposit inst pkNe vecEmpty pool identity accounts native_accounts token_start amount rent
      runtime runtimeOut plan hSlice hPlan hSettle hBeforeVault hAfterLink hDep hWith =>
    obtain ⟨source_after, vault_after, infos, _, _, _, _, _, _, _, _, hInvoke, _, hVAdd, _, hSolv⟩ :=
      native_deposit_layer1 inst pkNe vecEmpty program_id pool identity accounts token_start
        amount rent runtime runtimeOut plan native_accounts hSlice hPlan hSettle
    have hAfterEq : t.after vaultKey = vault_after := hAfterLink infos source_after vault_after hInvoke
    rw [hAfterEq, hDep, hWith]
    refine ⟨?_, ?_⟩
    · simpa only [Nat.sub_zero] using hSolv rentMin outstanding (t.before vaultKey) hBeforeVault hInv
    · rw [hVAdd, ← hBeforeVault]; omega
  | nativeWithdraw inst pkNe pkEq pool identity accounts master_account vault_account dest_account
      token_start destination amount bump_hints rent runtime runtimeOut plan post hVaultKey
      hRow hRentEq hVaultIdx hDestIdx hPlan hSettle hBeforeVault hBeforeDest hAfter hDep hWith =>
    have hL1 := native_withdraw_layer1 inst pkNe pkEq program_id pool identity accounts
      master_account vault_account dest_account token_start destination amount bump_hints rent
      runtime runtimeOut plan post t.before rentMin hRow hRentEq hVaultIdx hDestIdx hPlan hSettle
      hBeforeVault hBeforeDest
    rcases hL1 with ⟨_, _, _, hDeb, _, _, _, _, _, hSolv⟩
    rw [hAfter, ← hVaultKey, hDep, hWith]
    have hLe' : amount.val ≤ outstanding := by omega
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hSolv outstanding hLe' (by rw [hVaultKey]; exact hInv)
    · omega
  | nativeTransferFee inst pkNe pkEq pool identity accounts master_account vault_account payout_account
      token_start payout feeAmount bump_hints rent runtime runtimeOut fplan post hVaultKey
      hRow hRentEq hVaultIdx hPayoutIdx hPlan hSettle hBeforeVault hBeforePayout hAfter hDep hWith =>
    have hL1 := native_transfer_fee_layer1 inst pkNe pkEq program_id pool identity accounts
      master_account vault_account payout_account token_start payout feeAmount bump_hints rent
      runtime runtimeOut fplan post t.before rentMin hRow hRentEq hVaultIdx hPayoutIdx hPlan hSettle
      hBeforeVault hBeforePayout
    rcases hL1 with ⟨_, _, _, hDeb, _, _, _, _, hSolv⟩
    rw [hAfter, ← hVaultKey, hDep, hWith]
    have hLe' : feeAmount.val ≤ outstanding := by omega
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hSolv outstanding hLe' (by rw [hVaultKey]; exact hInv)
    · omega
  | nativeWithdrawFee inst pkNe pkEq pool identity accounts master_account vault_account dest_account
      payout_account master request token_start destination payout wAmount fAmount bump_hints thints
      rent runtime runtimeMid runtimeOut wplan rawFee fplan post hVaultKey hRow hRentEq
      hVaultIdx hDestIdx hPayoutIdx hWPlan hRawFeePlan hFeeAdj hRawFeeLink hSettleW hSettleF
      hBeforeVault hBeforeDest hBeforePayout hPayoutNoOverflow hAfter hDep hWith =>
    have hL1 := native_withdraw_fee_layer1 inst pkNe pkEq program_id pool identity accounts
      master_account vault_account dest_account payout_account master request token_start destination
      payout wAmount fAmount bump_hints thints rent runtime runtimeMid runtimeOut wplan rawFee fplan
      post t.before rentMin hRow hRentEq hVaultIdx hDestIdx hPayoutIdx hWPlan hRawFeePlan hFeeAdj
      hRawFeeLink hSettleW hSettleF hBeforeVault hBeforeDest hBeforePayout hPayoutNoOverflow
    rcases hL1 with ⟨_, _, _, _, hDeb, _, _, _, hSolv⟩
    rw [hAfter, ← hVaultKey, hDep, hWith]
    have hLe' : wAmount.val + fAmount.val ≤ outstanding := by omega
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hSolv outstanding hLe' (by rw [hVaultKey]; exact hInv)
    · omega
  | outsideDonation noPoolCall hNoPool hRule hDep hWith =>
    rw [hDep, hWith]
    have hInv' := native_vault_outside_donation_solvent program_id vaultKey rentMin outstanding
      noPoolCall t.before t.after hRentPos hNoPool hRule hInv
    have hPos : 0 < (t.before vaultKey).copied_lamports.val := by have := hInv.2; omega
    have hAdd := (hRule rfl hNoPool hInv.1.1 hInv.1.2 hPos).2.2
    refine ⟨by simpa only [Nat.add_zero, Nat.sub_zero] using hInv', by omega⟩
  | nonVaultTx hUnchanged hDep hWith =>
    rw [hUnchanged, hDep, hWith]
    refine ⟨by simpa only [Nat.add_zero, Nat.sub_zero] using hInv, by omega⟩

/-- Inductive sequence lemma from an arbitrary starting `outstanding`. -/
theorem native_sequence_solvency_from
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (ts : List NativeTxStep)
    (before after : NativePhysicalState)
    (startOut finalOut : Nat)
    (hRentPos : 0 < rentMin)
    (hThread : NativeTxThread ts before after)
    (hLedger : NativeLedgerThread ts startOut finalOut)
    (hClasses : ∀ t ∈ ts, NativeTxClass program_id vaultKey rentMin t)
    (hStartInv : NativeVaultSolvency program_id rentMin startOut (before vaultKey)) :
    NativeVaultSolvency program_id rentMin finalOut (after vaultKey) ∧
    finalOut + totalWithdrawn ts = startOut + totalDeposited ts ∧
    (before vaultKey).copied_lamports.val + totalDeposited ts * NATIVE_SOL_UNIT ≤
      (after vaultKey).copied_lamports.val + totalWithdrawn ts * NATIVE_SOL_UNIT := by
  induction ts generalizing before startOut with
  | nil =>
    rcases hThread with rfl
    rcases hLedger with rfl
    simp only [totalDeposited, totalWithdrawn, Nat.add_zero, Nat.zero_mul]
    exact ⟨hStartInv, trivial, Nat.le_refl _⟩
  | cons t ts ih =>
    rcases hThread with ⟨rfl, hRestThread⟩
    rcases hLedger with ⟨hLe, hRestLedger⟩
    have hCls : NativeTxClass program_id vaultKey rentMin t := hClasses t (List.mem_cons_self ..)
    have hRestCls : ∀ t' ∈ ts, NativeTxClass program_id vaultKey rentMin t' :=
      fun t' hm => hClasses t' (List.mem_cons_of_mem t hm)
    obtain ⟨hMidInv, hStepCons⟩ :=
      native_step_solvency program_id vaultKey rentMin startOut t hRentPos hCls hStartInv hLe
    obtain ⟨hEndInv, hEndLed, hEndCons⟩ :=
      ih t.after (startOut + t.deposited - t.withdrawn) hRestThread hRestLedger hRestCls hMidInv
    refine ⟨hEndInv, ?_, ?_⟩
    · simp only [totalDeposited, totalWithdrawn]
      omega
    · simp only [totalDeposited, totalWithdrawn, Nat.add_mul]
      omega

/-- Headline sequence solvency theorem for the native-SOL Pool:
starting from an initialized 0-byte Pool-owned native vault PDA with `0 < rentMin ≤ vault_lamports`
and `0` outstanding notes, across any finite sequence of native deposits, native withdrawals,
native fee payouts, outside lamport donations, and non-vault transactions:
1. the vault remains Pool-owned with 0 data bytes;
2. `rentMin + finalOut * 10^6 ≤ (after vaultKey).copied_lamports.val`;
3. `finalOut + totalWithdrawn ts = totalDeposited ts`;
4. `(before vaultKey).copied_lamports.val + totalDeposited ts * 10^6 ≤ (after vaultKey).copied_lamports.val + totalWithdrawn ts * 10^6`. -/
theorem native_sequence_solvency
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin finalOut : Nat)
    (ts : List NativeTxStep)
    (before after : NativePhysicalState)
    (hRentPos : 0 < rentMin)
    (hInitShape : NativeVaultShape program_id (before vaultKey))
    (hInitRent : rentMin ≤ (before vaultKey).copied_lamports.val)
    (hThread : NativeTxThread ts before after)
    (hLedger : NativeLedgerThread ts 0 finalOut)
    (hClasses : ∀ t ∈ ts, NativeTxClass program_id vaultKey rentMin t) :
    NativeVaultSolvency program_id rentMin finalOut (after vaultKey) ∧
    finalOut + totalWithdrawn ts = totalDeposited ts ∧
    (before vaultKey).copied_lamports.val + totalDeposited ts * NATIVE_SOL_UNIT ≤
      (after vaultKey).copied_lamports.val + totalWithdrawn ts * NATIVE_SOL_UNIT := by
  have hStartInv := native_vault_init_solvent program_id rentMin (before vaultKey) hInitShape hInitRent
  have hRes := native_sequence_solvency_from program_id vaultKey rentMin ts before after 0 finalOut
    hRentPos hThread hLedger hClasses hStartInv
  simpa only [Nat.zero_add] using hRes

#print axioms native_step_solvency
#print axioms native_sequence_solvency_from
#print axioms native_sequence_solvency
end AspisRefine.NativeSol
