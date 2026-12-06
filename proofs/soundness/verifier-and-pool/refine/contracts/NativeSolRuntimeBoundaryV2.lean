import AspisX2.Funs

/-! Corrected runtime and Pool-boundary rows for native-SOL lamport custody (round V13 / Task G21).

Replaces the retired rows in `contracts/AccountWriteBoundary_transferLamports.lean`
(which are refuted in `contracts/AccountWriteBoundary_transferLamports_Refutation.lean`
and removed from every import of the headline closure).

Every clause cites the pinned source by `file:line`:

1. `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` (F1a — Pool function boundary):
   States only what `account_write::transfer_lamports_v1` itself does.
   - Pinned Pool source: `archive/codex/pin-20261202:programs/aspis-pool/src/account_write.rs:38-62`.
   - Emitted Lean declaration: `evidence/pool-native-sol-20261202/emissions/pool/src/AspisX2/FunsExternal.lean:549-555`
     (opaque `axiom` because Charon/Aeneas cannot express `try_borrow_mut_lamports`'s `RefMut<&mut u64>`).
     Callers `pair_forest.settle_terminal_withdrawal_v1` (`AspisX2/Funs.lean:26501-26506`) and
     `pair_forest.settle_terminal_fee_v1` (`AspisX2/Funs.lean:26562-26573`) are emitted with bodies
     and proved directly from emitted code in `AspisNativeWithdrawLayer1.lean`.
   - Clauses:
     * lines 43-50: two mutable borrows `try_borrow_mut_lamports` (rejects aliasing when `from.key = to.key`);
     * lines 51-54, 59: `(**from_lamports).checked_sub(amount)` and writeback to `from`;
     * lines 55-58, 60: `(**to_lamports).checked_add(amount)` and writeback to `to`;
     * lines 38-62: touches no other field (`copied_owner`, `copied_data`) and no other account.
   - Does NOT claim ownership, writability, non-executability, or rent-exemption checks:
     `account_write.rs:38-62` performs none of those checks.

2. `AspisContracts.SolanaRuntime.committedLamportDebitRuleV2` (F1b — committed-transaction runtime guarantee):
   States what the Agave runtime enforces for a COMMITTED transaction (`committed = true`):
   - Ownership check on debit (`after.lamports < before.lamports`):
     `BorrowedAccount::set_lamports` rejects non-owner debits with `InstructionError::ExternalAccountLamportSpend`
     (`solana-transaction-context 2.3.13/src/lib.rs:851-855` pinned in `archive/codex/pin-20261202:Cargo.lock`;
     Agave `c4b48df969a9e4f121e14a389bd7bec34c752507`: `transaction-context/src/instruction_accounts.rs:120-124`),
     invoked during SBF writeback (`solana-program-runtime 4.2.1/src/serialization.rs:437-439`).
   - Writability / non-executability check on any lamport change:
     `BorrowedAccount::set_lamports` rejects read-only accounts with `InstructionError::ReadonlyLamportChange`
     (`2.3.13/src/lib.rs:856-859`; Agave `c4b48df9`: `instruction_accounts.rs:125-128`, where executable accounts
     are non-writable and hit `ReadonlyLamportChange`; `2.3.13/src/lib.rs:861-863` also has `ExecutableLamportChange`).
   - Rent-exemption persistence at transaction commit for a surviving 0-byte account that was rent-exempt before:
     `svm/src/transaction_account_state_info.rs:105-120` and `svm/src/rent_calculator.rs:59-73`
     (`TransactionError::InsufficientFundsForRent`; note SIMD-0392 `relax_post_exec_min_balance_check`
     when inactive / pre-activation).
   - Lamport conservation across instruction accounts:
     `TransactionContext::push` / `pop` (`solana-transaction-context 2.3.13/src/lib.rs:360,426`;
     `solana-transaction-context 4.2.1/src/transaction.rs:400,479`, `InstructionError::UnbalancedInstruction`).

3. `AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2` (F2 — committed outside-tx rule):
   Applies to a COMMITTED transaction (`committed = true`) in which:
   - `0 < (before vault).copied_lamports.val` (non-zero lamports before: a 0-lamport account is
     `RentState::Uninitialized` at Agave `c4b48df9` `svm/src/rent_calculator.rs:85-86` and is removed /
     reset to System ownership on commit), and
   - `noPoolCall` holds (no instruction or cross-program invocation in the transaction invokes `pool`;
     instantiated on `Transaction21` by `Transaction21.NoCallTo pool tx`).
   Under these conditions:
   - foreign programs cannot debit lamports (`ExternalAccountLamportSpend`:
     `2.3.13/src/lib.rs:851-855`, Agave `c4b48df9`: `instruction_accounts.rs:120-124`),
   - foreign programs cannot change owner (`ModifiedProgramId`:
     `2.3.13/src/lib.rs:817-821`, Agave `c4b48df9`: `instruction_accounts.rs:91-95`),
   - foreign programs cannot modify account data (`ExternalAccountDataModified`:
     `2.3.13/src/lib.rs:1160-1174`, Agave `c4b48df9`: `instruction_accounts.rs:338-348`),
   - SBF writeback enforces all three (`solana-program-runtime 4.2.1/src/serialization.rs:437-439,442-460`),
   - fee-payer validation rejects non-System owners (`svm/src/account_loader.rs:356-371`, `InvalidAccountForFee`).

These are named contract rows, not proofs of the Solana runtime. -/
set_option autoImplicit false
noncomputable section

namespace AspisRefine.NativeSol
open Aeneas Aeneas.Std AspisX2

abbrev NativePhysicalState := solana_pubkey.Pubkey → account_write.AccountCopyV1
abbrev TransferLamportsPostState :=
  solana_account_info.AccountInfo → solana_account_info.AccountInfo → U64 →
    NativePhysicalState → NativePhysicalState

end AspisRefine.NativeSol

namespace AspisContracts
open Aeneas Aeneas.Std AspisX2 AspisRefine.NativeSol

/-- Row F1a: Pool function boundary for `account_write.transfer_lamports_v1`
(`archive/codex/pin-20261202:programs/aspis-pool/src/account_write.rs:38-62`,
opaque in `AspisX2/FunsExternal.lean:549-555`).
Captures ONLY what the Pool function itself does: exact lamport debit/credit on distinct
non-overflowing accounts, preserving owner, data, and all other accounts.
Makes NO claim about ownership, writability, executability, or rent-exemption. -/
def AccountWriteBoundary.transferLamportsPoolFnV2
    (post : TransferLamportsPostState) : Prop :=
  ∀ (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
    (before : NativePhysicalState),
    fromAcc.key ≠ toAcc.key →
    amount.val ≤ (before fromAcc.key).copied_lamports.val →
    (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64 →
    account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ()) →
    let after := post fromAcc toAcc amount before
    (after fromAcc.key).copied_lamports.val + amount.val = (before fromAcc.key).copied_lamports.val ∧
    (after toAcc.key).copied_lamports.val = (before toAcc.key).copied_lamports.val + amount.val ∧
    (after fromAcc.key).copied_owner = (before fromAcc.key).copied_owner ∧
    (after fromAcc.key).copied_data = (before fromAcc.key).copied_data ∧
    (after toAcc.key).copied_owner = (before toAcc.key).copied_owner ∧
    (after toAcc.key).copied_data = (before toAcc.key).copied_data ∧
    (∀ k, k ≠ fromAcc.key → k ≠ toAcc.key → after k = before k)

/-- Row F1b: Agave runtime guarantee for a COMMITTED transaction (`committed = true`)
in which an instruction of `currentProgram` mutates lamports from `fromAcc` to `toAcc`.
Sources:
- Ownership on debit: `solana-transaction-context 2.3.13/src/lib.rs:851-855`,
  Agave `c4b48df9` `transaction-context/src/instruction_accounts.rs:120-124`,
  SBF writeback `solana-program-runtime 4.2.1/src/serialization.rs:437-439`.
- Writability on lamport change: `2.3.13/src/lib.rs:856-859`,
  Agave `c4b48df9` `instruction_accounts.rs:125-128`.
- Post-commit rent exemption for surviving 0-byte rent-exempt source:
  Agave `c4b48df9` `svm/src/transaction_account_state_info.rs:105-120`,
  `svm/src/rent_calculator.rs:59-73`. -/
def SolanaRuntime.committedLamportDebitRuleV2
    (currentProgram : solana_pubkey.Pubkey)
    (rentMin : Nat)
    (committed : Bool)
    (fromAcc toAcc : solana_account_info.AccountInfo)
    (before after : NativePhysicalState) : Prop :=
  committed = true →
  ((after fromAcc.key).copied_lamports.val < (before fromAcc.key).copied_lamports.val →
    (before fromAcc.key).copied_owner = currentProgram ∧
    fromAcc.is_writable = true ∧
    fromAcc.executable = false) ∧
  ((after toAcc.key).copied_lamports.val ≠ (before toAcc.key).copied_lamports.val →
    toAcc.is_writable = true ∧
    toAcc.executable = false) ∧
  ((before fromAcc.key).copied_data.deref.val = [] →
    rentMin ≤ (before fromAcc.key).copied_lamports.val →
    0 < (after fromAcc.key).copied_lamports.val →
    rentMin ≤ (after fromAcc.key).copied_lamports.val)

/-- Row F2: Agave runtime ownership boundary for a COMMITTED transaction (`committed = true`)
touching a Pool-owned 0-byte native vault PDA that holds > 0 lamports before the transaction
and where no instruction or CPI in the transaction invokes `pool` (`noPoolCall`).
Sources:
- Non-zero lamports before: `svm/src/rent_calculator.rs:85-86` (0-lamport accounts are
  `RentState::Uninitialized` and reset to System ownership on commit).
- Foreign lamport debit forbidden: `2.3.13/src/lib.rs:851-855`, `instruction_accounts.rs:120-124`.
- Foreign owner mutation forbidden: `2.3.13/src/lib.rs:817-821`, `instruction_accounts.rs:91-95`.
- Foreign data mutation forbidden: `2.3.13/src/lib.rs:1160-1174`, `instruction_accounts.rs:338-348`.
- SBF writeback: `solana-program-runtime 4.2.1/src/serialization.rs:437-439,442-460`.
- Fee-payer non-System rejection: `svm/src/account_loader.rs:356-371`. -/
def SolanaRuntime.nativeVaultOutsideRuleV2
    (pool vault : solana_pubkey.Pubkey)
    (committed : Bool)
    (noPoolCall : Prop)
    (before after : NativePhysicalState) : Prop :=
  committed = true →
  noPoolCall →
  (before vault).copied_owner = pool →
  (before vault).copied_data.deref.val = [] →
  0 < (before vault).copied_lamports.val →
  (after vault).copied_owner = pool ∧
  (after vault).copied_data.deref.val = [] ∧
  (before vault).copied_lamports.val ≤ (after vault).copied_lamports.val

/-! ### Satisfiers for all three V2 rows -/

section Satisfiers
attribute [local instance] Classical.propDecidable

/-- Concrete lamport-transfer transition realizing `TransferLamportsPostState`. -/
def concreteTransferLamportsPost : TransferLamportsPostState :=
  fun fromAcc toAcc amount before k =>
    if k = fromAcc.key then
      { before k with copied_lamports := U64.wrapping_sub (before fromAcc.key).copied_lamports amount }
    else if k = toAcc.key then
      { before k with copied_lamports := U64.wrapping_add (before toAcc.key).copied_lamports amount }
    else
      before k

private theorem u64_wrapping_sub_val_of_le (a b : U64) (h : b.val ≤ a.val) :
    (U64.wrapping_sub a b).val = a.val - b.val := by
  have h1 : b.bv.toNat ≤ a.bv.toNat := h
  have h2 : a.bv.toNat < 2 ^ 64 := a.bv.isLt
  have hbv : (a.bv - b.bv).toNat = a.bv.toNat - b.bv.toNat := by
    rw [BitVec.toNat_sub]
    omega
  exact hbv

private theorem u64_wrapping_add_val_of_lt (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    (U64.wrapping_add a b).val = a.val + b.val := by
  have hbv : (a.bv + b.bv).toNat = a.bv.toNat + b.bv.toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt h
  exact hbv

/-- Unconditional satisfier for Row F1a (`transferLamportsPoolFnV2`):
`concreteTransferLamportsPost` satisfies `transferLamportsPoolFnV2` with NO auxiliary
boundary-validity assumption. -/
theorem transferLamportsPoolFnV2_satisfier :
    AccountWriteBoundary.transferLamportsPoolFnV2 concreteTransferLamportsPost := by
  intro fromAcc toAcc amount before hNe hSubLe hAddLt _hTr
  have hFromVal := u64_wrapping_sub_val_of_le (before fromAcc.key).copied_lamports amount hSubLe
  have hToVal := u64_wrapping_add_val_of_lt (before toAcc.key).copied_lamports amount hAddLt
  have hToNeFrom : toAcc.key ≠ fromAcc.key := Ne.symm hNe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [concreteTransferLamportsPost]
    rw [if_pos rfl, hFromVal]
    omega
  · dsimp only [concreteTransferLamportsPost]
    rw [if_neg hToNeFrom, if_pos rfl, hToVal]
  · dsimp only [concreteTransferLamportsPost]; rw [if_pos rfl]
  · dsimp only [concreteTransferLamportsPost]; rw [if_pos rfl]
  · dsimp only [concreteTransferLamportsPost]; rw [if_neg hToNeFrom, if_pos rfl]
  · dsimp only [concreteTransferLamportsPost]; rw [if_neg hToNeFrom, if_pos rfl]
  · intro k hk1 hk2
    dsimp only [concreteTransferLamportsPost]; rw [if_neg hk1, if_neg hk2]

/-- Satisfier for Row F1b (`committedLamportDebitRuleV2`):
a committed transfer from an owned, writable, non-executable rent-exempt vault
to a writable, non-executable destination satisfies `committedLamportDebitRuleV2`. -/
theorem committedLamportDebitRuleV2_satisfier
    (currentProgram : solana_pubkey.Pubkey) (rentMin : Nat)
    (fromAcc toAcc : solana_account_info.AccountInfo)
    (before after : NativePhysicalState)
    (hOwn : (before fromAcc.key).copied_owner = currentProgram)
    (hFromWr : fromAcc.is_writable = true) (hFromEx : fromAcc.executable = false)
    (hToWr : toAcc.is_writable = true) (hToEx : toAcc.executable = false)
    (hRentAfter : rentMin ≤ (after fromAcc.key).copied_lamports.val) :
    SolanaRuntime.committedLamportDebitRuleV2 currentProgram rentMin true fromAcc toAcc before after := by
  intro _
  refine ⟨fun _ => ⟨hOwn, hFromWr, hFromEx⟩, fun _ => ⟨hToWr, hToEx⟩, fun _ _ _ => hRentAfter⟩

/-- Satisfier for Row F2 (`nativeVaultOutsideRuleV2`):
any committed non-Pool transition that preserves owner/data and does not decrease lamports
satisfies `nativeVaultOutsideRuleV2`. -/
theorem nativeVaultOutsideRuleV2_satisfier
    (pool vault : solana_pubkey.Pubkey) (noPoolCall : Prop)
    (before after : NativePhysicalState)
    (hOwner : (after vault).copied_owner = (before vault).copied_owner)
    (hData : (after vault).copied_data = (before vault).copied_data)
    (hAdd : (before vault).copied_lamports.val ≤ (after vault).copied_lamports.val) :
    SolanaRuntime.nativeVaultOutsideRuleV2 pool vault true noPoolCall before after := by
  intro _ _ ho hd _
  exact ⟨hOwner.trans ho, by rw [hData]; exact hd, hAdd⟩

/-- Non-triviality check for Row F2 (`nativeVaultOutsideRuleV2`):
a committed foreign debit on a non-zero Pool-owned 0-byte vault violates `nativeVaultOutsideRuleV2`. -/
theorem nativeVaultOutsideRuleV2_violator
    (pool vault : solana_pubkey.Pubkey) (noPoolCall : Prop)
    (before after : NativePhysicalState)
    (hNoPool : noPoolCall)
    (ho : (before vault).copied_owner = pool)
    (hd : (before vault).copied_data.deref.val = [])
    (hPos : 0 < (before vault).copied_lamports.val)
    (hDebit : (after vault).copied_lamports.val < (before vault).copied_lamports.val) :
    ¬ SolanaRuntime.nativeVaultOutsideRuleV2 pool vault true noPoolCall before after := by
  intro h
  have hle := (h rfl hNoPool ho hd hPos).2.2
  omega

end Satisfiers

#print axioms AccountWriteBoundary.transferLamportsPoolFnV2
#print axioms SolanaRuntime.committedLamportDebitRuleV2
#print axioms SolanaRuntime.nativeVaultOutsideRuleV2
#print axioms transferLamportsPoolFnV2_satisfier
#print axioms committedLamportDebitRuleV2_satisfier
#print axioms nativeVaultOutsideRuleV2_satisfier
#print axioms nativeVaultOutsideRuleV2_violator
end AspisContracts
