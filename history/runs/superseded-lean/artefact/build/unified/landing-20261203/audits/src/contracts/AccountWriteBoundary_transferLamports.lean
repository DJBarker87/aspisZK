import AspisX2.Funs

/-! NAMED PENDING runtime rows for native-SOL lamport custody; FOR REVIEW (NOT adopted).

1. `AspisContracts.AccountWriteBoundary.transferLamportsV1`:
   Projects the opaque boundary `account_write.transfer_lamports_v1` in
   `programs/aspis-pool/src/account_write.rs:38-62` (checked directly in this repo
   at commit `5076d1fcbcd`), together with the Solana runtime lamport/ownership/rent
   invariants enforced by Agave (`c4b48df969a9e4f121e14a389bd7bec34c752507`):
   - `programs/aspis-pool/src/account_write.rs:38-62`:
     mutably borrows `from` and `to` lamports (rejecting aliasing), computes
     `next_from = (**from_lamports).checked_sub(amount)` (`InsufficientVaultFunds`),
     `next_to = (**to_lamports).checked_add(amount)` (`ArithmeticOverflow`),
     writes both lamport cells, and touches no other field or account.
   - Agave `transaction-context/src/instruction_accounts.rs`
     (`BorrowedAccount::set_lamports`, `checked_sub_lamports`, `checked_add_lamports`;
     line numbers in agave checkout not re-verified here — marked for review):
     * debiting lamports (`lamports < self.get_lamports()`) requires
       `self.is_owned_by_current_program()`, otherwise `InstructionError::ExternalAccountLamportSpend`;
     * any lamport mutation requires `self.is_writable()` (`ReadonlyLamportChange`)
       and `!self.is_executable()` (`ExecutableLamportChange`).
   - Agave `program-runtime/src/invoke_context.rs` (`verify_changes`):
     total lamports across instruction accounts are conserved (`UnbalancedInstruction`).
   - Agave `svm/src/account_rent_state.rs` (`RentState::check_rent_state_with_account`):
     at transaction settlement, any surviving non-zero-lamport account that was
     rent-exempt before the transaction must remain at or above `rent.minimum_balance(data.len())`
     (`TransactionError::InsufficientFundsForRent`).

2. `AspisContracts.SolanaRuntime.nativeVaultOutsideRule`:
   Projects the Agave ownership boundary for any committed transaction executed by
   programs other than `pool` (`program ≠ pool`):
   - `BorrowedAccount::set_lamports`: foreign programs cannot decrease lamports
     (`ExternalAccountLamportSpend`), only credit them;
   - `BorrowedAccount::set_owner`: foreign programs cannot change owner (`ModifiedProgramId`);
   - `BorrowedAccount::set_data_from_slice` / `get_data_mut`: foreign programs cannot
     modify account data (`ExternalAccountDataModified`).
   Consequently, for a `pool`-owned 0-byte native vault PDA, outside lamport transfers
   only add lamports and preserve owner and empty data.

These are named contract hypotheses for review, NOT proofs of the Solana runtime. -/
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

/-- NAMED PENDING runtime row (FOR REVIEW) for `account_write.transfer_lamports_v1`.
Captures:
(1) exact lamport debit on `fromAcc` and credit on `toAcc` (when distinct and non-overflowing),
(2) ownership and writable/non-executable checks on a positive debit (`fromAcc` owned by `currentProgram`),
(3) preservation of `copied_owner` and `copied_data` on both accounts and of all other accounts,
(4) rent-minimum persistence for a surviving 0-byte `fromAcc` when `rentMin` holds on the post-balance. -/
def AccountWriteBoundary.transferLamportsV1
    (currentProgram : solana_pubkey.Pubkey)
    (rentMin : Nat)
    (post : TransferLamportsPostState) : Prop :=
  ∀ (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
    (before : NativePhysicalState),
    fromAcc.key ≠ toAcc.key →
    amount.val ≤ (before fromAcc.key).copied_lamports.val →
    (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64 →
    ((before fromAcc.key).copied_data.deref.val = [] →
      (before fromAcc.key).copied_lamports.val - amount.val = 0 ∨
      rentMin ≤ (before fromAcc.key).copied_lamports.val - amount.val) →
    account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ()) →
    let after := post fromAcc toAcc amount before
    -- Lamport debit and credit
    (after fromAcc.key).copied_lamports.val + amount.val = (before fromAcc.key).copied_lamports.val ∧
    (after toAcc.key).copied_lamports.val = (before toAcc.key).copied_lamports.val + amount.val ∧
    -- Ownership, writable, and non-executable rule on positive debit
    (0 < amount.val →
      (before fromAcc.key).copied_owner = currentProgram ∧
      fromAcc.is_writable = true ∧ fromAcc.executable = false ∧
      toAcc.is_writable = true ∧ toAcc.executable = false) ∧
    -- Rent minimum for surviving 0-byte source
    ((before fromAcc.key).copied_data.deref.val = [] →
      0 < (after fromAcc.key).copied_lamports.val →
      rentMin ≤ (after fromAcc.key).copied_lamports.val) ∧
    -- Owner, data, and frame preservation
    (after fromAcc.key).copied_owner = (before fromAcc.key).copied_owner ∧
    (after fromAcc.key).copied_data = (before fromAcc.key).copied_data ∧
    (after toAcc.key).copied_owner = (before toAcc.key).copied_owner ∧
    (after toAcc.key).copied_data = (before toAcc.key).copied_data ∧
    (∀ k, k ≠ fromAcc.key → k ≠ toAcc.key → after k = before k)

/-- NAMED PENDING runtime row (FOR REVIEW) for outside transactions touching a
Pool-owned 0-byte native vault PDA: foreign programs cannot debit lamports or
mutate owner/data, so outside lamport transfers only add. -/
def SolanaRuntime.nativeVaultOutsideRule
    (pool vault : solana_pubkey.Pubkey)
    (before after : NativePhysicalState) : Prop :=
  (before vault).copied_owner = pool →
  (before vault).copied_data.deref.val = [] →
  (after vault).copied_owner = pool ∧
  (after vault).copied_data.deref.val = [] ∧
  (before vault).copied_lamports.val ≤ (after vault).copied_lamports.val

/-- Non-vacuity check: the outside-donation rule is satisfied by any lamport-adding transition. -/
theorem nativeVaultOutsideRule_satisfier
    (pool vault : solana_pubkey.Pubkey) (before after : NativePhysicalState)
    (hOwner : (after vault).copied_owner = (before vault).copied_owner)
    (hData : (after vault).copied_data = (before vault).copied_data)
    (hAdd : (before vault).copied_lamports.val ≤ (after vault).copied_lamports.val) :
    SolanaRuntime.nativeVaultOutsideRule pool vault before after := by
  intro ho hd
  exact ⟨hOwner.trans ho, by rw [hData]; exact hd, hAdd⟩

/-- Non-triviality check: a foreign debit violates `nativeVaultOutsideRule`. -/
theorem nativeVaultOutsideRule_violator
    (pool vault : solana_pubkey.Pubkey) (before after : NativePhysicalState)
    (ho : (before vault).copied_owner = pool)
    (hd : (before vault).copied_data.deref.val = [])
    (hDebit : (after vault).copied_lamports.val < (before vault).copied_lamports.val) :
    ¬ SolanaRuntime.nativeVaultOutsideRule pool vault before after := by
  intro h
  have hle := (h ho hd).2.2
  omega

#print axioms AccountWriteBoundary.transferLamportsV1
#print axioms SolanaRuntime.nativeVaultOutsideRule
#print axioms nativeVaultOutsideRule_satisfier
#print axioms nativeVaultOutsideRule_violator
end AspisContracts
