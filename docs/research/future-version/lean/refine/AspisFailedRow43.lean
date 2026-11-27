import AspisAllKinds41

/-! Round 43, part 1. The adopted corrected failed-transaction row (owner item 10, 18 November 2026),
as a RELATION between the `before` and `rolledBack` states of a failed transaction, and what it gives
for a Token-owned account.

Owner wording: "A failed transaction changes nothing, except that the fee is still taken from the
account that pays it, and, if the transaction used a durable nonce, that nonce account is advanced.
No other account changes, and no account changes owner. (The fee payer and a nonce account are always
System-owned accounts.)"

`FailedTransactionRow43 system t` says: there is a fee payer `fp` and an optional nonce account, both
System-owned in `t.before`; every owner is unchanged; every lamport balance other than the payer's is
unchanged and the payer's does not increase; every data field other than the nonce account's is
unchanged. The old `RuntimeAtomic6` (whole-state equality) is neither used nor restated.

`failed_vault_data43` is the only consequence needed downstream (the data of a non-System-owned
account is unchanged). `fee_rollback_row43` shows the row is satisfied by a failed transaction that
pays a fee and advances a nonce, whose `rolledBack` is different from `before`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix43
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

def FailedTransactionRow43 (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  ∃ (fp : solana_pubkey.Pubkey) (nonce : Option solana_pubkey.Pubkey),
    (t.before fp).copied_owner = system ∧
    (∀ nk, nonce = some nk → (t.before nk).copied_owner = system) ∧
    (∀ k, (t.rolledBack k).copied_owner = (t.before k).copied_owner) ∧
    (t.rolledBack fp).copied_lamports.val ≤ (t.before fp).copied_lamports.val ∧
    (∀ k, k ≠ fp → (t.rolledBack k).copied_lamports = (t.before k).copied_lamports) ∧
    (∀ k, nonce ≠ some k → (t.rolledBack k).copied_data = (t.before k).copied_data)

/-- The data of an account that is not System-owned before a failed transaction is unchanged by it:
such an account is neither the fee payer nor the nonce account (both System-owned). -/
theorem failed_vault_data43 (system key : solana_pubkey.Pubkey) (t : Transaction21)
    (row : FailedTransactionRow43 system t) (notSystem : (t.before key).copied_owner ≠ system) :
    (t.rolledBack key).copied_data = (t.before key).copied_data := by
  obtain ⟨fp, nonce, -, nonceSystem, -, -, -, data⟩ := row
  apply data
  intro h
  exact notSystem (nonceSystem key h)

/-- The rolled-back state of a fee-paying failed transaction: the payer holds `bal`, and, when a
durable nonce is used, the nonce account holds the advanced data `d`. -/
def FeeRollback43 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) : PhysicalAccountState :=
  fun k =>
    { copied_owner := (s k).copied_owner
      copied_lamports := if k = fp then bal else (s k).copied_lamports
      copied_data := match nonce with
        | some (nk, d) => if k = nk then d else (s k).copied_data
        | none => (s k).copied_data }

/-- Satisfiability: a failed transaction that pays a fee (no lamport increase) and advances an
optional System-owned nonce account satisfies the row. With `bal` below the payer's balance the
`rolledBack` state differs from `before`. -/
theorem fee_rollback_row43 (system : solana_pubkey.Pubkey) (instructions : List Execution21)
    (s entry tentative : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (payerSystem : (s fp).copied_owner = system) (le : bal.val ≤ (s fp).copied_lamports.val)
    (nonceSystem : ∀ nk d, nonce = some (nk, d) → (s nk).copied_owner = system) :
    FailedTransactionRow43 system
      ⟨instructions, s, entry, tentative, FeeRollback43 s fp bal nonce, false⟩ := by
  refine ⟨fp, nonce.map Prod.fst, payerSystem, ?_, fun k => rfl, ?_, ?_, ?_⟩
  · intro nk h
    cases nonce with
    | none => simp at h
    | some p =>
      obtain ⟨nk', d⟩ := p
      have h' : nk' = nk := by simpa using h
      subst h'
      exact nonceSystem _ d rfl
  · simpa [FeeRollback43] using le
  · intro k hk
    simp [FeeRollback43, hk]
  · intro k hk
    cases nonce with
    | none => rfl
    | some p =>
      obtain ⟨nk, d⟩ := p
      have : k ≠ nk := fun h => hk (by simp [h])
      simp [FeeRollback43, this]

#print axioms failed_vault_data43
#print axioms fee_rollback_row43
end AspisRefine.BorrowFix43
end
