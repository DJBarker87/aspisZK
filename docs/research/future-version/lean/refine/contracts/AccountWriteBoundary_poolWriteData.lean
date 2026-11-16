import AspisX2.Funs

/-! AccountWriteBoundary (RuntimePersistence), trust rows 2026-11-12,
Pool instantiation table, form 2. Pinned account_write.rs:24-31 copies a
parameter slice at caller-checked bounds. This contract retains all mutable
account fields and the whole address space; it is not a token-model fact.
A concrete execution must supply its boundary occurrence's pre/post states.
The account's key and flags are immutable runtime metadata, not copied fields. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev PhysicalAccountState := solana_pubkey.Pubkey → account_write.AccountCopyV1
abbrev WriteDataPostState := solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
  PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.AccountWriteBoundary.poolWriteData
    (post : WriteDataPostState) : Prop :=
  ∀ account start stop bytes before,
    start.val ≤ stop.val → stop.val - start.val = bytes.val.length →
    stop.val ≤ (before account.key).copied_data.deref.val.length →
    account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ()) →
    let after := post account start stop bytes before
    (after account.key).copied_owner = (before account.key).copied_owner ∧
    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
    (after account.key).copied_data.deref.val =
      (before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before account.key).copied_data.deref.val.drop stop.val ∧
    ∀ key, key ≠ account.key → after key = before key

#print axioms AspisContracts.AccountWriteBoundary.poolWriteData
end AspisX2
