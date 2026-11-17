import AspisVaultTransaction2

/-! Round 3: local primitive lemmas, not a source-to-fold refinement.
The owner hypothesis below is pending the owner. In particular it is NOT a
claim about Transaction21.before, fees, or the other serialized fields. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Primitive3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- Exact owner-only clause proposed in P1-ACC-ROUND34-ENTRY-OWNER.md.
Pending the owner; this definition installs no runtime assumption. -/
def EntryOwner (accounts : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
    Aeneas.Std.Slice.index_usize accounts i = .ok a →
      (root.pre a.key).copied_owner = a.owner

/-- The complete legacy account bytes except its eight-byte amount, together
with program ownership. This retains mint, authority, delegate (tag AND key),
state, is_native (tag AND reserve), delegated_amount, and close_authority (tag
AND key). It is a byte projection, not a change to the protocol model. -/
def configurationBytes (account : account_write.AccountCopyV1) :=
  (account.copied_owner,
    account.copied_data.deref.val.take 64 ++ account.copied_data.deref.val.drop 72)

/-- The non-delegated, non-native TransferChecked packing operation on the
source or destination's data. The caller must still derive this operation
from the actual callee semantics; this is not such a contract hypothesis. -/
def replaceAmount (bytes amount : List U8) : List U8 :=
  bytes.take 64 ++ amount ++ bytes.drop 72

theorem replaceAmount_configuration (bytes amount : List U8)
    (size : 72 ≤ bytes.length) (amountSize : amount.length = 8) :
    (replaceAmount bytes amount).take 64 ++ (replaceAmount bytes amount).drop 72 =
      bytes.take 64 ++ bytes.drop 72 := by
  have prefixSize : (bytes.take 64).length = 64 := by
    rw [List.length_take]
    omega
  have head : (replaceAmount bytes amount).take 64 = bytes.take 64 := by
    simp only [replaceAmount, List.take_append, prefixSize]
    simp
  have tail : (replaceAmount bytes amount).drop 72 = bytes.drop 72 := by
    simp only [replaceAmount, List.drop_append, List.length_append, prefixSize,
      amountSize]
    simp
  rw [head,tail]

/-- An actual input account whose entry owner differs from Token cannot be
the already Token-owned vault. This is an intermediate source-call lemma:
the caller must prove the input-index and owner facts from the handler. -/
theorem input_key_ne_vault
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (entryOwner : EntryOwner accounts root)
    (index : Usize) (account : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts index = .ok account)
    (vault tokenProgram : solana_pubkey.Pubkey)
    (vaultOwner : (root.pre vault).copied_owner = tokenProgram)
    (foreignOwner : account.owner ≠ tokenProgram) : account.key ≠ vault := by
  intro same
  have observed := entryOwner index account input
  rw [same,vaultOwner] at observed
  exact foreignOwner observed.symm

/-- Actual WRITE semantics preserves the ENTIRE vault copy when the writer
is an input account of the Pool (or a refreshed copy with the same key).
No assertion about all source WRITEs is assumed or inferred here. -/
theorem input_write_vault_unchanged
    (post : WriteDataPostState)
    (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (entryOwner : EntryOwner accounts root)
    (index : Usize) (account writer : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts index = .ok account)
    (sameKey : writer.key = account.key)
    (vault tokenProgram : solana_pubkey.Pubkey)
    (vaultOwner : (root.pre vault).copied_owner = tokenProgram)
    (foreignOwner : account.owner ≠ tokenProgram)
    (start stop : Usize) (bytes : Slice U8) (before : PhysicalAccountState)
    (ordered : start.val ≤ stop.val)
    (length : stop.val - start.val = bytes.val.length)
    (bounds : stop.val ≤ (before writer.key).copied_data.deref.val.length)
    (success : account_write.write_account_data_v1 writer start stop bytes = .ok (.Ok ())) :
    post writer start stop bytes before vault = before vault := by
  have different := input_key_ne_vault accounts root entryOwner index account input
    vault tokenProgram vaultOwner foreignOwner
  apply (writeRow writer start stop bytes before ordered length bounds success).2.2.2
  intro same
  exact different (sameKey.symm.trans same.symm)

/-- Owner-only entry agreement cannot supply the BEFORE-to-ENTRY bridge:
it is invariant under an arbitrary replacement of Transaction21.before.
The selected roots and their physical entry states are unchanged. -/
theorem entry_owner_before_unconstrained
    (transaction : Transaction21) (committed : transaction.committed = true)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (entryOwner : EntryOwner accounts root) (before : PhysicalAccountState) :
    ∃ altered : Transaction21,
      altered.before = before ∧
      altered.instructions = transaction.instructions ∧
      altered.entry = transaction.entry ∧
      altered.tentative = transaction.tentative ∧
      altered.after = transaction.after ∧
      altered.committed = true ∧
      AspisContracts.RuntimeAtomic6 altered ∧
      EntryOwner accounts root ∧
      (Thread21 altered.instructions altered.entry altered.tentative ↔
        Thread21 transaction.instructions transaction.entry transaction.tentative) := by
  obtain ⟨altered,hbefore,hinstructions,hentry,htentative,hafter,hcommitted,hatomic,hthread⟩ :=
    committed_before_unconstrained transaction committed before
  exact ⟨altered,hbefore,hinstructions,hentry,htentative,hafter,hcommitted,hatomic,entryOwner,hthread⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @replaceAmount_configuration
#check @input_key_ne_vault
#check @input_write_vault_unchanged
#check @entry_owner_before_unconstrained
#print axioms replaceAmount_configuration
#print axioms input_key_ne_vault
#print axioms input_write_vault_unchanged
#print axioms entry_owner_before_unconstrained
end AspisRefine.Pool.VaultConfig.Primitive3
end
