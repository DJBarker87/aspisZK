import AspisStateRuntime6
import AspisMarkerEntryOwner32

/-! Status: target not yet established. RuntimeFaithfulPool6 is adopted.
RuntimeAtomic6 is a named UNADOPTED hypothesis with the owner; unused here.
These are entry-owner interface results, not a source marker-mutation finding.
No entry-owner or per-entry preservation row is introduced. -/
noncomputable section
namespace AspisRefine.State.Fold7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.Runtime6 AspisRefine.State.MarkerSize32

/-- Exact transport across the previous successful root. The remaining RHS
is a metadata observation, not a consequence of endpoint equality. No source
success fixture or new trust row is assumed by this equivalence. -/
theorem previous_endpoint_owner_iff7
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (previous current : Execution21)
    (row : AspisContracts.RuntimeFaithfulPool6 program accounts data
      unsigned signed verifier writePost previous)
    (committed : previous.RootSuccess)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    (thread : current.pre = previous.post)
    (account : solana_account_info.AccountInfo) :
    account.owner = (current.pre account.key).copied_owner ↔
      account.owner = (fold unsigned signed verifier writePost previous.pre log account.key).copied_owner := by
  rw [thread,row committed log computed]

/-- Conditional interface satisfier at an ACTUAL supplied successful processor
log with no Pool calls (the zero-creation, zero-settlement terminal shape).
It retains the byte-read and checked-WRITE rows, the verifier frame, successful
previous root, and literal state threading. The physical owner can disagree
with the next account metadata. It is NOT a validator fixture, proof that such
a source fixture exists, or source marker-rewrite witness. Unsigned/signed
interpretations are unchanged, so their separately supplied contracts survive.
The adopted endpoint row cannot reconstruct the absent metadata equation. -/
theorem previous_endpoint_owner_not_identified7
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState)
    (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (invoke : InvocationSemantics)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (owner : solana_pubkey.Pubkey)
    (nextAccounts : Slice solana_account_info.AccountInfo) (index : Usize)
    (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize nextAccounts index = .ok account)
    (different : owner ≠ account.owner)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (shape : log.all noPool = true)
    (computed : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey) :
    ∃ (writePost : WriteDataPostState) (previous current : Execution21),
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame invoke identityUnsigned ∧
      AspisContracts.RuntimeFaithfulPool6 program accounts data
        unsigned signed identityUnsigned writePost previous ∧
      previous.RootSuccess ∧ current.pre = previous.post ∧
      AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
        (fun key => (previous.pre key).copied_data.deref) ∧
      Slice.index_usize nextAccounts index = .ok account ∧
      (∀ key, (previous.pre key).copied_data = (entry key).copied_data) ∧
      ¬ account.owner = (current.pre account.key).copied_owner := by
  let pre := withOwner owner entry
  let wp := ownerPreservingWrite post
  let final := fold unsigned signed identityUnsigned wp pre log
  let previous : Execution21 := .call ix accounts signers pre final true (.atom pre final)
  let current : Execution21 := .call ix nextAccounts signers final final true (.atom final final)
  refine ⟨wp,previous,current,owner_preserving_write_row post writeRow,?_,?_,rfl,rfl,
    owner_change_preserves_borrow owner entry borrow,passed,?_,?_⟩
  · intro instruction infos initial returned before h key hk
    rfl
  · exact pool_satisfier program accounts data unsigned signed identityUnsigned wp
      pre log ix signers computed
  · intro key
    rfl
  · intro observed
    have physical : (current.pre account.key).copied_owner = owner :=
      no_pool_fold_owner unsigned signed post log shape pre account.key
    exact different (observed.trans physical).symm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @previous_endpoint_owner_iff7
#check @previous_endpoint_owner_not_identified7
#print axioms previous_endpoint_owner_iff7
#print axioms previous_endpoint_owner_not_identified7
end AspisRefine.State.Fold7
end
