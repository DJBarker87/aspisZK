import AspisMarkerSize32

/-! Entry-owner identifiability test. This is an interface countermodel,
not a source execution that changes a Solana account's owner. -/
noncomputable section
namespace AspisRefine.State.MarkerSize32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

/-- Preserve the supplied entry bytes and lamports, changing only owners. -/
def withOwner (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState) :
    PhysicalAccountState := fun key => { state key with copied_owner := owner }

/-- The existing byte-read row cannot distinguish these two entry states. -/
theorem owner_change_preserves_borrow
    (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (read : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref)) :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (withOwner owner state key).copied_data.deref) := read

/-- Total interpretation used only for the identifiability test. Its owner
projection preserves the predecessor's owner even outside checked bounds. -/
def ownerPreservingWrite (post : WriteDataPostState) : WriteDataPostState :=
  fun account start stop bytes before key =>
    { post account start stop bytes before key with copied_owner := (before key).copied_owner }

theorem owner_preserving_write_row
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post) :
    AspisContracts.AccountWriteBoundary.poolWriteData (ownerPreservingWrite post) := by
  intro account start stop bytes before hs hz he success
  have h := row account start stop bytes before hs hz he success
  refine ⟨rfl,h.2.1,h.2.2.1,?_⟩
  intro key hk
  dsimp only [ownerPreservingWrite]
  rw [h.2.2.2 key hk]

/-- This shape is the zero-Pool-call branch. It still permits the actual
verifier entry and every actual WRITE; it does not replace the combined log. -/
def noPool {R : Type} : Entry R → Bool
  | .pool _ => false
  | _ => true

theorem no_pool_fold_owner {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState) (log : List (Entry R))
    (shape : log.all noPool = true) (before : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) :
    (fold unsigned signed identityUnsigned (ownerPreservingWrite post) before log key).copied_owner =
      (before key).copied_owner := by
  induction log generalizing before with
  | nil => rfl
  | cons entry rest ih =>
    have h : noPool entry = true ∧ rest.all noPool = true := by
      simpa only [List.all_cons,Bool.and_eq_true] using shape
    cases entry with
    | pool call => simp [noPool] at h
    | verifier call =>
      cases call
      exact ih h.2 before
    | WRITE account start stop bytes answer =>
      exact (ih h.2 (ownerPreservingWrite post account start stop bytes before)).trans rfl

/-- For ANY supplied successful actual combined run in the zero-Pool-call
branch, the endpoint clause, writable-set frame and byte-write row permit a
physical root with an arbitrary entry owner. Its entry bytes are unchanged.
This does not assume or establish actual validator/source joint validity;
the missing entry-owner read equation is exactly what would exclude it. -/
theorem entry_owner_not_identified {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState)
    (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (invoke : InvocationSemantics)
    (entry : PhysicalAccountState) (owner key : solana_pubkey.Pubkey)
    (log : List (Entry R)) (shape : log.all noPool = true)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (success : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ∃ (writePost : WriteDataPostState) (root : Execution21),
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame invoke identityUnsigned ∧
      AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
        unsigned signed identityUnsigned writePost root ∧
      root.RootSuccess ∧
      (∀ k, (root.pre k).copied_data = (entry k).copied_data) ∧
      (root.pre key).copied_owner = owner ∧ (root.post key).copied_owner = owner := by
  let pre := withOwner owner entry
  let wp := ownerPreservingWrite post
  let final := fold unsigned signed identityUnsigned wp pre log
  let root : Execution21 := .call ix accounts signers pre final true (.atom pre final)
  refine ⟨wp,root,owner_preserving_write_row post writeRow,?_,?_,rfl,?_,rfl,?_⟩
  · intro instruction infos initial returned before h k hk
    rfl
  · exact satisfier inst program accounts data slot rent r s unsigned signed identityUnsigned
      wp pre log ix signers success
  · intro k
    rfl
  · exact no_pool_fold_owner unsigned signed post log shape pre key

#print axioms owner_change_preserves_borrow
#print axioms owner_preserving_write_row
#print axioms no_pool_fold_owner
#print axioms entry_owner_not_identified
end AspisRefine.State.MarkerSize32
end
