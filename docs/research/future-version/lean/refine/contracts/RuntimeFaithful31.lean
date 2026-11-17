import contracts.RuntimeCpi_children30
import contracts.RuntimeCpi_poolInvokeFrame
import contracts.RuntimeCpi_poolInvokeUnsignedFrame
import contracts.RuntimeCpi_poolInvokeSignedFrame

/-! UNADOPTED owner proposal. This is the exhaustive account endpoint clause,
not a replacement semantics for any CPI or write. The three CPI post functions
and writePost are the SAME interpretations used by the separately adopted
RuntimeCpi, copy-one/two, form-6 and poolWriteData contracts. They must be
supplied from execution; choosing them to fit the endpoint proves no refinement.
The scope is a selected successful root, not a transaction's later roots,
rejected prefixes, return-data history or native history. -/
noncomputable section
namespace AspisRefine.Pool.Faithful31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open Logged28 Combined30

/-- All seven Pool runtime methods use their actual ordered infos and seeds.
Copy wrappers use the underlying invocation's account effect; their returned
copies are governed by the existing visibility contracts. -/
def poolEffect {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (before : PhysicalAccountState) :
    CallRecord R → PhysicalAccountState
  | .invoke _ _ ix infos _ => unsigned ix infos before
  | .invoke_signed _ _ ix infos seeds _ => signed ix infos seeds before
  | .invoke_copy_v1 _ _ ix infos _ _ => unsigned ix infos before
  | .invoke_copy_two_v1 _ _ ix infos _ _ _ => unsigned ix infos before
  | .invoke_signed_copy_v1 _ _ ix infos seeds _ _ => signed ix infos seeds before
  | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before
  | .invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before

/-- WRITE does not invoke. Form 6 uses its own existing invocation post-state.
The source successful-run scope propagates errors; no failed-wrapper rollback
claim is made by this definition. -/
def effect {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (before : PhysicalAccountState) :
    Entry R → PhysicalAccountState
  | .pool c => poolEffect unsigned signed before c
  | .verifier (.invoke_for_return_data _ _ ix infos _) => verifier ix infos before
  | .WRITE account start stop bytes _ => writePost account start stop bytes before

/-- Equality is over ALL keys and all AccountCopy fields, including accounts
not passed to an instruction. No write-only or selected-marker projection. -/
def fold {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (entry : PhysicalAccountState)
    (log : List (Entry R)) : PhysicalAccountState :=
  log.foldl (effect unsigned signed verifier writePost) entry

/-- The bare endpoint assertion, separated for structural tests. -/
def Endpoint {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21) : Prop :=
  root.post = fold unsigned signed verifier writePost root.pre log

end AspisRefine.Pool.Faithful31
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Payment

/-- ONE proposed runtime question. For the selected committed successful Pool
terminal instruction, the FINAL accounts equal the ordered combined-log fold
from ENTRY. No unlogged account transition can change that endpoint. Source
success and RootSuccess identify the domain, not an assumed marker property.
This clause neither adopts itself nor assumes the correctness of its supplied
primitive interpretations. Apply it only with the existing boundary contracts. -/
def _root_.AspisContracts.RuntimeFaithful31 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ after log,
    run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log) →
    Endpoint unsigned signed verifier writePost log root

end AspisX2
namespace AspisRefine.Pool.Faithful31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open Logged28 Combined30

/-- A structural satisfier for an ACTUAL supplied successful combined log.
It asserts no validity of the synthetic root's body or primitive semantics. -/
theorem satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry : PhysicalAccountState) (log : List (Entry R))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      unsigned signed verifier writePost
      (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
        true (.atom entry (fold unsigned signed verifier writePost entry log))) := by
  intro _ s' log' h'
  have he := Result.ok_injective (h.symm.trans h')
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst log'
  rfl

/-- Unlike children-only clauses, endpoint equality rejects any distinct final
state, including a trailing atom, without inspecting that atom's label. -/
theorem changed_endpoint_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry final : PhysicalAccountState) (log : List (Entry R))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (body : Execution21)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log))
    (different : final ≠ fold unsigned signed verifier writePost entry log) :
    ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      unsigned signed verifier writePost
      (.call ix accounts signers entry final true body) := by
  intro row
  exact different (row rfl s log h)

/-- The contract has no hidden restriction to accounts mentioned in the log. -/
theorem endpoint_at_every_key {R : Type} (unsigned : InvocationPostState)
    (signed : SignedInvocationPostState) (verifier : InvocationPostState)
    (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21)
    (h : Endpoint unsigned signed verifier writePost log root)
    (key : solana_pubkey.Pubkey) :
    root.post key = fold unsigned signed verifier writePost root.pre log key :=
  congrFun h key

/-- Synthetic identity interpretations, used ONLY to test the endpoint formula.
They are not asserted to satisfy poolWriteData or copy visibility on a real run. -/
def identityUnsigned : InvocationPostState := fun _ _ s => s
def identitySigned : SignedInvocationPostState := fun _ _ _ s => s
def identityWrite : WriteDataPostState := fun _ _ _ _ s => s

theorem identity_fold {R : Type} (entry : PhysicalAccountState) (log : List (Entry R)) :
    fold identityUnsigned identitySigned identityUnsigned identityWrite entry log = entry := by
  unfold fold
  induction log generalizing entry with
  | nil => rfl
  | cons e es ih =>
    have he : effect identityUnsigned identitySigned identityUnsigned identityWrite entry e = entry := by
      cases e with
      | pool c => cases c <;> rfl
      | verifier v => cases v; rfl
      | WRITE _ _ _ _ _ => rfl
    rw [List.foldl_cons,he]
    exact ih entry

/-- Same 208/209-byte physical endpoints as STATE's sizedState witness.
Only small width-generic numerals are evaluated here. -/
def sized (program : solana_pubkey.Pubkey) (n : Nat) (bound : n ≤ Usize.max) :
    PhysicalAccountState := fun _ =>
  { copied_owner := program
    copied_lamports := 0#u64
    copied_data := ⟨Slice.from (List.replicate n (0#u8)) (by simpa using bound)⟩ }

def entry208 (program : solana_pubkey.Pubkey) : PhysicalAccountState :=
  sized program 208 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;>
    norm_num [U32.max,U64.max,U32.numBits,U64.numBits])
def final209 (program : solana_pubkey.Pubkey) : PhysicalAccountState :=
  sized program 209 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;>
    norm_num [U32.max,U64.max,U32.numBits,U64.numBits])

/-- Named 209-byte endpoint test, retaining the supplied nonempty source log's
CPI children and appending STATE's trailing atom. This tests the proposed row's
logical content, not joint satisfiability of the adopted primitive contracts.
The general changed_endpoint_violator above applies to those actual supplied
interpretations once their fold is proved. -/
theorem endpoint209_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (log : List (Entry R)) (frames : InvokeRecord R → FrameData)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
      identityUnsigned identitySigned identityUnsigned identityWrite
      (.call ix accounts signers (entry208 program) (final209 program) true
        (.seq (invokeBody (entry208 program) frames (invokes log))
          (.atom (entry208 program) (final209 program)))) := by
  apply changed_endpoint_violator inst program accounts data slot rent r s
    identityUnsigned identitySigned identityUnsigned identityWrite _ _ log ix signers _ h
  rw [identity_fold]
  intro he
  have hn := congrArg (fun st : PhysicalAccountState =>
    (st program).copied_data.deref.val.length) he
  simp only [final209,entry208,sized,alloc.vec.Vec.deref,alloc.vec.Vec.val,
    Slice.from_val,List.length_replicate] at hn
  omega

#print axioms identity_fold
#print axioms endpoint209_violator
#print axioms poolEffect
#print axioms effect
#print axioms fold
#print axioms AspisContracts.RuntimeFaithful31
#print axioms satisfier
#print axioms changed_endpoint_violator
#print axioms endpoint_at_every_key
end AspisRefine.Pool.Faithful31
end
