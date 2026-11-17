import AspisStateDispatcherLogs5
import contracts.RuntimeFaithful31

/-! Status: target not yet established.
RuntimeFaithfulPool6 and RuntimeAtomic6 instantiate the already-adopted runtime
class (OWNER-DECISIONS-20261117 item 7), per STATE round 6. They are hypotheses,
not new axioms. All four primitive interpretations are exactly Faithful31's.
The original RuntimeFaithful31 is neither edited nor strengthened. -/
noncomputable section
namespace AspisRefine.State.Runtime6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

/-- Shared endpoint formula, indexed only by the computed successful logs.
This definition is logical factoring, not a further runtime clause. -/
def FaithfulLogs6 {R : Type} (successLogs : List (Entry R) → Prop)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  root.RootSuccess → ∀ log, successLogs log →
    Endpoint unsigned signed verifier writePost log root

/-- Every committed successful emitted processor root: all keys and all
AccountCopy fields equal the same ordered fold used by RuntimeFaithful31.
The log is computed by round 5, never supplied as a preservation premise.
As with RuntimeFaithful31, source/root occurrence identity is an application
obligation; the row is universally parameterized by the selected occurrence. -/
def _root_.AspisContracts.RuntimeFaithfulPool6
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) : Prop :=
  FaithfulLogs6 (fun log => Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    unsigned signed verifier writePost root

/-- Failed transaction atomicity over the Transaction21 BEFORE endpoint.
This is literal whole-account equality, including lamports. It does not
silently replace before with Transaction21.entry (the post-fee endpoint).
It is recorded as the same adopted runtime class, as directed in round 6. -/
def _root_.AspisContracts.RuntimeAtomic6 (transaction : Transaction21) : Prop :=
  transaction.committed = false → transaction.after = transaction.before

/-- The terminal instantiation of the shared formula is EXACTLY the existing
RuntimeFaithful31, for arbitrary R and the original runtime instance. -/
theorem terminal_instance_eq31 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21) :
    FaithfulLogs6 (fun log => ∃ after,
      run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log))
      unsigned signed verifier writePost root ↔
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime
      unsigned signed verifier writePost root := by
  constructor
  · intro row committed after log success
    exact row committed log ⟨after,success⟩
  · intro row committed log success
    obtain ⟨after,success⟩ := success
    exact row committed after log success

/-- All successful source roots have a computed log and its exact physical
endpoint under the named general runtime hypothesis. No marker conclusion. -/
theorem process_endpoint
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21)
    (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data
      unsigned signed verifier writePost root)
    (committed : root.RootSuccess)
    (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
    ∃ log, Log5.processTrace5 program accounts data [] = .ok (.Ok (),log) ∧
      root.post = fold unsigned signed verifier writePost root.pre log := by
  obtain ⟨log,computed⟩ := Log5.process_success_logged program accounts data success
  exact ⟨log,computed,runtimeFaithfulPool6 committed log computed⟩

/-- Atomicity preserves every account, including accounts absent from all
instruction account lists. No RootSuccess, marker type, or source assumption. -/
theorem failed_transaction_unchanged (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
    transaction.after key = transaction.before key :=
  congrFun (runtimeAtomic6 failed) key

/-- Requested owner/length/data projection, in fact for EVERY account on a
failed transaction. The committed-success marker case is a separate obligation. -/
theorem failed_transaction_fields (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
    (transaction.after key).copied_owner = (transaction.before key).copied_owner ∧
    (transaction.after key).copied_data.deref.val.length =
      (transaction.before key).copied_data.deref.val.length ∧
    (transaction.after key).copied_data = (transaction.before key).copied_data := by
  rw [failed_transaction_unchanged transaction runtimeAtomic6 failed key]
  exact ⟨rfl,rfl,rfl⟩

/-- Structural satisfier for a supplied ACTUAL successful processor log.
No validity of the primitive interpretations or synthetic root is asserted. -/
theorem pool_satisfier
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log)) :
    AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
      (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
        true (.atom entry (fold unsigned signed verifier writePost entry log))) := by
  intro _ other computed
  have he := Result.ok_injective (success.symm.trans computed)
  have hl := congrArg Prod.snd he
  dsimp only at hl
  subst other
  rfl

/-- A distinct endpoint violates the general row at the supplied actual log. -/
theorem pool_endpoint_violator
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry final : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey) (body : Execution21)
    (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    (different : final ≠ fold unsigned signed verifier writePost entry log) :
    ¬ AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
      (.call ix accounts signers entry final true body) := by
  intro row
  exact different (row rfl log success)

/-- The existing carrier leaves rollback open; this row rules out precisely
nonidentity failed endpoints, without imposing any successful-transaction clause. -/
theorem atomic_iff (transaction : Transaction21) (failed : transaction.committed = false) :
    AspisContracts.RuntimeAtomic6 transaction ↔ transaction.rolledBack = transaction.before := by
  simp only [AspisContracts.RuntimeAtomic6,Transaction21.after,failed,Bool.false_eq_true,
    ↓reduceIte,true_implies]

set_option pp.fullNames true
set_option pp.piBinderNames true
#print AspisContracts.RuntimeFaithfulPool6
#print FaithfulLogs6
#print AspisContracts.RuntimeAtomic6
#check @terminal_instance_eq31
#check @process_endpoint
#check @failed_transaction_unchanged
#check @failed_transaction_fields
#check @pool_satisfier
#check @pool_endpoint_violator
#check @atomic_iff
#print axioms AspisContracts.RuntimeFaithfulPool6
#print axioms AspisContracts.RuntimeAtomic6
#print axioms terminal_instance_eq31
#print axioms process_endpoint
#print axioms failed_transaction_unchanged
#print axioms failed_transaction_fields
#print axioms pool_satisfier
#print axioms pool_endpoint_violator
#print axioms atomic_iff
end AspisRefine.State.Runtime6
end
