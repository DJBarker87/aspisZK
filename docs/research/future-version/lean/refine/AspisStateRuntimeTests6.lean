import AspisStateRuntime6

/-! Status: target not yet established. Structural consistency/violator tests
for the two round-6 formulas. Not a joint satisfiability result for all adopted
primitive semantics, nor a real validator execution or source mutation. -/
noncomputable section
namespace AspisRefine.State.Runtime6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

/-- Both formulas coexist with any supplied actual successful processor
log. The separate failed test transaction has the identity rollback. -/
theorem structural_joint_satisfier
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (entry : PhysicalAccountState) (ix : solana_instruction.Instruction)
    (signers : List solana_pubkey.Pubkey)
    (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
    ∃ (root : Execution21) (transaction : Transaction21),
      AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost root ∧
      root.RootSuccess ∧ root.pre = entry ∧
      AspisContracts.RuntimeAtomic6 transaction ∧ transaction.committed = false ∧
      transaction.before = entry := by
  obtain ⟨log,computed⟩ := Log5.process_success_logged program accounts data success
  let final := fold unsigned signed verifier writePost entry log
  let root : Execution21 := .call ix accounts signers entry final true (.atom entry final)
  let transaction : Transaction21 := ⟨[],entry,entry,entry,entry,false⟩
  refine ⟨root,transaction,?_,rfl,rfl,?_,rfl,rfl⟩
  · exact pool_satisfier program accounts data unsigned signed verifier writePost
      entry log ix signers computed
  · intro _
    rfl

/-- A nonidentity failed rollback violates RuntimeAtomic6, including when
instruction lists and other carrier endpoints impose no extra restrictions. -/
theorem atomic_endpoint_violator (entry different : PhysicalAccountState)
    (changed : different ≠ entry) :
    ¬ AspisContracts.RuntimeAtomic6
      (⟨[],entry,entry,entry,different,false⟩ : Transaction21) := by
  intro row
  exact changed (row rfl)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @structural_joint_satisfier
#check @atomic_endpoint_violator
#print axioms structural_joint_satisfier
#print axioms atomic_endpoint_violator
end AspisRefine.State.Runtime6
end
