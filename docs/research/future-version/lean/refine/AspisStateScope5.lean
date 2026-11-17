import AspisStateDispatcherLogs5
import contracts.RuntimeFaithful31

/-! Status: target not yet established. These are interface-scope results,
not source marker-mutation witnesses or a marker preservation theorem. -/
namespace AspisRefine.State.Scope5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.Pool.Combined30 AspisRefine.Payment
noncomputable section

/-- The named row constrains no root endpoint when its terminal runner returned
an error. In particular it is not a row about the other three runners. -/
theorem terminal_rejection_faithful {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime after : R)
    (error : solana_program_error.ProgramError) (log : List (Entry R))
    (rejected : run inst program accounts data slot rent runtime [] =
      .ok ((.Err error,after),log))
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (root : Execution21) :
    AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime
      unsigned signed verifier writePost root := by
  intro _ after' log' success
  have he := Result.ok_injective (rejected.symm.trans success)
  have ha := congrArg (fun x => x.1.1) he
  cases ha

/-- A failed call rolls back to its own entry by the reused Execution21
semantics, without any account or marker restriction. This does not identify a
Transaction21.rolledBack endpoint. -/
theorem failed_root_unchanged
    (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
    (body : Execution21) :
    (Execution21.call ix accounts signers before tentative false body).post = before := rfl

/-- The existing transaction carrier deliberately leaves the rollback
interpretation open. Even a realised rejected source call does not force it
to equal entry. This is an open-model witness, not actual validator execution. -/
theorem rejected_source_rollback_countermodel
    (r : PaymentRun19) (error : solana_program_error.ProgramError)
    (rejected : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      r.program r.accounts r.data r.slot r.rent r.before = .ok (.Err error,r.after))
    (ix : solana_instruction.Instruction)
    (program : ix.program_id = r.program) (data : ix.data.slice = r.data)
    (entry arbitrary : PhysicalAccountState) :
    ∃ t : Transaction21,
      TransactionRealisation21 (fun _ _ => True) (fun _ _ _ _ _ _ _ => True)
        (fun _ _ _ _ => True) r t ∧
      t.committed = false ∧ t.entry = entry ∧ t.after = arbitrary := by
  let root := Execution21.call ix r.accounts [] entry entry false (.atom entry entry)
  let t : Transaction21 := ⟨[root],entry,entry,entry,arbitrary,false⟩
  refine ⟨t,?_,rfl,rfl,rfl⟩
  refine ⟨True.intro,(fun _ => True.intro),?_,?_,?_,root,by simp [t],?_⟩
  · exact Thread21.cons root [] entry entry rfl (Thread21.nil entry)
  · intro e he
    have eq : e = root := by simpa only [t,List.mem_singleton] using he
    subst e
    exact ⟨True.intro,True.intro,rfl,rfl⟩
  · constructor
    · intro bad
      cases bad
    · intro allSuccess
      have bad := allSuccess root (by simp [t])
      cases bad
  · exact ⟨program,data,rfl,.Err error,rejected,rfl⟩

set_option pp.fullNames true in
#check @terminal_rejection_faithful
set_option pp.fullNames true in
#check @failed_root_unchanged
set_option pp.fullNames true in
#check @rejected_source_rollback_countermodel
#print axioms terminal_rejection_faithful
#print axioms failed_root_unchanged
#print axioms rejected_source_rollback_countermodel
end
end AspisRefine.State.Scope5
