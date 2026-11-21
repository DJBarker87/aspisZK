import AspisWithdrawJointWitness25
import AspisWithdrawLayer2Plug25

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix25
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21

/-- The round-24 legacy clause is the first disjunct of the round-25 clause: with zero policy flags the
second (V2) disjunct is excluded. -/
theorem registered_of_legacy25 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (a : Fin 17 → solana_account_info.AccountInfo) (program : Array U8 32#usize)
    (flag : policy.flags = 0#u8) (h : RegisteredProgram25 policy a program) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program := by
  rcases h with ⟨_,v1⟩ | ⟨nonzero,_⟩
  · exact v1
  · exfalso
    apply nonzero
    rw [flag]
    decide

#print axioms registry_auth25
#print axioms complete_observed25
#print axioms closed_groups25
#print axioms relative_coherent25
#print axioms from_entry_program25
#print axioms decode_of_result_ok25
#print axioms authenticate_v2_entry25
#print axioms v1_branch_entry25
#print axioms authenticated_registered25
#print axioms dispatch_registered25
#print axioms withdraw_layer1_25
#print axioms statement25_to18
#print axioms registered_of_legacy25
#print axioms relative_whole_and_consistent25
#print axioms withdraw_layer2_with_debit25
end AspisRefine.BorrowFix25
end
