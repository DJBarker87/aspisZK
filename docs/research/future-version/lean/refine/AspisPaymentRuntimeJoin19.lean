import AspisPaymentRuntimeTargets

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

/-- RETURN-LAST is discharged by the exact remaining RETURN-SUFFIX row and
the atomic form-5 row. No claim about a validator trace follows merely from
the pure source setter returning ok. -/
theorem return_last_of_setter_suffix
    (dc : DataCells) (lc : LamportCells) (selected : solana_pubkey.Pubkey)
    (writes : InvocationWrites)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (suffix : Targets.SetterSuffix dc lc selected writes setWrites) :
    Targets.ReturnLast dc lc selected writes := by
  intro ix infos bytes call hid hp h
  obtain ⟨prior,ht⟩ := suffix ix infos bytes call hid hp h
  obtain ⟨data,hbytes,hset⟩ := payment_form5_write setWrites form5 ix.program_id
    (paymentCpiEntry dc lc infos) ix.data.slice bytes hp h
  refine ⟨prior,data,hbytes,?_⟩
  rw [ht,hset]
  simp only [bind_ok]

/-- The successful source call's bytes are visible through the actual
form-6 boundary, conditional on the precisely named final-suffix row. -/
theorem runtime_join_of_setter_suffix
    (dc : DataCells) (lc : LamportCells) (selected : solana_pubkey.Pubkey)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (suffix : Targets.SetterSuffix dc lc selected writes setWrites)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (bytes : Array U8 792#usize) (call : Targets.PaymentCall ix infos)
    (hid : ix.program_id = selected)
    (hp : AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos)
      ix.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction ix.program_id
      (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok ())) :
    ∃ data, data.slice.val = bytes.val ∧
      AspisX2.account_write.invoke_for_return_data_v1 ix infos =
        .ok (.Ok (some (ix.program_id,data))) ∧
      ConcreteVerifierAccepts dc lc ix infos (some (ix.program_id,data)) := by
  obtain ⟨prior,ht⟩ := suffix ix infos bytes call hid hp h
  exact payment_runtime_from_forms dc lc writes form6 setWrites form5 ix infos prior bytes hp h ht

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @return_last_of_setter_suffix
#print axioms return_last_of_setter_suffix
#check @runtime_join_of_setter_suffix
#print axioms runtime_join_of_setter_suffix
end AspisRefine.Payment
end
