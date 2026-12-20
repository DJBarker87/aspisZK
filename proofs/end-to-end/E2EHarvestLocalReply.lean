import E2EHarvestWrapperWrites
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable


/-- The reached call supplies its own history and the result of the
unfiltered getter after that history. No common history is needed across
two invocations with identical arguments. -/
def ReplyObservation (dc : DataCells) (lc : LamportCells) (setter : Setter)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (ret : AspisX2.InvocationReturnData) : Prop :=
  ∃ prior log, wrapperWrites setter prior ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice =
    .ok (.Ok log) ∧ observeWrites log = ret

theorem concrete_of_observation
    {dc : DataCells} {lc : LamportCells} {H : AspisRefine.Oracle}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {setter : Setter} {ret : AspisX2.InvocationReturnData}
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setter)
    (accepted : SnapshotAccepted dc lc H ix infos)
    (obs : ReplyObservation dc lc setter ix infos ret) :
    ConcreteVerifierAccepts dc lc ix infos ret := by
  obtain ⟨prior, log, matched, rfl⟩ := obs
  have ran := wrapper_success matched
  obtain ⟨bytes,hp⟩ := process_payment_route _ _ _ (accepted_magic accepted) ran
  obtain ⟨admit,set⟩ := AspisRefine.Adapter.instruction_emits_buffer _ _ _ _ hp ran
  obtain ⟨v, hv, hw⟩ := payment_form5_write setter form5 _ _ _ _ hp ran
  simp only [wrapperWrites,admit,hp,set,hw,ite_true,bind_tc_eq,bind_ok] at matched
  have shape := core.result.Result.Ok.inj (Result.ok_injective matched)
  rw [← shape, (payment_return_shape prior ix.program_id bytes v hv).1]
  exact concrete_of_execution dc lc ix infos bytes v hp ran hv

theorem observation_of_writes
    {dc : DataCells} {lc : LamportCells}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {writes : InvocationWrites} {setter : Setter} {ret : AspisX2.InvocationReturnData}
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (linked : ∀ log, writes ix infos = .ok (.Ok log) → ∃ prior,
      wrapperWrites setter prior ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok log))
    (returned : AspisX2.account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok ret)) :
    ReplyObservation dc lc setter ix infos ret := by
  rw [form6] at returned
  obtain ⟨r, hr, returned⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ returned
  cases r with
  | Err e => cases Result.ok_injective returned
  | Ok log =>
    obtain ⟨prior, matched⟩ := linked log hr
    exact ⟨prior, log, matched, core.result.Result.Ok.inj (Result.ok_injective returned)⟩

#print axioms concrete_of_observation
#print axioms observation_of_writes
end AspisE2E.PortH.G1
