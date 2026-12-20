import E2EHarvestAdapterRoute

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open aspis_statement.pool_v1.pair_forest_terminal
attribute [local instance] Classical.propDecidable

abbrev Setter := solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites

/-- Earlier writes from the adapter (including children) precede the wrapper setter.
A successful no-output route keeps them, so an observed buffer alone cannot select a route. -/
def wrapperWrites (setWrites : Setter) (prior : ReturnWrites) (program : solana_pubkey.Pubkey)
    (ac : Slice solana_account_info.AccountInfo) (data : Slice U8) :
    Result (core.result.Result ReturnWrites solana_program_error.ProgramError) := do
  let gate ← pool_route.admitted data
  if gate then
    let r ← r1_pool_adapter.process program ac data
    match r with
    | .Err e => .ok (.Err e)
    | .Ok none => .ok (.Ok prior)
    | .Ok (some bytes) =>
      set_return_data_v1 (Array.to_slice bytes)
      let ws ← setWrites program (Array.to_slice bytes)
      .ok (.Ok (prior ++ ws))
  else .ok (.Err .InvalidInstructionData)

theorem wrapper_success {setWrites : Setter} {prior log : ReturnWrites} {program : solana_pubkey.Pubkey}
    {ac : Slice solana_account_info.AccountInfo} {data : Slice U8}
    (run : wrapperWrites setWrites prior program ac data = .ok (.Ok log)) :
    process_r1_cost_probe_instruction program ac data = .ok (.Ok ()) := by
  unfold wrapperWrites at run
  obtain ⟨gate,hg,run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
  cases gate with
  | false => cases Result.ok_injective run
  | true =>
    obtain ⟨r,hr,run⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
    cases r with
    | Err e => cases Result.ok_injective run
    | Ok o =>
      unfold process_r1_cost_probe_instruction
      simp only [hg, ite_true, hr, bind_tc_eq, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases o with
      | none => rfl
      | some bytes =>
        obtain ⟨⟨⟩,hs,_⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ run
        simp only [Aeneas.Std.lift, hs, bind_ok]

theorem attributed_from_writes
    {dc : DataCells} {lc : LamportCells} {H : AspisRefine.Oracle}
    {ix : AspisX2.solana_instruction.Instruction} {infos : Slice AspisX2.solana_account_info.AccountInfo}
    {writes : InvocationWrites} {setWrites : Setter}
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (accepted : SnapshotAccepted dc lc H ix infos)
    (linked : ∀ log, writes ix infos = .ok (.Ok log) → ∃ prior,
      wrapperWrites setWrites prior ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok log))
    (ret : AspisX2.InvocationReturnData)
    (returned : AspisX2.account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok ret)) :
    ConcreteVerifierAccepts dc lc ix infos ret := by
  have actual := returned
  rw [form6] at actual
  obtain ⟨r, hr, actual⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ actual
  cases r with
  | Err e => cases Result.ok_injective actual
  | Ok log =>
    obtain ⟨prior, matched⟩ := linked log hr
    have ran := wrapper_success matched
    obtain ⟨bytes,hp⟩ := process_payment_route _ _ _ (accepted_magic accepted) ran
    obtain ⟨admit,set⟩ := AspisRefine.Adapter.instruction_emits_buffer _ _ _ _ hp ran
    obtain ⟨v, hv, hw⟩ := payment_form5_write setWrites form5 _ _ _ _ hp ran
    simp only [wrapperWrites,admit,hp,set,hw,ite_true,bind_tc_eq,bind_ok] at matched
    have shape := core.result.Result.Ok.inj (Result.ok_injective matched)
    rw [← shape] at hr
    obtain ⟨same,graph,_⟩ := payment_runtime_graph dc lc writes form6 ix infos prior bytes v hp ran hr hv
    have eq := core.result.Result.Ok.inj (Result.ok_injective (same.symm.trans returned))
    exact eq ▸ graph

#print axioms wrapper_success
#print axioms attributed_from_writes
end AspisE2E.PortH.G1
