import AspisStateRawAddress9
import AspisStateRawPoolScope8

/-! F6 admission and authenticated address on the same successful ASQ8 call.
No endpoint or admission fact is assumed; source success comes from the adopted
same-frame compiler instance. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultCons.Trace6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem terminal_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),out)) :
    ∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key := by
  have simulation := run_simulation solana pool accounts data slot rent () []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent () = .ok (.Ok (),()) := simulation.symm
  obtain ⟨inputs,layout,marker,plan,created,rt1,account,load,prepare,index,admission⟩ :=
    terminal_admission eqRow before borrow pool accounts owners data slot rent () () plain
  have layoutSource := prepare_layout_call solana pool accounts inputs rent () rt1 layout marker plan created prepare
  obtain ⟨master,selected,nf,masterIndex,selectedIndex,nullifier,address⟩ :=
    prepare_address9 eqRow bytesRow solana pool accounts inputs rent () rt1 layout marker plan created prepare
  have same := Result.ok_injective (selectedIndex.symm.trans index)
  subst selected
  exact ⟨inputs,layout,account,nf,master,load,layoutSource,index,nullifier,masterIndex,admission,address⟩

/-- Source selection is derived at the actual raw successful ASQ8 root. It
covers both terminal variants; Withdrawal1 is obtained below by case analysis
of this actual loaded request. Raw children are not expanded. -/
theorem raw_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref)) :
    ∃ inputs layout account nf master,
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ¬ Occupied pool before account.key ∧ Address9 pool master.key nf account.key := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  obtain ⟨slot,rent,runSource⟩ := RawPool8.terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  exact terminal_selection9 eqRow bytesRow before borrow pool accounts
    (Initialize11.entry_owner_compat11 accounts _ entryOwner) ix.data.slice slot rent log runSource

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_selection9
#check @raw_selection9
#print axioms terminal_selection9
#print axioms raw_selection9
end AspisRefine.State.RawAdmission9
end
