import AspisStateRawSpend13

/-! ASQ8 classification on the unchanged raw Execution21 carrier. Source
success is obtained from RuntimePoolOutcome3, not from a Spend1 premise.
Both constructors of the actual payment enum are covered. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open RawDesign1
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The emitted payment accessor is total on both actual request kinds. -/
theorem payment_nullifier_total14
    (payment : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1) :
    ∃ nf : Nullifier1,
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier payment = .ok nf := by
  cases payment <;> exact ⟨_,rfl⟩

/-- Successful terminal source forces the loader and planner to succeed and
selects an actual marker account. No owner/borrow/address hypothesis is needed
for classification; those are retained by the separate admission theorems. -/
theorem terminal_classification14
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana pool accounts data slot rent () [] = .ok ((.Ok (),()),out)) :
    ∃ inputs layout account nf,
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf := by
  have simulation := run_simulation solana pool accounts data slot rent () []
  unfold Projects at simulation
  rw [h] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts data slot rent () = .ok (.Ok (),()) := simulation.symm
  obtain ⟨hostOut,hhost⟩ := terminal_process_call solana pool accounts data slot rent () () plain
  obtain ⟨inputs,layout,marker,plan,created,rt1,rt2,host1,verified,master,image,
    load,prepare,verify,masterIndex,settle,encoded,write⟩ :=
    terminal_handler_calls solana _ pool accounts data slot rent () () () hostOut hhost
  have planned := prepare_layout_call solana pool accounts inputs rent () rt1 layout marker plan created prepare
  obtain ⟨laneAccount,pageAccount,account,pageWrite,laneEnd,laneIndex,index,rest⟩ :=
    terminal_write_boundaries accounts layout inputs.lane verified image created write
  obtain ⟨nf,nullifier⟩ := payment_nullifier_total14 inputs.request.public
  exact ⟨inputs,layout,account,nf,load,planned,index,nullifier⟩

/-- CLASSIFICATION COMPLETENESS: every successful raw Pool ASQ8 call is a
Spend1, with its source-loaded request, actual selected key and nullifier.
The sole runtime premise is the adopted same-frame compiler instance. -/
theorem successful_asq8_is_spend14
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    ∃ key nf, Spend1 pool (.call ix accounts signers before after true body) key nf := by
  obtain ⟨source,log,computed⟩ := outcome program rfl
  obtain ⟨slot,rent,terminal⟩ := RawPool8.terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  obtain ⟨inputs,layout,account,nf,load,planned,index,nullifier⟩ :=
    terminal_classification14 pool accounts ix.data.slice slot rent log terminal
  exact ⟨account.key,nf,program,tag,inputs,layout,account,load,nullifier,planned,index,rfl⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @payment_nullifier_total14
#check @terminal_classification14
#check @successful_asq8_is_spend14
#print axioms payment_nullifier_total14
#print axioms terminal_classification14
#print axioms successful_asq8_is_spend14
end AspisRefine.State.RawSpend13
end
