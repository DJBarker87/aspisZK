import AspisStateRawAdmission9

noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6

/-- Request case analysis makes the actual Withdrawal1 witnesses. The loader,
layout and selected account are outputs of successful source execution. -/
theorem loaded_withdrawal9
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (account : solana_account_info.AccountInfo)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs))
    (plan : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout))
    (index : Slice.index_usize accounts layout.marker_index = .ok account) :
    (∃ pub, inputs.request.public = .PrivateTransfer pub) ∨
    (∃ pub, inputs.request.public = .Withdrawal pub ∧
      RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) account.key pub.nullifier) := by
  cases h : inputs.request.public with
  | PrivateTransfer pub => exact Or.inl ⟨pub,rfl⟩
  | Withdrawal pub => exact Or.inr ⟨pub,rfl,program,tag,inputs,pub,layout,account,load,h,rfl,plan,index,rfl⟩

/-- Any Withdrawal1 tuple on this successful raw frame is the tuple selected
by the source, with admission and address provenance at its actual entry. -/
theorem withdrawal_selection9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (withdrawal : RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧ Address9 pool master.key nf key := by
  obtain ⟨program,tag,inputs,pub,layout,account,load,pubEq,nullEq,plan,index,keyEq⟩ := withdrawal
  obtain ⟨i,l,a,n,m,load',plan',index',null',masterIndex,admission,address⟩ :=
    raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans load))
  subst i
  have layoutEq := core.result.Result.Ok.inj (Result.ok_injective (plan'.symm.trans plan))
  subst l
  have accountEq := Result.ok_injective (index'.symm.trans index)
  subst a
  have nullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok nf := by
    rw [pubEq]
    simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] using congrArg Result.ok nullEq
  have nfEq := Result.ok_injective (null'.symm.trans nullifier)
  subst n
  subst key
  exact ⟨admission,m,masterIndex,address⟩

/-- Equal request nullifiers at two actual successful raw withdrawals with
the same authenticated index-zero master and program select the SAME key.
Address determinism is stronger than requiring deployment equality:
deployment is not an extra marker seed. -/
theorem equal_withdrawals9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey)
    (ix₁ ix₂ : solana_instruction.Instruction)
    (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (signers₁ signers₂ : List solana_pubkey.Pubkey)
    (before₁ after₁ before₂ after₂ : PhysicalAccountState) (body₁ body₂ : Execution21)
    (outcome₁ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (outcome₂ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (owners₁ : AspisContracts.EntryOwner accounts₁ (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (owners₂ : AspisContracts.EntryOwner accounts₂ (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (master₁ master₂ : solana_account_info.AccountInfo)
    (index₁ : Slice.index_usize accounts₁ 0#usize = .ok master₁)
    (index₂ : Slice.index_usize accounts₂ 0#usize = .ok master₂)
    (scope : master₁.key = master₂.key)
    (nf : RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
    (withdrawal₁ : RawDesign1.Withdrawal1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : RawDesign1.Withdrawal1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨_,m₁,hm₁,a₁⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix₁ accounts₁ signers₁ before₁ after₁ body₁ outcome₁ owners₁ borrow₁ key₁ nf withdrawal₁
  obtain ⟨_,m₂,hm₂,a₂⟩ := withdrawal_selection9 eqRow bytesRow sliceEq pool ix₂ accounts₂ signers₂ before₂ after₂ body₂ outcome₂ owners₂ borrow₂ key₂ nf withdrawal₂
  have same₁ := Result.ok_injective (hm₁.symm.trans index₁)
  have same₂ := Result.ok_injective (hm₂.symm.trans index₂)
  subst m₁
  subst m₂
  rw [← scope] at a₂
  exact same_address9 pool master₁.key nf key₁ key₂ a₁ a₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @loaded_withdrawal9
#check @withdrawal_selection9
#check @equal_withdrawals9
#print axioms loaded_withdrawal9
#print axioms withdrawal_selection9
#print axioms equal_withdrawals9
end AspisRefine.State.RawAdmission9
end
