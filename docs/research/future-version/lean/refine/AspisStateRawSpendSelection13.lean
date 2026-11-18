import AspisStateRawSpend13

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
/-- Any Withdrawal1 tuple on this successful raw frame is the tuple selected
by the source, with admission and address provenance at its actual entry. -/
theorem spend_selection13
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
    (withdrawal : Spend1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧ RawAdmission9.Address9 pool master.key nf key := by
  obtain ⟨program,tag,inputs,layout,account,load,nullifier,plan,index,keyEq⟩ := withdrawal
  obtain ⟨i,l,a,n,m,load',plan',index',null',masterIndex,admission,address⟩ :=
    RawAdmission9.raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans load))
  subst i
  have layoutEq := core.result.Result.Ok.inj (Result.ok_injective (plan'.symm.trans plan))
  subst l
  have accountEq := Result.ok_injective (index'.symm.trans index)
  subst a
  have nfEq := Result.ok_injective (null'.symm.trans nullifier)
  subst n
  subst key
  exact ⟨admission,m,masterIndex,address⟩

/-- Equal request nullifiers at two actual successful raw withdrawals with
the same authenticated index-zero master and program select the SAME key.
Address determinism is stronger than requiring deployment equality:
deployment is not an extra marker seed. -/
theorem equal_spends13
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
    (withdrawal₁ : Spend1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : Spend1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨_,m₁,hm₁,a₁⟩ := spend_selection13 eqRow bytesRow sliceEq pool ix₁ accounts₁ signers₁ before₁ after₁ body₁ outcome₁ owners₁ borrow₁ key₁ nf withdrawal₁
  obtain ⟨_,m₂,hm₂,a₂⟩ := spend_selection13 eqRow bytesRow sliceEq pool ix₂ accounts₂ signers₂ before₂ after₂ body₂ outcome₂ owners₂ borrow₂ key₂ nf withdrawal₂
  have same₁ := Result.ok_injective (hm₁.symm.trans index₁)
  have same₂ := Result.ok_injective (hm₂.symm.trans index₂)
  subst m₁
  subst m₂
  rw [← scope] at a₂
  exact RawAdmission9.same_address9 pool master₁.key nf key₁ key₂ a₁ a₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @spend_selection13
#check @equal_spends13
#print axioms spend_selection13
#print axioms equal_spends13
end AspisRefine.State.RawSpend13
end
