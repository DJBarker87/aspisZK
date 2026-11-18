import AspisStateRawScope9
import AspisPoolTerminalRequestTransport

/-! Explicit authentication of the source scope used in F6's address join.
These reuse the accepted loader/validator refinements. -/
noncomputable section
namespace AspisRefine.State.RawAdmission9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment

/-- The actual loaded withdrawal binds Pool/deployment bytes to the parsed
master and its emitted PDA check, and decodes that master from entry bytes. -/
theorem authenticated_scope9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (request : inputs.request.public = .Withdrawal pub) :
    ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧
      solana_pubkey.Pubkey.to_bytes master.key = .ok pub.pool ∧
      inputs.master.identity.pool = pub.pool ∧
      pub.deployment_domain = inputs.master.identity.deployment_domain ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
        (before master.key).copied_data.deref = .ok (.Ok inputs.master) ∧
      master.owner = pool ∧ pair_forest.master_address_matches pool inputs.master master.key = .ok true := by
  obtain ⟨master,checkpoint,lane,requestBytes,mi,ci,li,decoded,requestDecode,validated⟩ :=
    terminal_load_calls pool accounts data inputs load
  obtain ⟨bytes,identity,deployment⟩ := withdrawal_request_master pool master checkpoint lane
    inputs.master inputs.checkpoint inputs.lane inputs.request pub request validated
  obtain ⟨physical,owner,pda⟩ := terminal_master_data eqRow
    (fun key => (before key).copied_data.deref) borrow pool master inputs.master decoded
  exact ⟨master,mi,bytes,identity,deployment,physical,owner,pda⟩

/-- Equal authenticated public Pool bytes recover the SAME actual master key
through the SDK bytes inverse. Deployment equality remains explicit as the
scope being compared; the stronger address law does not use it as a seed. -/
theorem public_scope_master9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (before₁ before₂ : PhysicalAccountState)
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (data₁ data₂ : Slice U8) (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (pub₁ pub₂ : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load₁ : pair_forest.load_terminal_inputs_v1 pool accounts₁ data₁ = .ok (.Ok inputs₁))
    (load₂ : pair_forest.load_terminal_inputs_v1 pool accounts₂ data₂ = .ok (.Ok inputs₂))
    (request₁ : inputs₁.request.public = .Withdrawal pub₁)
    (request₂ : inputs₂.request.public = .Withdrawal pub₂)
    (samePool : pub₁.pool = pub₂.pool)
    (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain) :
    ∃ master₁ master₂, Slice.index_usize accounts₁ 0#usize = .ok master₁ ∧
      Slice.index_usize accounts₂ 0#usize = .ok master₂ ∧ master₁.key = master₂.key ∧
      inputs₁.master.identity.deployment_domain = inputs₂.master.identity.deployment_domain := by
  obtain ⟨m₁,i₁,b₁,_,d₁,_⟩ := authenticated_scope9 eqRow before₁ borrow₁ pool accounts₁ data₁ inputs₁ pub₁ load₁ request₁
  obtain ⟨m₂,i₂,b₂,_,d₂,_⟩ := authenticated_scope9 eqRow before₂ borrow₂ pool accounts₂ data₂ inputs₂ pub₂ load₂ request₂
  have k₁ := bytesRow.1 m₁.key pub₁.pool b₁
  have k₂ := bytesRow.1 m₂.key pub₂.pool b₂
  rw [← samePool] at k₂
  exact ⟨m₁,m₂,i₁,i₂,Result.ok_injective (k₁.symm.trans k₂),d₁.symm.trans (sameDeployment.trans d₂)⟩

/-- The public-field version of the raw address join. Loaded request equations
are observations on THESE raw inputs; authentication and master equality are
derived, not supplied. The endpoint/admission conjunction is f6_same_frame9. -/
theorem equal_authenticated_withdrawals9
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
    (inputs₁ inputs₂ : pair_forest.TerminalInputsV1)
    (pub₁ pub₂ : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (load₁ : pair_forest.load_terminal_inputs_v1 pool accounts₁ ix₁.data.slice = .ok (.Ok inputs₁))
    (load₂ : pair_forest.load_terminal_inputs_v1 pool accounts₂ ix₂.data.slice = .ok (.Ok inputs₂))
    (request₁ : inputs₁.request.public = .Withdrawal pub₁)
    (request₂ : inputs₂.request.public = .Withdrawal pub₂)
    (samePool : pub₁.pool = pub₂.pool)
    (sameDeployment : pub₁.deployment_domain = pub₂.deployment_domain)
    (nf : RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
    (withdrawal₁ : RawDesign1.Withdrawal1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : RawDesign1.Withdrawal1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨m₁,m₂,i₁,i₂,scope,_⟩ := public_scope_master9 eqRow bytesRow before₁ before₂ borrow₁ borrow₂
    pool accounts₁ accounts₂ ix₁.data.slice ix₂.data.slice inputs₁ inputs₂ pub₁ pub₂ load₁ load₂
    request₁ request₂ samePool sameDeployment
  exact equal_withdrawals9 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂
    before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owners₁ owners₂ borrow₁ borrow₂
    m₁ m₂ i₁ i₂ scope nf key₁ key₂ withdrawal₁ withdrawal₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @authenticated_scope9
#check @public_scope_master9
#check @equal_authenticated_withdrawals9
#print axioms authenticated_scope9
#print axioms public_scope_master9
#print axioms equal_authenticated_withdrawals9
end AspisRefine.State.RawAdmission9
end
