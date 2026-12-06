import AspisStateInitializeToken11

/-! Status: target not yet established. Exact AS8I Token log suffix,
using the existing CallRecord/Entry carrier, not a new transaction model. -/
noncomputable section
namespace AspisRefine.State.Initialize11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30

/-- The actual logging runtime emits the copy-one Token call as its final
entry. Every earlier System entry is retained in `pre`, in original order. -/
theorem initialize_computed_token11 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (r out : R) (log : List (CallRecord R)) (program pool : solana_pubkey.Pubkey)
    (mint account token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account (logged inst) (r,[]) program pool mint account token
      payer payerOwner system .CreateAndInitialize = .ok (.Ok (),(out,log))) :
    ∃ prior pre ix copy,
      inst.invoke_copy_v1 prior ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize = .ok (.Ok copy,out) ∧
      log = pre ++ [.invoke_copy_v1 prior out ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize (.Ok copy)] ∧
      (∀ key, instructionWritable ix key ↔ key = account.key) := by
  obtain ⟨⟨prior,pre⟩,ix,copy,call,writable⟩ :=
    initialize_token_call11 (logged inst) metas clone (r,[]) (out,log) program pool
      mint account token payer system payerOwner h
  dsimp only [logged] at call
  obtain ⟨raw,equation⟩ := appendCall_inv prior out pre log _ _ _ call
  exact ⟨prior,pre,ix,copy,raw,equation,writable⟩

/-- The exact Token entry excludes EVERY old marker under the actual accepted
vault plan. The physical entry state and later runtime/predecessor are kept
separate: writability is determined by source metadata, not by a post-CPI parse. -/
theorem initialize_computed_marker_exclusion11 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program pool systemIdKey : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok systemIdKey)
    (programDistinct : program ≠ systemIdKey)
    (r out : R) (log : List (CallRecord R))
    (mint account token payer system : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (before account.key).copied_owner)
    (planned : processor.plan_vault_initialization program pool mint.key account =
      .ok (.Ok .CreateAndInitialize))
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account (logged inst) (r,[]) program pool mint account token
      payer payerOwner system .CreateAndInitialize = .ok (.Ok (),(out,log))) :
    ∃ prior pre ix copy,
      inst.invoke_copy_v1 prior ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize = .ok (.Ok copy,out) ∧
      log = pre ++ [.invoke_copy_v1 prior out ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize (.Ok copy)] ∧
      ∀ key, Fold8.ExistingMarker8 program before key → ¬ instructionWritable ix key := by
  obtain ⟨prior,pre,ix,copy,raw,logEq,writable⟩ := initialize_computed_token11 inst metas clone
    r out log program pool mint account token payer system payerOwner h
  refine ⟨prior,pre,ix,copy,raw,logEq,?_⟩
  intro key marker yes
  have same := (writable key).mp yes
  subst key
  exact vault_plan_excludes_marker11 eqRow before borrow program pool mint.key systemIdKey
    systemId programDistinct account ownerRead .CreateAndInitialize planned marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_computed_token11
#check @initialize_computed_marker_exclusion11
#print axioms initialize_computed_token11
#print axioms initialize_computed_marker_exclusion11
end AspisRefine.State.Initialize11
end
