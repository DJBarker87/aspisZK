import AspisPoolRuntimeWorld
import AspisPoolPhysicalSettlement

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Interpret the same two source-validated copies at this CPI's physical
post-state. All key and amount facts come from the source delta check. -/
theorem copied_delta_physical
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (tokens : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back)
    (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (hi : vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back))
    (hcall : executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)))
    (hdelta : vault.validate_exact_withdrawal_delta_v1 tokens p v.copied_data.deref d.copied_data.deref = .ok (.Ok ())) :
    AspisPayout.DeltaOk (payoutPlan p) (worldOfData (postData p.instruction (Array.to_slice infos) seeds)) := by
  obtain ⟨mint,va,da,authority,program,hm,hv,hd,ha,ht,hinfo⟩ :=
    withdrawal_infos_order clone tokens infos back hi
  obtain ⟨va',da',hv',hd',hvk,hdk⟩ := delta_account_keys eqContract tokens p _ _ hdelta
  have ev : va = va' := Result.ok_injective (hv.symm.trans hv')
  have ed : da = da' := Result.ok_injective (hd.symm.trans hd')
  subst va'
  subst da'
  have hfirst : Slice.index_usize (Array.to_slice infos) 0#usize = .ok va := by
    simp [hinfo,Array.to_slice,Array.make,Slice.index_usize]
  have hsecond : Slice.index_usize (Array.to_slice infos) 2#usize = .ok da := by
    simp [hinfo,Array.to_slice,Array.make,Slice.index_usize]
  obtain ⟨hvb,hdb⟩ := visibility _ _ _ _ _ _ _ _ _ hcall hfirst hsecond
  rw [hvk] at hvb
  rw [hdk] at hdb
  obtain ⟨vs,ds,hvs,hds,hvm,hdm,hva,hvamt,hdamt⟩ :=
    exact_delta_values eqContract tokens p _ _ hdelta
  rw [hvb] at hvs
  rw [hdb] at hds
  simp only [AspisPayout.DeltaOk,payoutPlan]
  rw [worldOfData_parsed _ _ _ hvs,worldOfData_parsed _ _ _ hds]
  exact ⟨hvm,hdm,hva,congrArg UScalar.val hvamt,congrArg UScalar.val hdamt⟩

#print axioms copied_delta_physical
end AspisRefine.Pool
