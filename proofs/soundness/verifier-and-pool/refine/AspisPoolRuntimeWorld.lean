import AspisPoolWithdrawalModel
import AspisPoolWithdrawalInfos
import AspisPoolWithdrawalSettle
import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoData

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Parse every address in a data state. This uses no selected plan and does
not manufacture a two-address background or a frame condition. -/
noncomputable def worldOfData (data : solana_pubkey.Pubkey → Slice U8) :
    AspisPayout.World solana_pubkey.Pubkey := by
  classical
  exact fun key => if h : ∃ token, vault.parse_legacy_token_account_v1 (data key) = .ok (.Ok token)
    then some (tokenView h.choose) else none

theorem worldOfData_parsed (data : solana_pubkey.Pubkey → Slice U8)
    (key : solana_pubkey.Pubkey) (token : vault.LegacyTokenAccountV1)
    (h : vault.parse_legacy_token_account_v1 (data key) = .ok (.Ok token)) :
    worldOfData data key = some (tokenView token) := by
  classical
  have he : ∃ t, vault.parse_legacy_token_account_v1 (data key) = .ok (.Ok t) := ⟨token,h⟩
  have ht : he.choose = token :=
    core.result.Result.Ok.inj (Result.ok_injective (he.choose_spec.symm.trans h))
  simp only [worldOfData,dif_pos he,ht]

/-- The actual delta validator authenticates both account keys against the
plan. These are the same slots later permuted into CPI indices 0 and 2. -/
theorem delta_account_keys
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ va da,
      Slice.index_usize accounts 1#usize = .ok va ∧
      Slice.index_usize accounts 2#usize = .ok da ∧
      va.key = p.vault ∧ da.key = p.destination := by
  unfold vault.validate_exact_withdrawal_delta_v1 at h
  obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨mint,va,da,authority,token,hm,hv,hd,ha,ht,he,distinct⟩ :=
      withdrawal_five_values eqContract accounts five back hf
    subst five
    simp [Array.index_usize,Array.make] at h
    accepted_steps h
    all_goals
      exact ⟨va,da,hv,hd,key_eq_of_ne_false eqContract _ _ (by assumption),
        key_eq_of_ne_false eqContract _ _ (by assumption)⟩

/-- A successful concrete settlement checks DeltaOk in the address-indexed
runtime post-data interpretation, using only form-4 copy visibility and SDK
clone/equality contracts. This does not assert pre-state planning, fixed
PoolIds, a frame condition, or the full p2 step equation. -/
theorem settle_delta_runtime_world
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime accounts master start (some (.Spl p)) = .ok (.Ok (),runtimeOut)) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.DeltaOk (payoutPlan p)
        (worldOfData (postData p.instruction (Array.to_slice infos) seeds)) := by
  obtain ⟨tokens,infos,back,seeds,v,d,hi,hcall,hdelta⟩ :=
    settle_solana_boundary executeAndCopy boundary runtime runtimeOut accounts master start p h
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
  refine ⟨infos,seeds,v,d,hcall,?_⟩
  simp only [AspisPayout.DeltaOk,payoutPlan]
  rw [worldOfData_parsed _ _ _ hvs,worldOfData_parsed _ _ _ hds]
  exact ⟨hvm,hdm,hva,congrArg UScalar.val hvamt,congrArg UScalar.val hdamt⟩

#print axioms worldOfData_parsed
#print axioms delta_account_keys
#print axioms settle_delta_runtime_world
end AspisRefine.Pool
