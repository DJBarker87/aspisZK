import AspisStateInitializeExclusion11
import AspisStateTokenLogs9

/-! Status: target not yet established. Source extraction for AS8I's
InitializeAccount3 CPI. The actual emitted instruction, call and copy index
are retained; the writable-set statement is a conclusion, never a row. -/
noncomputable section
namespace AspisRefine.State.Initialize11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

private theorem create_preparation11 :
    processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
      .CreateAndInitialize .InitializedEmpty = .ok false := by
  unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
    processor.VaultPreparationV1.read_discriminant
  apply congrArg Result.ok
  apply decide_eq_false_iff_not.mpr
  scalar_tac

/-- On the create branch, the accepted source MUST make this copy-one call.
Only the actual vault is writable; mint and program cannot become writable
through infos aliases. The pre-call runtime is existential, retaining all
System creation operations that precede this Token call. -/
theorem initialize_token_call11 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (r out : R) (program pool : solana_pubkey.Pubkey)
    (mint account token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account inst r program pool mint account token payer payerOwner system
      .CreateAndInitialize = .ok (.Ok (),out)) :
    ∃ prior ix copy,
      inst.invoke_copy_v1 prior ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize = .ok (.Ok copy,out) ∧
      (∀ key, instructionWritable ix key ↔ key = account.key) := by
  unfold processor.initialize_vault_account at h
  rw [create_preparation11] at h
  simp only [metas.1,metas.2,bind_ok,Bool.false_eq_true,ite_false,Aeneas.Std.lift] at h
  obtain ⟨address,ha,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨poolBytes,hp,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨tokenId,ht,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨made,r1⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases made with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
    simp only [bind_tc_eq,bind_ok] at h
    have bad := congrArg Prod.fst (Result.ok_injective h)
    cases bad
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨authority,hau,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨data1,hd1,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨authorityBytes,hab,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨data2,hd2,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨ai,b1⟩,hi,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    obtain ⟨⟨mi,b2⟩,hm,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    obtain ⟨⟨ti,b3⟩,hti,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone account ai b1 hi
    cases clone mint mi b2 hm
    cases clone token ti b3 hti
    obtain ⟨⟨answer,r2⟩,call,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases answer with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at h
      simp only [bind_tc_eq,bind_ok] at h
      have bad := congrArg Prod.fst (Result.ok_injective h)
      cases bad
    | Ok copy =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨checked,check,h⟩ := bind_ok_inv _ _ _ h
      have runtimeEq := congrArg Prod.snd (Result.ok_injective h)
      dsimp only at runtimeEq
      subst out
      refine ⟨r1,_,copy,call,?_⟩
      intro key
      simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]
      exact eq_comm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_token_call11
#print axioms initialize_token_call11
end AspisRefine.State.Initialize11
end
