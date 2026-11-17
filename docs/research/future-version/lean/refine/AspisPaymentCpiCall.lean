import AspisPaymentConcrete
import AspisPoolVerifierReadonly
import contracts.S2TrustedSdkBorrow_poolAccountInfoClone

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

def paymentInfos (p m c l r0 r1 vc vp : solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 8#usize [p,m,c,l,r0,r1,vc,vp])

def paymentMetas (p m c l r0 r1 vc : solana_account_info.AccountInfo) :
    alloc.vec.Vec solana_instruction.account_meta.AccountMeta :=
  alloc.slice.Slice.into_vec (Array.to_slice (Array.make 7#usize
    [⟨p.key,false,false⟩,⟨m.key,false,false⟩,⟨c.key,false,false⟩,⟨l.key,false,false⟩,
     ⟨r0.key,false,false⟩,⟨r1.key,false,false⟩,⟨vc.key,false,false⟩]))

/-- Exact pinned source call, including the seven metas and all eight infos.
Clone only preserves the AccountInfo value/shared Rc references; it does not
claim that runtime reconstruction has been proved. -/
theorem payment_cpi_call {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registryAccounts : Slice solana_account_info.AccountInfo)
    (verifierProgram : solana_account_info.AccountInfo)
    (verifierCheckpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registryAccounts verifierProgram verifierCheckpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ r0 r1 vc returnedProgram returnedData nextRuntime,
      Slice.index_usize registryAccounts 0#usize = .ok r0 ∧
      Slice.index_usize registryAccounts 1#usize = .ok r1 ∧
      Slice.index_usize verifierCheckpoint 0#usize = .ok vc ∧
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier,
         accounts := paymentMetas proof master checkpoint lane r0 r1 vc,
         data := plan.request_bytes}
        (paymentInfos proof master checkpoint lane r0 r1 vc verifierProgram) =
          .ok (.Ok (some (returnedProgram,returnedData)),nextRuntime) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registryAccounts = 2#usize
  case neg =>
    have hn : (Slice.len registryAccounts != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  obtain ⟨r0,hr0,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r1,hr1,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨vc,hvc,h⟩ := bind_ok_inv _ _ _ h
  simp only [metas.2,Aeneas.Std.lift,bind_ok] at h
  obtain ⟨⟨p',bp⟩,hp,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨m',bm⟩,hm,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨c',bc⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨l',bl⟩,hl',h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨r0',br0⟩,hr0',h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨r1',br1⟩,hr1',h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨vc',bvc⟩,hvc',h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨vp',bvp⟩,hvp,h⟩ := bind_ok_inv _ _ _ h
  have := clone _ _ _ hp; subst p'
  have := clone _ _ _ hm; subst m'
  have := clone _ _ _ hc; subst c'
  have := clone _ _ _ hl'; subst l'
  have := clone _ _ _ hr0'; subst r0'
  have := clone _ _ _ hr1'; subst r1'
  have := clone _ _ _ hvc'; subst vc'
  have := clone _ _ _ hvp; subst vp'
  try simp only [Aeneas.Std.lift,bind_ok] at h
  obtain ⟨⟨returned,nextRuntime⟩,hinvoke,h⟩ := bind_ok_inv _ _ _ h
  cases returned with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    cases returned with
    | none =>
      pool_take
      simp at h
    | some value =>
      rcases value with ⟨program,data⟩
      exact ⟨r0,r1,vc,program,data,nextRuntime,hr0,hr1,hvc,hinvoke⟩

/-- Metas and entry agree in order and privileges on this exact source call.
Program info at index 7 is excluded. Runtime cell interpretation remains a row. -/
theorem payment_meta_entry (dc : DataCells) (lc : LamportCells)
    (p m c l r0 r1 vc vp : solana_account_info.AccountInfo) :
    (paymentCpiEntry dc lc (paymentInfos p m c l r0 r1 vc vp)).val.map
      (fun a => (a.key,a.is_signer,a.is_writable)) =
    (paymentMetas p m c l r0 r1 vc).slice.val.map
      (fun a => (a.pubkey,a.is_signer,a.is_writable)) ∧
    (paymentCpiEntry dc lc (paymentInfos p m c l r0 r1 vc vp)).val.length = 7 := by
  simp [paymentCpiEntry,paymentInfos,paymentMetas,Array.to_slice,Array.make,
    alloc.slice.Slice.into_vec,accountToVerifier]

#print axioms payment_cpi_call
#print axioms payment_meta_entry
end AspisRefine.Payment
end
