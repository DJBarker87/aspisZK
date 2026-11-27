import AspisPoolSuccess
import AspisPoolTerminalRanges
import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Accepted settlement with a plan executes that plan's exact instruction,
copies positions 0 and 2 of the reordered infos, then checks those copies.
The token-slice wrapping endpoint is proved exact on this emitted domain. -/
theorem settle_withdrawal_calls {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master start (some p) =
      .ok (.Ok (),runtimeOut)) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ tokenAccounts infos back seeds v d,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokenAccounts ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokenAccounts = .ok (.Ok infos,back) ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) seeds
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.validate_exact_withdrawal_delta_v1 tokenAccounts p
        v.copied_data.deref d.copied_data.deref = .ok (.Ok ()) := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨tokens,htokens,h⟩ := bind_ok_inv _ _ _ h
  have nowrap := successful_range_add_no_wrap accounts tokens start 5#usize htokens
  obtain ⟨⟨res,back⟩,hinfo,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok infos =>
    obtain ⟨s,hs,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨result,rt⟩,hi,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok copies =>
      rcases copies with ⟨v,d⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨checked,hd,h⟩ := bind_ok_inv _ _ _ h
      cases checked with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        have hrt := congrArg Prod.snd (Result.ok_injective h)
        simp only at hrt
        subst rt
        exact ⟨by simpa using nowrap,tokens,infos,back,_,v,d,htokens,hinfo,hi,hd⟩

/-- Concrete runtime instance reaches the named RuntimeCpi form-4 boundary. -/
theorem solana_signed_copy_two
    (executeAndCopy : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (runtime : processor.SolanaPoolCpiRuntimeV1)
    (instruction : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) :
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
      runtime instruction infos seeds first second =
      (do let result ← executeAndCopy instruction infos seeds first second
          Result.ok (result,runtime)) := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
  rw [boundary]

/-- Accepted concrete settlement reaches the runtime form-4 operation on the
same instruction, infos, signer seeds and copy indices, then validates its
returned data. No free processor runtime remains in this statement. -/
theorem settle_solana_boundary
    (executeAndCopy : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 runtime accounts master
      start (some p) = .ok (.Ok (),runtimeOut)) :
    ∃ tokens infos back seeds v d,
      vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      vault.validate_exact_withdrawal_delta_v1 tokens p v.copied_data.deref d.copied_data.deref =
        .ok (.Ok ()) := by
  obtain ⟨_,tokens,infos,back,seeds,v,d,_,hi,hcall,hdelta⟩ :=
    settle_withdrawal_calls _ runtime runtimeOut accounts master start p h
  change processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
    runtime p.instruction _ _ _ _ = _ at hcall
  rw [solana_signed_copy_two executeAndCopy boundary] at hcall
  obtain ⟨result,hr,hpair⟩ := bind_ok_inv _ _ _ hcall
  have he := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at he
  exact ⟨tokens,infos,back,seeds,v,d,hi,he ▸ hr,hdelta⟩

#print axioms settle_withdrawal_calls
#print axioms solana_signed_copy_two
#print axioms settle_solana_boundary
end AspisRefine.Pool
