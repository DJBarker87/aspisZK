import AspisStateRawFrames6
import AspisStateInitializeToken11
noncomputable section
namespace AspisRefine.State.RawRetained6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.RawPdaCopy5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem vault_frame6
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (cr : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (pool master : solana_pubkey.Pubkey) (mint target token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey) (prep : processor.VaultPreparationV1)
    (h : processor.initialize_vault_account (logged solana) (r,initial) pool master mint target token
      payer payerOwner system prep = .ok (.Ok (),(a,out))) :
    ∀ key, key ≠ payer.key → key ≠ target.key →
      fold u s v w before (out.map Entry.pool) key = fold u s v w before (initial.map Entry.pool) key := by
  intro key np nt
  unfold processor.initialize_vault_account at h
  obtain ⟨empty,he,h⟩ := bind_ok_inv _ _ _ h
  cases empty with
  | true =>
    simp only [ite_true] at h
    have eq := Result.ok_injective h
    cases eq
    rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨address,ha,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨poolBytes,hp,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨tokenId,ht,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨made,rt1⟩,hc,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
    | Ok done =>
      cases done
      have first := pda_frame6 clone builders transfer u s v w ur sr before r rt1.1 initial rt1.2
        payer target system payerOwner _ _ _ hc key np nt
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
      cases clone target ai b1 hi
      cases clone mint mi b2 hm
      cases clone token ti b3 hti
      obtain ⟨⟨answer,rt2⟩,call,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      cases answer with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq] at h
      | Ok copy =>
        simp only [bind_ok] at h
        obtain ⟨checked,check,h⟩ := bind_ok_inv _ _ _ h
        have runtimeEq := congrArg Prod.snd (Result.ok_injective h)
        dsimp only at runtimeEq
        have logEq := congrArg Prod.snd runtimeEq
        dsimp only at logEq
        rw [← logEq]
        dsimp only [logged] at call
        obtain ⟨raw,log⟩ := appendCall_inv rt1.1 rt2.1 rt1.2 rt2.2 _ _ _ call
        rw [log]
        simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
        rw [cr.1 _ _ _ _ _ (raw_invoke_copy_v16 _ _ _ _ _ _ raw) key ?_]
        · exact first
        · intro hw
          apply nt
          have same : target.key = key := by
            simpa [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make] using hw
          exact same.symm

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @vault_frame6
#print axioms vault_frame6
end AspisRefine.State.RawRetained6
end
