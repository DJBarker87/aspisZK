import AspisPoolWithdrawalIdentity
import contracts.RuntimeCpi_poolFrame
import contracts.SdkInstructionBuilders_poolAccountMeta

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The pinned source builds its transfer instruction with exactly the vault
and destination writable. This is proved from the source builder calls. -/
theorem checked_plan_writable
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (vaultAmount destinationAmount : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok p)) :
    ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  obtain ⟨r, _, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok base =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
    split at h
    · accepted_steps h
    · split at h
      · accepted_steps h
      · accepted_steps h
        have he := core.result.Result.Ok.inj (Result.ok_injective h)
        cases he
        intro key
        simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]
        constructor <;> rintro (hv | hd)
        · exact Or.inl hv.symm
        · exact Or.inr hd.symm
        · exact Or.inl hv.symm
        · exact Or.inr hd.symm
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- Identity planning inherits the checked planner's exact writable set. -/
theorem identity_plan_writable
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination := by
  obtain ⟨_,_,mk,vk,ak,em,ea,bump,dec,v,d,vb,db,_,_,_,_,_,_,_,_,hc,_⟩ :=
    identity_plan_calls eqContract program pool destination identity accounts amount hints p h
  exact checked_plan_writable metas mk vk destination ak amount v.amount d.amount dec bump p hc

#print axioms identity_plan_writable

#print axioms checked_plan_writable
end AspisRefine.Pool
