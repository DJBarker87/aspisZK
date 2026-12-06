import AspisPoolWithdrawalPlan
import AspisWithdrawStages24
import AspisDepositToken16
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem checked_fields24 (token mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (vaultAmount destinationAmount : U64) (decimals bump : U8)
    (plan : vault.LegacyWithdrawalTransferPlanV1) (fixed : Fixed10)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧ plan.vault = vaultKey ∧ plan.mint = mint ∧
    plan.destination = destination ∧ plan.authority = authority ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = amount.val * unit.val) ∧
    plan.authority_bump = bump ∧
    TransferChecked10 token vaultKey mint destination authority plan.amount plan.decimals = .ok plan.instruction := by
  have metaRow := fixed.2.2.1
  obtain ⟨unit0,hunit0,_,_,_,_,hamt0,_,_,_,_,hdec0⟩ := AspisRefine.Pool.checked_plan_values _ _ _ _ _ _ _ _ _ plan success
  have hu : ∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = amount.val * unit.val :=
    ⟨unit0,by rw [hdec0]; exact hunit0,hamt0⟩
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.withdrawal_plan_from_checked_values_v1 at success
  simp only [lift,bind_ok,metaRow.1,metaRow.2,tokenId,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,?_⟩
    · rw [same]; exact hu
    · apply transfer_built16 <;> assumption

theorem identity_checked24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (destination : solana_pubkey.Pubkey) (amount : U32) (hints : vault.VaultBumpHintsV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1) (fixed : Fixed10)
    (unique : Function.Injective (fun i => (a i).key))
    (success : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key identity
      (Token18 a) destination amount (some hints) = .ok (.Ok plan)) :
    ∃ (vaultAmount destinationAmount : U64) (decimals bump : U8),
    vault.withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a 13).key (a 14).key
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok plan) ∧
    0 < amount.val ∧
    ∃ empty expectedAuthority,
      vault.withdrawal_vault_authority_v1 pool (a 0).key (a 14).key (a 14).owner (a 14).executable
        (a 14).is_signer (a 14).is_writable empty (some hints) = .ok (.Ok (expectedAuthority,bump)) ∧
      vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = .ok true := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at success
  rw [exact_five21 a unique fixed.1] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  accepted_steps success
  all_goals
    refine ⟨_,_,_,_,success,?_,_,_,by assumption,?_⟩
    swap
    · first
      | assumption
      | (rw [‹vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = Result.ok _›]
         congr 1 <;> assumption)
    have nonzero : amount ≠ 0#u32 := by assumption
    by_contra bad
    apply nonzero
    apply UScalar.eq_of_val_eq
    have : amount.val = 0 := by omega
    simpa using this

#print axioms checked_fields24
#print axioms identity_checked24
end AspisRefine.BorrowFix24
end
