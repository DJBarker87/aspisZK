import AspisWithdrawTokenFields24
import AspisWithdrawSourceSteps24
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem authority_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (hints : vault.VaultBumpHintsV1)
    (empty : Bool) (expected : solana_pubkey.Pubkey) (bump : U8) (fixed : Fixed10)
    (masterBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : vault.withdrawal_vault_authority_v1 pool (a 0).key (a 14).key (a 14).owner (a 14).executable
      (a 14).is_signer (a 14).is_writable empty (some hints) = .ok (.Ok (expected,bump))) :
    solana_pubkey.Pubkey.create_program_address (AuthoritySeeds18 masterBytes bump) pool = .ok (.Ok (a 14).key) := by
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  have findRow := fixed.2.2.2.2.2.2.2.2.2.1
  unfold vault.withdrawal_vault_authority_v1 at success
  accepted_steps24 success
  all_goals
    have neFalse : ∀ x y : solana_pubkey.Pubkey, ∀ b : Bool,
        core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = Result.ok b →
        ¬ b = true →
        core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = Result.ok false := by
      intro x y b h hb
      rw [h]; congr 1; simpa using hb
    have found : ∃ key foundBump,
      vault.pool_v1_vault_authority_address pool (a 0).key = .ok (key,foundBump) ∧
      (a 14).key = key ∧ (expected,bump) = (key,foundBump) := by
      refine ⟨_,_,by assumption,ne_false16 fixed.1 (by first | assumption | exact neFalse _ _ _ (by assumption) (by assumption)),?_⟩
      exact (core.result.Result.Ok.inj (Result.ok_injective success)).symm
    obtain ⟨key,foundBump,returned,keyEq,pairEq⟩ := found
    have bumpEq := congrArg Prod.snd pairEq
    dsimp only at bumpEq
    unfold vault.pool_v1_vault_authority_address at returned
    simp only [asRef,lift,bind_ok] at returned
    rw [bumpEq,keyEq]
    apply findRow _ _ _ _ returned
    simp [AuthoritySeeds18,Array.to_slice,Array.make_val,Slice.from_val]

theorem vault_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (hints : vault.VaultBumpHintsV1) (fixed : Fixed10)
    (masterBytes : Array U8 32#usize)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = .ok true) :
    solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterBytes hints.vault_token_account) pool = .ok (.Ok (a 12).key) := by
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  unfold vault.withdrawal_vault_address_ok_v1 at success
  simp only [asRef,lift,bind_ok] at success
  apply stored_match_address fixed.1 fixed.2.2.2.2.2.1
  simpa only [VaultSeeds18,Array.to_slice,Array.make_val,Slice.from_val] using success

#print axioms authority_source24
#print axioms vault_source24
end AspisRefine.BorrowFix24
end
