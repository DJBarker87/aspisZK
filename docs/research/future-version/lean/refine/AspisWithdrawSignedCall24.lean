import AspisWithdrawObservations24
import AspisWithdrawClones24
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

theorem withdrawal_infos24 (a : Fin 17 → solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (back : core.result.Result (Array solana_account_info.AccountInfo 5#usize) solana_program_error.ProgramError → Unit)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (success : vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) = .ok (.Ok infos,back)) :
    Array.to_slice infos = Settlement18 a := by
  have at0 : Slice.index_usize (Token18 a) 0#usize = .ok (a 11) := by simp [Token18,Slice.index_usize]
  have at1 : Slice.index_usize (Token18 a) 1#usize = .ok (a 12) := by simp [Token18,Slice.index_usize]
  have at2 : Slice.index_usize (Token18 a) 2#usize = .ok (a 13) := by simp [Token18,Slice.index_usize]
  have at3 : Slice.index_usize (Token18 a) 3#usize = .ok (a 14) := by simp [Token18,Slice.index_usize]
  have at4 : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at success
  rw [exact_five21 a unique fixed.1] at success
  simp only [at0,at1,at2,at3,at4,bind_ok] at success
  accepted_steps24 success
  all_goals
    source_clones24 clones
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    simp [Settlement18,Array.to_slice,Array.make_val]

theorem signed_call_at_source24 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (masterBytes : Array U8 32#usize)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (keyBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (success : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) = .ok (.Ok (),runtimeOut)) :
    ∃ vaultCopy destinationCopy,
      account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
        (SignedSeeds18 masterBytes plan.authority_bump) 0#usize 2#usize = .ok (.Ok (vaultCopy,destinationCopy)) := by
  have end16 : Usize.wrapping_add (11#usize) (5#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have asRef := fixed.2.2.2.2.2.2.2.2.1 _ _ keyBytes
  unfold pair_forest.settle_terminal_withdrawal_v1 at success
  simp only [end16,token_suffix21,asRef,lift,bind_ok,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1] at success
  accepted_steps24 success
  all_goals
    have observations : ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (back : core.result.Result (Array solana_account_info.AccountInfo 5#usize) solana_program_error.ProgramError → Unit)
      (out : account_write.AccountCopyV1 × account_write.AccountCopyV1),
      vault.exact_withdrawal_transfer_account_infos_v1 (Token18 a) = .ok (.Ok infos,back) ∧
      account_write.invoke_signed_copy_two_v1 plan.instruction (Array.to_slice infos)
        (Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
          [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterBytes,Array.to_slice (Array.make 1#usize [plan.authority_bump])])]))
        0#usize 2#usize = .ok (.Ok out) := ⟨_,_,_,by assumption,by assumption⟩
    obtain ⟨infos,back,⟨vaultCopy,destinationCopy⟩,infoCall,invoked⟩ := observations
    have infosValue := withdrawal_infos24 a infos back fixed unique clones infoCall
    rw [infosValue] at invoked
    refine ⟨vaultCopy,destinationCopy,?_⟩
    simpa only [SignedSeeds18,AuthoritySeeds18,Array.to_slice,Array.make_val] using invoked

#print axioms withdrawal_infos24
#print axioms signed_call_at_source24
end AspisRefine.BorrowFix24
end
