import AspisWithdrawSource24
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

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1

theorem ne_ok_false24 (x y : solana_pubkey.Pubkey) (b : Bool)
    (h : core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = .ok b)
    (hb : ¬ b = true) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x y = .ok false := by
  rw [h]; congr 1; simpa using hb

theorem selected_program24 (info : solana_account_info.AccountInfo) (selected : solana_pubkey.Pubkey)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (success : pair_forest_dispatch.require_verifier_program info selected = .ok (.Ok ())) :
    selected = info.key := by
  unfold pair_forest_dispatch.require_verifier_program at success
  accepted_steps24 success
  all_goals
    have checked : core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey info.key selected = .ok false := by
      first | assumption | exact ne_ok_false24 _ _ _ (by assumption) (by assumption)
    exact (ne_false16 row checked).symm

theorem verifier_return24 (a : Fin 18 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (auth : pair_forest_dispatch.AuthenticatedPairForestResultV1) (fixed : Fixed10)
    (clones : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (success : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime dispatch
      (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () = .ok (.Ok auth,())) :
    ∃ reported returnedBytes,
      dispatch.selected_verifier = (a 9).key ∧ reported = dispatch.selected_verifier ∧
      account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
        .ok (.Ok (some (reported,returnedBytes))) ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok auth.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref = .ok (.Ok auth.value) := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Registry18,Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18,Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18,Slice.index_usize]
  have checkpoint0 : Slice.index_usize (VerifierCheckpoint18 a) 0#usize = .ok (a 16) := by simp [VerifierCheckpoint18,Slice.index_usize]
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at success
  simp only [registryLength,registry0,registry1,checkpoint0,Slice.from_val,
    show (2#usize != 2#usize) = false from rfl,Bool.false_eq_true,ite_false,
    metaRow.2,lift,bind_ok,Array.to_slice,Array.make_val,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1] at success
  accepted_steps24 success
  all_goals
    source_clones24 clones
    accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    rw [←same]
    refine ⟨_,_,selected_program24 (a 9) _ fixed.1 (by assumption),ne_false16 fixed.1 (by first | assumption | exact ne_ok_false24 _ _ _ (by assumption) (by assumption)),?_,by assumption,?_⟩
    · simpa only [VerifierInstruction18,VerifierInfos18,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val] using (by assumption)
    · eapply mapped_source_ok10 <;> assumption

#print axioms selected_program24
#print axioms verifier_return24
end AspisRefine.BorrowFix24
end
