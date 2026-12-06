import AspisWithdrawRelativePrepare21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Distinctness of the separate verifier checkpoint from every compared
role, on the common seventeen-key domain. -/
theorem checkpoint_distinct21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    pair_forest_dispatch.require_checkpoint_distinct (VerifierCheckpoint18 a) (a 0) (a 1) (a 2) (Registry18 a) =
      .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [pair_forest_dispatch.require_checkpoint_distinct,VerifierCheckpoint18,Registry18,Slice.index_usize,
    core.slice.Slice.is_empty,Slice.len,eqRow,unique.eq_iff,lift,bind_tc_eq]

theorem verifier_transport21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (metadata : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false) :
    pair_forest_dispatch.proof_transport_verifier (a 9) (a 10) (VerifierCheckpoint18 a) = .ok (.Ok (a 9).key) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  obtain ⟨s10,w10,e10,o16,s16,w16,e16⟩ := metadata
  simp [pair_forest_dispatch.proof_transport_verifier,VerifierCheckpoint18,Slice.index_usize,
    core.slice.Slice.is_empty,Slice.len,eqRow,unique.eq_iff,s10,w10,e10,o16,s16,w16,e16,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,lift,bind_tc_eq]

theorem verifier_program21 (fixed : Fixed10) (a : Fin 17 → solana_account_info.AccountInfo)
    (loader : solana_pubkey.Pubkey)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader) :
    pair_forest_dispatch.require_verifier_program (a 9) (a 9).key = .ok (.Ok ()) := by
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  obtain ⟨owner,signer,writable,executable⟩ := metadata
  simp [pair_forest_dispatch.require_verifier_program,pair_forest_dispatch.supported_loader,loaderId,
    owner,signer,writable,executable,eqRow,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,lift,bind_tc_eq]

#print axioms checkpoint_distinct21
#print axioms verifier_transport21
#print axioms verifier_program21
end AspisRefine.BorrowFix21
end
