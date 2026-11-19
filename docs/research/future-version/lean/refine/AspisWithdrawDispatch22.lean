import AspisWithdrawVerifierInvoke22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- A defined std map on None in loader-policy matching. It calls no closure. -/
def ObsLoaderMap22 (loader : solana_pubkey.Pubkey) : Prop :=
  core.option.Option.map
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool
    none loader = .ok none

def Dispatch22 (a : Fin 17 → solana_account_info.AccountInfo) (image : Array U8 320#usize) :
    pair_forest_dispatch.PlannedPairForestDispatchV1 := ⟨(a 9).key,⟨Array.to_slice image⟩⟩

/-- Registry authentication, transport checks and the exact request encoding
compose into the actual terminal dispatch. The registry helper is a local
precursor discharged by registry_auth21 at the joint application. -/
theorem dispatch22 (fixed : Fixed10) (pool loader : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo)
    (program master verifier registryBytes authority binding profile release : Array U8 32#usize)
    (pub : WithdrawalPublic18) (slot : U64) (image : Array U8 320#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (poolBytes : solana_pubkey.Pubkey.to_bytes pool = .ok program)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (verifierBytes : solana_pubkey.Pubkey.to_bytes (a 9).key = .ok verifier)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (entry : ∀ i ∈ ([0,1,2] : List (Fin 17)),
      (a i).owner = pool ∧ (a i).executable = false ∧ (a i).is_signer = false)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (encoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
      ⟨profile,release,program,.Withdrawal pub⟩ = .ok (.Ok image))
    (authenticated : AspisX2.registry.authenticate_verifier_selection_v1 (a 0).key
      (policy3 registryBytes authority binding) (Registry18 a) ⟨verifier,profile,release,1#u8⟩ slot =
      .ok (.Ok (AuthSelection21 (policy3 registryBytes authority binding) master verifier profile release slot))) :
    pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      (policy3 registryBytes authority binding) (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
      ⟨profile,release,program,.Withdrawal pub⟩ slot = .ok (.Ok (Dispatch22 a image)) := by
  have programOk := verifier_program21 fixed a loader metadata loaderId
  have transportOk := verifier_transport21 fixed a unique transport
  have distinct := checkpoint_distinct21 fixed a unique
  have e0 := entry 0 (by simp)
  have e1 := entry 1 (by simp)
  have e2 := entry 2 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have bytesVec := clone_bytes14 (Array.to_slice image)
  have mapNone : ObsLoaderMap22 loader := by rfl
  unfold ObsLoaderMap22 at mapNone
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
  simp only [encoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok]
  simp only [alloc.slice.Slice.to_vec,Slice.clone,bytesVec,bind_ok]
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
  simp [poolBytes,transportOk,programOk,distinct,verifierBytes,authenticated,masterBytes,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner,
    AspisX2.registry.AuthenticatedVerifierSelectionV1.matches,AuthSelection21,mapNone,metadata.1,
    core.option.Option.unwrap_or,core.array.equality.PartialEqArray.eq,core.array.equality.PartialEqArray.ne,
    byte_array_eq3,byte_zip_self12,eqRow,unique.eq_iff,e0.1,e0.2.1,e0.2.2,e1.1,e1.2.1,e1.2.2,e2.1,e2.2.1,e2.2.2,
    Dispatch22,Array.to_slice,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms dispatch22
end AspisRefine.BorrowFix22
end
