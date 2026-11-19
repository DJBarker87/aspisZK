import AspisWithdrawReturnAllocation21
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

/-- The one clear/invoke/read observation is keyed by the exact instruction
and ordered infos. The reported setter is explicit, not inferred from success. -/
def ObsVerifierCall22 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (bytes : Array U8 792#usize) : Prop :=
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some ((a 9).key,⟨Array.to_slice bytes⟩)))

/-- Each clone is a primitive S2 observation, including the complete back function. -/
def ObsVerifierClones22 (a : Fin 17 → solana_account_info.AccountInfo)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) : Prop :=
  ∀ i ∈ ([10,0,1,2,7,8,16,9] : List (Fin 17)),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i)

/-- The actual emitted invocation and its single returned value. The decoder
precursor is a plain computation; allocation and CPI are separate observations. -/
theorem verifier_invoke22 (fixed : Fixed10)
    (a : Fin 17 → solana_account_info.AccountInfo) (loader : solana_pubkey.Pubkey)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (result : TerminalResult18)
    (bytes : Array U8 792#usize) (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (unique : Function.Injective (fun i => (a i).key))
    (selected : dispatch.selected_verifier = (a 9).key)
    (metadata : (a 9).owner = loader ∧ (a 9).is_signer = false ∧ (a 9).is_writable = false ∧ (a 9).executable = true)
    (transport : (a 10).is_signer = false ∧ (a 10).is_writable = false ∧ (a 10).executable = false ∧
      (a 16).owner = (a 9).key ∧ (a 16).is_signer = false ∧ (a 16).is_writable = false ∧ (a 16).executable = false)
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (decoded : aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
      (Array.to_slice bytes) = .ok (.Ok result))
    (clones : ObsVerifierClones22 a back) (call : ObsVerifierCall22 a dispatch bytes)
    (allocation : alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
      (⟨Array.to_slice bytes⟩ : alloc.vec.Vec U8) = .ok (Array.to_slice bytes)) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
      .ok (.Ok ⟨result,Array.to_slice bytes⟩,()) := by
  have program := verifier_program21 fixed a loader metadata loaderId
  have trans := verifier_transport21 fixed a unique transport
  have distinct := checkpoint_distinct21 fixed a unique
  have metas := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metas
  have c10 := clones 10 (by simp)
  have c0 := clones 0 (by simp)
  have c1 := clones 1 (by simp)
  have c2 := clones 2 (by simp)
  have c7 := clones 7 (by simp)
  have c8 := clones 8 (by simp)
  have c16 := clones 16 (by simp)
  have c9 := clones 9 (by simp)
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold ObsVerifierCall22 VerifierInstruction18 VerifierInfos18 at call
  rw [selected] at call
  have width : aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES = .ok 792#usize := by
    unfold aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
      aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
    rw [AspisRefine.Parser.usize_mul_result 3#usize 32#usize 96#usize (by decide)]
    simp only [bind_ok]
    rw [AspisRefine.Parser.usize_add_result 8#usize 96#usize 104#usize (by decide),
      AspisRefine.Parser.usize_add_result 8#usize 680#usize 688#usize (by decide)]
    simp only [bind_ok]
    exact AspisRefine.Parser.usize_add_result 104#usize 688#usize 792#usize (by decide)
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
  rw [selected,program]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [trans]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  rw [distinct]
  simp only [Array.to_slice,Array.make_val] at call decoded allocation
  simp [Registry18,VerifierCheckpoint18,Slice.len,Slice.index_usize,metas.2,c10,c0,c1,c2,c7,c8,c16,c9,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1,
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1,
    call,selected,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    Array.to_slice,Array.make_val,alloc.slice.Slice.into_vec,alloc.vec.Vec.len,alloc.vec.Vec.val,alloc.vec.Vec.deref,
    width,bytes.length_eq,
    decoded,allocation,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms verifier_invoke22
end AspisRefine.BorrowFix22
end
