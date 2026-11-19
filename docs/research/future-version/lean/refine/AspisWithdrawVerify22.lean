import AspisWithdrawContinuationGoals22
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

local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1

/-- Composition of local source precursors. The joint witness below proves
them from plain targets and primitive observations on its common tuple. -/
theorem verify_from_calls22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize)
    (dispatched : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch))
    (invoked : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
      .ok (.Ok ⟨result,Array.to_slice resultImage⟩,()))
    (validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result =
      .ok (.Ok resultImage)) :
    pair_forest.verify_terminal_v1 hostRuntime pool (Entry18 a) inputs
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () =
      .ok (.Ok (VerifiedImage21 result nextImage resultImage),()) := by
  have add7 : Usize.wrapping_add 7#usize 2#usize = 9#usize := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
    change 9 % UScalar.size .Usize = 9
    exact small_mod12 9 (by decide)
  have add16 : Usize.wrapping_add 16#usize 1#usize = 17#usize := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq]
    change 17 % UScalar.size .Usize = 17
    exact small_mod12 17 (by decide)
  have registrySlice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) (Entry18 a)
      ⟨7#usize,9#usize⟩ = .ok (Registry18 a) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Entry18,Registry18,List.slice,Slice.eq_iff]
  have checkpointSlice : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo) (Entry18 a)
      ⟨16#usize,17#usize⟩ = .ok (VerifierCheckpoint18 a) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index,Entry18,VerifierCheckpoint18,List.slice,Slice.eq_iff]
  have hostCall : pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify
      () pool (a 0) (a 1) (a 2) inputs.master.verifier_policy (Registry18 a) (a 9) (a 10)
      (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok ⟨result,Array.to_slice resultImage⟩,()) := by
    simp only [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify,
      pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1,dispatched,
      core.result.Result.Insts.CoreOpsTry.branch,invoked,bind_ok,uncurry_apply_pair]
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at1 : Slice.index_usize (Entry18 a) 1#usize = .ok (a 1) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at9 : Slice.index_usize (Entry18 a) 9#usize = .ok (a 9) := by simp [Entry18,Slice.index_usize]
  have at10 : Slice.index_usize (Entry18 a) 10#usize = .ok (a 10) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.verify_terminal_v1
  simp only [Layout18,add7,add16,lift,bind_ok,registrySlice,checkpointSlice,at0,at1,at2,at9,at10]
  simp [pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1,hostCall,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,validated,
    pair_forest.next_lane_image_box_v1,nextOk,nextEncoded,pair_forest.terminal_result_bytes_box_v1,
    resultEncoded,VerifiedImage21,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Exact final handler sequencing, including the Pool's own return-data set. -/
theorem handler_from_stages22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (inputs : pair_forest.TerminalInputsV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs))
    (prepared : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,marker,some plan,none),runtime))
    (checked : pair_forest.verify_terminal_v1 hostRuntime pool (Entry18 a) inputs
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () = .ok (.Ok verified,()))
    (settled : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan) =
      .ok (.Ok (),runtime))
    (written : pair_forest.write_terminal_accounts_v1 (Entry18 a)
      (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()))
    (returnSet : solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()) :
    pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) wire slot rent runtime = .ok (.Ok (),runtime) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 pair_forest.process_pair_forest_terminal_with_host_v1
  simp only [loaded,bind_ok,prepared,uncurry_apply_pair]
  rw [checked]
  simp only [bind_ok,uncurry_apply_pair,at0]
  change (do
    let (r,rt,_) ← (do
      let (settledResult,rt) ← pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some plan)
      match settledResult with
      | .Ok _ => do
        let result ← pair_forest.write_terminal_accounts_v1 (Entry18 a)
          (Layout18 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified marker.encoded_marker none
        match result with
        | .Ok _ => do
          solana_program.program.set_return_data (Array.to_slice verified.result_bytes)
          Result.ok (core.result.Result.Ok (),rt,())
        | .Err _ => Result.ok (result,rt,())
      | .Err _ => Result.ok (settledResult,rt,()))
    Result.ok (r,rt)) = _
  simp only [settled,bind_ok,uncurry_apply_pair,written,returnSet]

#print axioms verify_from_calls22
#print axioms handler_from_stages22
end AspisRefine.BorrowFix22
end
