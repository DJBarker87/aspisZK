import AspisFeePrepare32
import AspisFeeL1Source30
import AspisWithdrawVerify22

/-! Round 10, step 3 (part). The verify stage of a fee withdrawal, forward direction, on `Entry19`.

`verify_reduce32`: `verify_terminal_v1` on the nineteen-entry tuple with `Layout19` is
`verify_terminal_v1` on the eighteen-entry view `V19` with `Layout18` (the function reads accounts
0, 1, 2, 9, 10, the registry range [7,9) and the one-entry checkpoint range; the checkpoint is
account 17 of the fee tuple and entry 16 of the view). `verify_from_calls32` is then
`verify_from_calls22` on the view. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable
local notation "verifierRuntime" => pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1

theorem verifier_ranges18 (a : Fin 19 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 (AspisRefine.FeeL1.V19 a)) ⟨7#usize,9#usize⟩ = .ok (Registry18 (AspisRefine.FeeL1.V19 a)) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry18 (AspisRefine.FeeL1.V19 a)) ⟨16#usize,17#usize⟩ = .ok (VerifierCheckpoint18 (AspisRefine.FeeL1.V19 a)) := by
  constructor <;> simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Entry18,Registry18,VerifierCheckpoint18,AspisRefine.FeeL1.V19,List.slice,Slice.eq_iff]

theorem verify_reduce32 {H : Type} (inst : pair_forest.PairForestTerminalHostV1 H) (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (slot : U64) (host : H) :
    pair_forest.verify_terminal_v1 inst pool (Entry19 a) inputs (Layout19 header) slot host =
      pair_forest.verify_terminal_v1 inst pool (Entry18 (AspisRefine.FeeL1.V19 a)) inputs (Layout18 header) slot host := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  have at1 : Slice.index_usize (Entry19 a) 1#usize = .ok (a 1) := by simp [Entry19,Slice.index_usize]
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have at9 : Slice.index_usize (Entry19 a) 9#usize = .ok (a 9) := by simp [Entry19,Slice.index_usize]
  have at10 : Slice.index_usize (Entry19 a) 10#usize = .ok (a 10) := by simp [Entry19,Slice.index_usize]
  have bt0 : Slice.index_usize (Entry18 (AspisRefine.FeeL1.V19 a)) 0#usize = .ok (a 0) := by
    simp [Entry18,Slice.index_usize,AspisRefine.FeeL1.V19]
  have bt1 : Slice.index_usize (Entry18 (AspisRefine.FeeL1.V19 a)) 1#usize = .ok (a 1) := by
    simp [Entry18,Slice.index_usize,AspisRefine.FeeL1.V19]
  have bt2 : Slice.index_usize (Entry18 (AspisRefine.FeeL1.V19 a)) 2#usize = .ok (a 2) := by
    simp [Entry18,Slice.index_usize,AspisRefine.FeeL1.V19]
  have bt9 : Slice.index_usize (Entry18 (AspisRefine.FeeL1.V19 a)) 9#usize = .ok (a 9) := by
    simp [Entry18,Slice.index_usize,AspisRefine.FeeL1.V19]
  have bt10 : Slice.index_usize (Entry18 (AspisRefine.FeeL1.V19 a)) 10#usize = .ok (a 10) := by
    simp [Entry18,Slice.index_usize,AspisRefine.FeeL1.V19]
  have w7 : Usize.wrapping_add (7#usize) (2#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w17 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  have w16 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  unfold pair_forest.verify_terminal_v1
  simp only [Layout19,Layout18,at0,at1,at2,at9,at10,bt0,bt1,bt2,bt9,bt10,w7,w17,w16,
    (AspisRefine.FeeL1.verifier_ranges24F a).1,(AspisRefine.FeeL1.verifier_ranges24F a).2,
    (verifier_ranges18 a).1,(verifier_ranges18 a).2,lift,bind_ok]

theorem verify_from_calls32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (slot : U64) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (result : TerminalResult18) (next : Lane12)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize)
    (dispatched : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 (AspisRefine.FeeL1.V19 a)) (a 9) (a 10)
      (VerifierCheckpoint18 (AspisRefine.FeeL1.V19 a)) inputs.request slot = .ok (.Ok dispatch))
    (invoked : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 verifierRuntime
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 (AspisRefine.FeeL1.V19 a)) (a 9)
      (VerifierCheckpoint18 (AspisRefine.FeeL1.V19 a)) () =
      .ok (.Ok ⟨result,Array.to_slice resultImage⟩,()))
    (validated : pair_forest.validate_authenticated_terminal_result_v1 (a 0).key (a 1).key (a 2).key
      inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request result = .ok (.Ok ()))
    (nextOk : pair_forest.next_pair_forest_lane_v1 inputs.lane result = .ok (.Ok next))
    (nextEncoded : pair_forest.encode_lane_from_authenticated_result_v1 next = .ok (.Ok nextImage))
    (resultEncoded : aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1 result =
      .ok (.Ok resultImage)) :
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry19 a) inputs (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () =
      .ok (.Ok (VerifiedImage21 result nextImage resultImage),()) := by
  rw [verify_reduce32]
  exact verify_from_calls22 pool (AspisRefine.FeeL1.V19 a) inputs slot dispatch result next nextImage resultImage
    dispatched invoked validated nextOk nextEncoded resultEncoded

#print axioms verify_reduce32
#print axioms verify_from_calls32
end AspisRefine.Fee32
end
