import AspisFeeVerify32

/-! Round 10, step 3 (part). The write stage and the whole handler of a fee withdrawal, forward
direction, on `Entry19`.

`writes32` is `writes21` on `Entry19` with `Layout19`: the write stage reads accounts 2, 3 and 4 only. `handler_from_stages32` is `handler_from_stages22` with the
fee settlement between the withdrawal settlement and the writes: the load, prepare (with the fee
plan), verify, both settlements, the writes and the return-data set compose to the handler's Ok. -/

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
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostRuntime" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1

theorem writes32 (a : Fin 19 → solana_account_info.AccountInfo) (lane : Lane12)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (oldLane : Array U8 768#usize) (oldPage : Array U8 8256#usize)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok (g 2),r 2))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) = .ok (Array.to_slice oldLane))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok (g 3),r 3))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 3) = .ok (Array.to_slice oldPage))
    (markerBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 4),r 4))
    (markerRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 4) = .ok (Array.to_slice (zeroBytes3 208#usize)))
    (obs : ObsWrites21 (AspisRefine.FeeL1.V19 a) verified.next_lane_image
      (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) marker) :
    pair_forest.write_terminal_accounts_v1 (Entry19 a)
      (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) lane verified marker none = .ok (.Ok ()) := by
  have append := page_append_two12 (⟨(a 2).key,0#u64,0#u64,2#u16⟩ : history.RootPageHeaderV1)
    verified.authenticated.value.verified_afterstate.next_root _ rfl (digest_encoder_returns _)
  have laneLen := length_from_borrow12 (a 2) (g 2) (r 2) _ laneBorrow laneRead
  have pageLen := length_from_borrow12 (a 3) (g 3) (r 3) _ pageBorrow pageRead
  have markerLen := length_from_borrow12 (a 4) (g 4) (r 4) _ markerBorrow markerRead
  simp only [array_len12] at laneLen pageLen markerLen
  have subLane : Usize.wrapping_sub 768#usize 0#usize = 768#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 768#usize 0#usize (by decide)
  have subRoot : Usize.wrapping_sub 160#usize 128#usize = 32#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 160#usize 128#usize (by decide)
  have subFilled : Usize.wrapping_sub 58#usize 56#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 58#usize 56#usize (by decide)
  have subMarker : Usize.wrapping_sub 208#usize 0#usize = 208#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 208#usize 0#usize (by decide)
  obtain ⟨wl,wr,wf,wm⟩ := obs
  simp [pair_forest.write_terminal_accounts_v1,Entry19,Slice.index_usize,Layout19,
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,pair_forest.terminal_page_write_v1,
    append,PageAppend12,laneLen,pageLen,markerLen,pair_forest.created_or_account_data_len_v1,
    pair_forest.write_range_fits_v1,pair_forest.root_page_write_fits_v1,pair_forest.write_root_page_v1,
    AspisRefine.FeeL1.V19] at wl wr wf wm ⊢
  simp [wl,wr,wf,wm,lane_size12,array_len12,
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    subLane,subRoot,subFilled,subMarker,lift,bind_tc_eq]

theorem handler_from_stages32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (inputs : pair_forest.TerminalInputsV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (loaded : pair_forest.load_terminal_inputs_v1 pool (Entry19 a) wire = .ok (.Ok inputs))
    (prepared : pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
      .ok (.Ok (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩,marker,some (.Spl plan),some (.Spl fplan),none),runtime))
    (checked : pair_forest.verify_terminal_v1 hostRuntime pool (Entry19 a) inputs
      (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) slot () = .ok (.Ok verified,()))
    (settled : pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry19 a) (a 0) 11#usize (some (.Spl plan)) =
      .ok (.Ok (),runtime))
    (feeSettled : pair_forest.settle_terminal_fee_v1 solana runtime (Entry19 a) (a 0) 11#usize inputs.withdrawal (.Spl fplan) =
      .ok (.Ok (),runtime))
    (written : pair_forest.write_terminal_accounts_v1 (Entry19 a)
      (Layout19 ⟨(a 2).key,0#u64,0#u64,2#u16⟩) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()))
    (returnSet : solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()) :
    pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) wire slot rent runtime = .ok (.Ok (),runtime) := by
  have at0 : Slice.index_usize (Entry19 a) 0#usize = .ok (a 0) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 pair_forest.process_pair_forest_terminal_with_host_v1
  simp only [loaded,bind_ok,prepared,uncurry_apply_pair]
  rw [checked]
  simp only [bind_ok,uncurry_apply_pair,at0]
  simp only [Layout19] at written ⊢
  simp [settled,feeSettled,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker,written,
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.set_return_data,
    returnSet,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms writes32
#print axioms handler_from_stages32
end AspisRefine.Fee32
end
