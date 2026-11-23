import AspisWithdrawSettle21
import AspisWithdrawPageThree52
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash52
attribute [local instance] Classical.propDecidable

def ObsWrites52 (a : Fin 17 → solana_account_info.AccountInfo)
    (nextLane : Array U8 768#usize) (rootBytes : Array U8 32#usize) (marker : Array U8 208#usize) : Prop :=
  account_write.write_account_data_v1 (a 2) 0#usize 768#usize (Array.to_slice nextLane) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 160#usize 192#usize (Array.to_slice rootBytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 56#usize 58#usize
    (Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add 3#u16 1#u16))) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 4) 0#usize 208#usize (Array.to_slice marker) = .ok (.Ok ())

/-- Round 52: the withdrawal writes at the three-root page (slot 3, offsets 160 to 192; filled 3 to 4). Copy of `writes21` with those constants.
All three length reads precede the four writes. They use the same
entry lane/page/zero-marker images used by the preceding source stages. -/
theorem writes52 (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (oldLane : Array U8 768#usize) (oldPage : Array U8 8256#usize)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok (g 2),r 2))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) = .ok (Array.to_slice oldLane))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok (g 3),r 3))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 3) = .ok (Array.to_slice oldPage))
    (markerBorrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 4),r 4))
    (markerRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 4) = .ok (Array.to_slice (zeroBytes3 208#usize)))
    (obs : ObsWrites52 a verified.next_lane_image
      (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) marker) :
    pair_forest.write_terminal_accounts_v1 (Entry18 a)
      (Layout18 ⟨(a 2).key,0#u64,0#u64,3#u16⟩) lane verified marker none = .ok (.Ok ()) := by
  have append := page_append_three52 (⟨(a 2).key,0#u64,0#u64,3#u16⟩ : history.RootPageHeaderV1)
    verified.authenticated.value.verified_afterstate.next_root _ rfl (digest_encoder_returns _)
  have laneLen := length_from_borrow12 (a 2) (g 2) (r 2) _ laneBorrow laneRead
  have pageLen := length_from_borrow12 (a 3) (g 3) (r 3) _ pageBorrow pageRead
  have markerLen := length_from_borrow12 (a 4) (g 4) (r 4) _ markerBorrow markerRead
  simp only [array_len12] at laneLen pageLen markerLen
  have subLane : Usize.wrapping_sub 768#usize 0#usize = 768#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 768#usize 0#usize (by decide)
  have subRoot : Usize.wrapping_sub 192#usize 160#usize = 32#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 192#usize 160#usize (by decide)
  have subFilled : Usize.wrapping_sub 58#usize 56#usize = 2#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 58#usize 56#usize (by decide)
  have subMarker : Usize.wrapping_sub 208#usize 0#usize = 208#usize := by
    apply UScalar.eq_of_val_eq; simpa using small_sub12 208#usize 0#usize (by decide)
  obtain ⟨wl,wr,wf,wm⟩ := obs
  simp [pair_forest.write_terminal_accounts_v1,Entry18,Slice.index_usize,Layout18,
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,pair_forest.terminal_page_write_v1,
    append,PageAppend52,laneLen,pageLen,markerLen,pair_forest.created_or_account_data_len_v1,
    pair_forest.write_range_fits_v1,pair_forest.root_page_write_fits_v1,pair_forest.write_root_page_v1,
    wl,wr,wf,wm,lane_size12,array_len12,
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    subLane,subRoot,subFilled,subMarker,lift,bind_tc_eq]

#print axioms writes52
end AspisRefine.BorrowFix52
end
