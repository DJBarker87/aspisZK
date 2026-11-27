import AspisPoolSettlementPath
import AspisPoolWriteRanges
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The successful source length helper reads the current physical bytes. -/
theorem account_data_length
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (account : solana_account_info.AccountInfo) (len : Usize)
    (h : pair_forest.account_data_len_v1 account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at h
  obtain ⟨⟨res,back⟩,hb,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp at h
  | Ok guard =>
    obtain ⟨bytes,hd,h⟩ := bind_ok_inv _ _ _ h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    have hbytes := borrow account guard back bytes hb hd
    rw [← he]
    simp only [hbytes,Slice.len,Usize.ofNatCore_val_eq]

/-- Successful final writes carry all range guards, all source length reads,
and the source-ordered write calls. The created-length shortcut is retained
explicitly; it is not confused with a fresh SDK read. -/
theorem terminal_write_checked_calls
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd laneLen pageLen markerLen,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      pair_forest.account_data_len_v1 laneAccount = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 pageAccount = .ok (.Ok pageLen) ∧
      pair_forest.created_or_account_data_len_v1 created markerAccount = .ok (.Ok markerLen) ∧
      pair_forest.write_range_fits_v1 laneLen 0#usize laneEnd
        (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 pageWrite pageLen = .ok true ∧
      pair_forest.write_range_fits_v1 markerLen 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice image)) = .ok true ∧
      account_write.write_account_data_v1 laneAccount 0#usize laneEnd
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pageAccount pageWrite = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAccount 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  unfold pair_forest.write_terminal_accounts_v1 at h
  simp only [Aeneas.Std.lift,bind_ok] at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,h⟩

#print axioms account_data_length
#print axioms terminal_write_checked_calls
end AspisRefine.Pool
