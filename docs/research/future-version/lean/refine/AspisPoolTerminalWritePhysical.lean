import AspisPoolWriteSourceChecks
import AspisPoolNonTokenWrites

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The shortcut is a previous CPI copy length, rather than a fresh read.
The absent case is proved using the actual borrow at the write stage. -/
theorem created_or_read_length
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (account : solana_account_info.AccountInfo) (created : Option Usize) (len : Usize)
    (shortcut : ∀ n, created = some n →
      n.val = (before account.key).copied_data.deref.val.length)
    (h : pair_forest.created_or_account_data_len_v1 created account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length := by
  cases created with
  | none => exact account_data_length before borrow account len h
  | some n =>
    have he : n = len := core.result.Result.Ok.inj (Result.ok_injective h)
    subst len
    exact shortcut n rfl

/-- Source order is lane, page (itself possibly two writes), then marker. -/
def terminalWritePost (post : WriteDataPostState)
    (lane page marker : solana_account_info.AccountInfo) (laneEnd : Usize)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (pageWrite : pair_forest.RootPageWriteV1) (before : PhysicalAccountState) :
    PhysicalAccountState :=
  post marker 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image)
    (rootPagePost post page pageWrite
      (post lane 0#usize laneEnd (Array.to_slice verified.next_lane_image) before))

/-- Bind all final-stage source length reads to one pre-write state, then
apply each write to its predecessor. Length transport holds even for aliases.
This is a write-stage theorem: its shortcut premise must come from marker
creation and the intervening CPI frames in a handler composition. -/
theorem terminal_writes_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (shortcut : ∀ account n,
      Slice.index_usize accounts layout.marker_index = .ok account → created = some n →
      n.val = (before account.key).copied_data.deref.val.length)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      (∀ key, (terminalWritePost post laneAccount pageAccount markerAccount laneEnd
        verified image pageWrite before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length) ∧
      (∀ key, key ≠ laneAccount.key → key ≠ pageAccount.key → key ≠ markerAccount.key →
        terminalWritePost post laneAccount pageAccount markerAccount laneEnd
          verified image pageWrite before key = before key) := by
  obtain ⟨la,pa,ma,pw,le,ll,pl,ml,hla,hma,hll,hpl,hml,fl,fp,fm,wl,wp,wm⟩ :=
    terminal_write_checked_calls accounts layout lane verified image created h
  have hl := account_data_length before borrow la ll hll
  have hp := account_data_length before borrow pa pl hpl
  have hm := created_or_read_length before borrow ma created ml (shortcut ma · hma) hml
  obtain ⟨length1,frame1⟩ := checked_write_physical post boundary la 0#usize le
    (Array.to_slice verified.next_lane_image) before ll hl fl wl
  obtain ⟨length2,frame2⟩ := root_page_physical post boundary pa pw
    (post la 0#usize le (Array.to_slice verified.next_lane_image) before) pl
    (hp.trans (length1 pa.key).symm) fp wp
  obtain ⟨length3,frame3⟩ := checked_write_physical post boundary ma 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image) _ ml
    (hm.trans ((length2 ma.key).trans (length1 ma.key)).symm) fm wm
  refine ⟨la,pa,ma,pw,le,hla,hma,?_,?_⟩
  · intro key
    exact (length3 key).trans ((length2 key).trans (length1 key))
  · intro key hla hpa hma
    exact (frame3 key hma).1.trans ((frame2 key hpa).trans (frame1 key hla).1)

#print axioms created_or_read_length
#print axioms terminalWritePost
#print axioms terminal_writes_physical
end AspisRefine.Pool
