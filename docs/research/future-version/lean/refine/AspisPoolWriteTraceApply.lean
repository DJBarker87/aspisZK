import AspisPoolTerminalWritePhysical

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- A mathematical composition of the three already checked boundaries.
The caller binds these three lengths to their source reads and predecessor
state. The second root-page boundary is threaded by root_page_physical. -/
theorem write_trace_apply
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (la pa ma : solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (pw : pair_forest.RootPageWriteV1) (le ll pl ml : Usize)
    (hl : ll.val = (before la.key).copied_data.deref.val.length)
    (hp : pl.val = (before pa.key).copied_data.deref.val.length)
    (hm : ml.val = (before ma.key).copied_data.deref.val.length)
    (fl : pair_forest.write_range_fits_v1 ll 0#usize le
      (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true)
    (fp : pair_forest.root_page_write_fits_v1 pw pl = .ok true)
    (fm : pair_forest.write_range_fits_v1 ml 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Slice.len (Array.to_slice image)) = .ok true)
    (wl : account_write.write_account_data_v1 la 0#usize le
      (Array.to_slice verified.next_lane_image) = .ok (.Ok ()))
    (wp : pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()))
    (wm : account_write.write_account_data_v1 ma 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    (∀ key, (terminalWritePost post la pa ma le verified image pw before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ ma.key →
      terminalWritePost post la pa ma le verified image pw before key = before key) := by
  obtain ⟨length1,frame1⟩ := checked_write_physical post boundary la 0#usize le
    (Array.to_slice verified.next_lane_image) before ll hl fl wl
  obtain ⟨length2,frame2⟩ := root_page_physical post boundary pa pw
    (post la 0#usize le (Array.to_slice verified.next_lane_image) before) pl
    (hp.trans (length1 pa.key).symm) fp wp
  obtain ⟨length3,frame3⟩ := checked_write_physical post boundary ma 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image) _ ml
    (hm.trans ((length2 ma.key).trans (length1 ma.key)).symm) fm wm
  refine ⟨fun key => (length3 key).trans ((length2 key).trans (length1 key)),?_⟩
  intro key hla hpa hma
  exact (frame3 key hma).1.trans ((frame2 key hpa).trans (frame1 key hla).1)

#print axioms write_trace_apply
end AspisRefine.Pool
