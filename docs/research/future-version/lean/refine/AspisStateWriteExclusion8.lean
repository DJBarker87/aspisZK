import AspisStatePayerBoundary8

/-! Status: target not yet established. Local checked WRITE exclusion only.
RuntimeAtomic6: named UNADOPTED hypothesis, unused.
EntryOwner8: pending the soundness lead's round 34, unused in this byte argument. -/
noncomputable section
namespace AspisRefine.State.Fold8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- A checked source WRITE to a non-marker-sized target preserves every
existing marker. The physical state here is the actual WRITE predecessor;
instantiating its length observation at that predecessor is essential. -/
theorem checked_write_marker_frame8
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (len : Usize)
    (lengthRead : pair_forest.account_data_len_v1 account = .ok (.Ok len))
    (nonMarkerSize : len.val ≠ 208)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, ExistingMarker8 program before key →
      post account start stop bytes before key = before key := by
  have length := account_data_length before borrow account len lengthRead
  obtain ⟨_,frame⟩ := checked_write_physical post boundary account start stop bytes
    before len length fit success
  intro key marker
  apply (frame key ?_).1
  intro same
  subst key
  exact nonMarkerSize (length.trans marker.2.1)

/-- The two fixed-size mutable forest images used by the source are disjoint
from existing markers. This is arithmetic, not a disjointness trust row. -/
theorem forest_image_sizes_exclude_marker8 (len : Usize)
    (forestSize : len = 384#usize ∨ len = 768#usize) : len.val ≠ 208 := by
  rcases forestSize with rfl | rfl <;> decide

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checked_write_marker_frame8
#check @forest_image_sizes_exclude_marker8
#print axioms checked_write_marker_frame8
#print axioms forest_image_sizes_exclude_marker8
end AspisRefine.State.Fold8
end
