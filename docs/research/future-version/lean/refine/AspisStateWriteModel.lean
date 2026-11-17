import AspisStateMarkerPost

/-! Status: target not yet established. Satisfiability of the reused write
row only; not of the still incomplete complete-transaction interface. -/
noncomputable section
namespace AspisRefine.State
open Aeneas Aeneas.Std AspisX2

private theorem replacement_length (old bytes : List U8) (start stop : Nat)
    (hs : start ≤ stop) (hz : stop - start = bytes.length) (he : stop ≤ old.length) :
    (old.take start ++ bytes ++ old.drop stop).length = old.length := by
  simp only [List.length_append,List.length_take,List.length_drop]
  rw [Nat.min_eq_left (by omega)]
  omega

/-- A total byte replacement model for the existing SDK boundary. Out-of-range
calls are left unchanged; the row imposes no success requirement there. -/
def byteWriteModel : WriteDataPostState := by
  classical
  exact fun account start stop bytes before =>
    if hr : start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
        stop.val ≤ (before account.key).copied_data.deref.val.length then
      fun key => if key = account.key then
        { before key with copied_data := (alloc.vec.Vec.from
            ((before account.key).copied_data.deref.val.take start.val ++ bytes.val ++
              (before account.key).copied_data.deref.val.drop stop.val)
            (by
              rw [replacement_length _ _ _ _ hr.1 hr.2.1 hr.2.2]
              exact (before account.key).copied_data.deref.length_ineq)) }
        else before key
    else before

theorem byte_write_row_satisfiable :
    AspisContracts.AccountWriteBoundary.poolWriteData byteWriteModel := by
  classical
  intro account start stop bytes before hs hz he success
  dsimp only [byteWriteModel]
  rw [dite_eq_left ⟨hs,hz,he⟩]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [ite_true]
  · simp only [ite_true]
  · simp [alloc.vec.Vec.deref]
  · intro key hk
    simp only [ite_eq_right hk]

/-- The positive semantic row and exact-size premise have a joint physical
model. This does not manufacture a successful emitted terminal execution. -/
theorem write_row_and_size_satisfiable
    (account : solana_account_info.AccountInfo) (image : Array U8 208#usize) :
    ∃ (post : WriteDataPostState) (before : PhysicalAccountState),
      AspisContracts.AccountWriteBoundary.poolWriteData post ∧
      (before account.key).copied_data.deref.val.length = 208 := by
  refine ⟨byteWriteModel, fun _ =>
    { copied_owner := account.owner, copied_lamports := 0#u64,
      copied_data := ⟨Array.to_slice image⟩ }, byte_write_row_satisfiable, ?_⟩
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- The boundary row has content: an SDK model that silently loses a successful
write violates it whenever the requested full marker image differs. -/
theorem lost_write_violates_row
    (before : PhysicalAccountState) (account : solana_account_info.AccountInfo)
    (image : Array U8 208#usize)
    (size : (before account.key).copied_data.deref.val.length = 208)
    (different : (before account.key).copied_data.deref.val ≠ image.val)
    (success : account_write.write_account_data_v1 account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    ¬ AspisContracts.AccountWriteBoundary.poolWriteData
      (fun _ _ _ _ state => state) := by
  intro row
  exact different (marker_last_write _ row before account image size success).2.2.1

/-- The 208-byte premise carries content: on a longer account the actual row
retains a suffix, so claiming that the whole account equals the image is false. -/
theorem oversized_marker_retains_suffix
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState) (account : solana_account_info.AccountInfo)
    (image : Array U8 208#usize)
    (larger : 208 < (before account.key).copied_data.deref.val.length)
    (success : account_write.write_account_data_v1 account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    (post account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) before account.key).copied_data.deref.val ≠ image.val := by
  have hl := AspisRefine.Pool.write_data_lengths post row account 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image) before (by decide) (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES])
    (by simpa [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] using larger.le) success account.key
  intro eq
  rw [eq] at hl
  have len : image.val.length = 208 := by simp
  rw [len] at hl
  omega

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @byte_write_row_satisfiable
#check @write_row_and_size_satisfiable
#check @lost_write_violates_row
#check @oversized_marker_retains_suffix
#print axioms byte_write_row_satisfiable
#print axioms write_row_and_size_satisfiable
#print axioms lost_write_violates_row
#print axioms oversized_marker_retains_suffix
end AspisRefine.State
end
