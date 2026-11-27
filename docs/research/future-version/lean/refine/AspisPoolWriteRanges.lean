import AspisPoolSuccess
import AspisPoolPhysicalFrame

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- The guard preceding every terminal write rules out subtraction wrap.
This statement is generic in the platform word width. -/
theorem write_range_checked (len start stop size : Usize)
    (h : pair_forest.write_range_fits_v1 len start stop size = .ok true) :
    start.val ≤ stop.val ∧ stop.val - start.val = size.val ∧ stop.val ≤ len.val := by
  unfold pair_forest.write_range_fits_v1 at h
  split at h
  · rename_i hs
    change start.val ≤ stop.val at hs
    simp only [Aeneas.Std.lift,bind_ok] at h
    split at h
    · rename_i he
      have hw : (Usize.wrapping_sub stop start).val = stop.val - start.val := by
        rw [Usize.wrapping_sub_val_eq, UScalar.size_def]
        have hb := stop.hBounds
        have ha := start.hBounds
        have hx : stop.val + (2 ^ UScalarTy.Usize.numBits - start.val) =
            (stop.val - start.val) + 2 ^ UScalarTy.Usize.numBits := by omega
        rw [hx,Nat.add_mod]
        have ht : stop.val - start.val < 2 ^ UScalarTy.Usize.numBits := by omega
        simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt ht]
      have hend : stop.val ≤ len.val := by simpa using Result.ok_injective h
      exact ⟨hs,by rw [← hw,he],hend⟩
    · simp at h
  · simp at h

/-- Checked byte replacement preserves the length at every address, even
when different account positions alias. No distinctness premise is needed. -/
theorem write_data_lengths
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hs : start.val ≤ stop.val) (hz : stop.val - start.val = bytes.val.length)
    (he : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length := by
  intro key
  by_cases hk : key = account.key
  · subst key
    have hb := (boundary account start stop bytes before hs hz he h).2.2.1
    rw [hb,List.length_append,List.length_append,List.length_take,List.length_drop]
    rw [Nat.min_eq_left (by omega)]
    omega
  · rw [(boundary account start stop bytes before hs hz he h).2.2.2 key hk]

/-- A guard whose length came from this physical state supplies all three
AccountWriteBoundary range preconditions; no caller no-wrap premise remains. -/
theorem checked_write_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    (∀ key, (post account start stop bytes before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ account.key →
      post account start stop bytes before key = before key ∧
      physicalWorld (post account start stop bytes before) key = physicalWorld before key) := by
  obtain ⟨hs,hz,he⟩ := write_range_checked len start stop (Slice.len bytes) fit
  have hz' : stop.val - start.val = bytes.val.length := by simpa using hz
  rw [hlen] at he
  exact ⟨write_data_lengths post boundary account start stop bytes before hs hz' he h,
    write_data_physical_frame post boundary account start stop bytes before hs hz' he h⟩

#print axioms write_range_checked
#print axioms write_data_lengths
#print axioms checked_write_physical
end AspisRefine.Pool
