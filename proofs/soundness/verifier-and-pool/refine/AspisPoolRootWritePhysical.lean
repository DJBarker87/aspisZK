import AspisPoolWriteRanges

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Source-ordered physical interpretation of the root-page writes. Append
performs its root write first and its filled-count write on that post-state. -/
def rootPagePost (post : WriteDataPostState) (account : solana_account_info.AccountInfo)
    (write : pair_forest.RootPageWriteV1) (before : PhysicalAccountState) : PhysicalAccountState :=
  match write with
  | .TwoRootPrefix bytes => post account 0#usize 128#usize (Array.to_slice bytes) before
  | .OneRootPrefix bytes => post account 0#usize 96#usize (Array.to_slice bytes) before
  | .AppendOne a => post account a.filled_start a.filled_end (Array.to_slice a.filled_bytes)
      (post account a.root_start a.root_end (Array.to_slice a.root_bytes) before)

private theorem add_size (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = .ok z := by
  change UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

/-- Both root-page prefix constants evaluate without a platform-width axiom. -/
theorem root_prefix_sizes :
    history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES = .ok 96#usize ∧
    history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES = .ok 128#usize := by
  constructor
  · simp only [history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES,history.PAGE_ROOTS_OFFSET]
    exact add_size 64#usize 32#usize 96#usize (by rfl)
  · simp only [history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES,history.PAGE_ROOTS_OFFSET]
    exact add_size 64#usize 64#usize 128#usize (by rfl)

/-- A successful checked root-page write preserves every account's byte
length and the full physical state away from the page. In the append branch,
the second boundary is applied to the first boundary's post-state. -/
theorem root_page_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    (∀ key, (rootPagePost post account write before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ account.key → rootPagePost post account write before key = before key) := by
  cases write with
  | TwoRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.2,
      Aeneas.Std.lift,bind_ok] at fit
    simp only [pair_forest.write_root_page_v1,root_prefix_sizes.2,
      Aeneas.Std.lift,bind_ok] at h
    obtain ⟨hl,hf⟩ := checked_write_physical post boundary account 0#usize 128#usize
      (Array.to_slice bytes) before len hlen fit h
    exact ⟨hl,fun key hk => (hf key hk).1⟩
  | OneRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.1,
      Aeneas.Std.lift,bind_ok] at fit
    simp only [pair_forest.write_root_page_v1,root_prefix_sizes.1,
      Aeneas.Std.lift,bind_ok] at h
    obtain ⟨hl,hf⟩ := checked_write_physical post boundary account 0#usize 96#usize
      (Array.to_slice bytes) before len hlen fit h
    exact ⟨hl,fun key hk => (hf key hk).1⟩
  | AppendOne a =>
    simp only [pair_forest.root_page_write_fits_v1,Aeneas.Std.lift,bind_ok] at fit
    obtain ⟨b,hfit1,fit⟩ := bind_ok_inv _ _ _ fit
    cases b with
    | false => simp at fit
    | true =>
      simp only [ite_true] at fit
      simp only [pair_forest.write_root_page_v1,Aeneas.Std.lift,bind_ok] at h
      obtain ⟨r,hfirst,h⟩ := bind_ok_inv _ _ _ h
      cases r with
      | Err e => simp at h
      | Ok u =>
        cases u
        obtain ⟨hl1,hf1⟩ := checked_write_physical post boundary account a.root_start a.root_end
          (Array.to_slice a.root_bytes) before len hlen hfit1 hfirst
        have hlen2 : len.val =
            (post account a.root_start a.root_end (Array.to_slice a.root_bytes) before account.key).copied_data.deref.val.length :=
          hlen.trans (hl1 account.key).symm
        obtain ⟨hl2,hf2⟩ := checked_write_physical post boundary account a.filled_start a.filled_end
          (Array.to_slice a.filled_bytes) _ len hlen2 fit h
        exact ⟨fun key => (hl2 key).trans (hl1 key),
          fun key hk => (hf2 key hk).1.trans (hf1 key hk).1⟩

#print axioms root_prefix_sizes
#print axioms root_page_physical
end AspisRefine.Pool
