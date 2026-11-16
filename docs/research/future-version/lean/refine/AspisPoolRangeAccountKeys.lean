import AspisPoolAccountDisjoint
import AspisPoolTerminalRanges

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Lift a readable subslice position back into its original account slice.
The successful range and index checks discharge the wrapping-add bound. -/
theorem range_account_index
    (accounts tokens : Slice solana_account_info.AccountInfo) (start stop i : Usize)
    (a : solana_account_info.AccountInfo)
    (hr : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts {start := start, «end» := stop} = .ok tokens)
    (hi : Slice.index_usize tokens i = .ok a) :
    (Usize.wrapping_add start i).val = start.val + i.val ∧
    Slice.index_usize accounts (Usize.wrapping_add start i) = .ok a := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at hr
  split at hr
  · rename_i bounds
    have he := Result.ok_injective hr
    subst tokens
    have hb := account_index_bound _ i a hi
    simp only [Slice.from_val, List.slice_length] at hb
    have hsum : start.val + i.val < stop.val := by scalar_tac
    have hn : (Usize.wrapping_add start i).val = start.val + i.val := by
      rw [Usize.wrapping_add_val_eq]
      have hs := stop.hSize
      exact Nat.mod_eq_of_lt (by scalar_tac)
    refine ⟨hn,?_⟩
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hi ⊢
    simp only [Slice.from_val] at hi
    rw [List.getElem?_slice _ _ _ _ (by scalar_tac)] at hi
    rw [hn]
    exact hi
  · simp at hr

#print axioms range_account_index
end AspisRefine.Pool
