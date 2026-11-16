import AspisMerkleBuffers

/-! S1's sibling-slot additions are proved from a successful checked get.
The would-wrap path is a failed read, never a successful wrapped access. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

theorem sibling_read_no_wrap (slot : Slice U8) («at» : Usize) (sibling : Slice U8)
    (read : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot { start := «at», «end» := Usize.wrapping_add «at» 32#usize } = .ok (some sibling)) :
    (Usize.wrapping_add «at» 32#usize).val = «at».val + 32 ∧
    «at».val + 32 ≤ slot.val.length ∧
    sibling.val = (slot.val.drop «at».val).take 32 := by
  simp only [core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv, Slice.length] at read
  split at read
  · rename_i guard
    have ha := «at».hSize
    have h32 : 32 < UScalar.size .Usize := (32#usize).hSize
    have he : (Usize.wrapping_add «at» 32#usize).val = «at».val+32 := by
      rw [Usize.wrapping_add_val_eq]
      change («at».val+32) % UScalar.size .Usize = _
      apply Nat.mod_eq_of_lt
      by_contra wrapped
      have hw : UScalar.size .Usize ≤ «at».val+32 := by omega
      have hm : («at».val+32) % UScalar.size .Usize =
          «at».val+32-UScalar.size .Usize := by
        rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
      have hg := guard.1
      rw [Usize.wrapping_add_val_eq] at hg
      change «at».val ≤ («at».val+32) % UScalar.size .Usize at hg
      rw [hm] at hg
      omega
    refine ⟨he, by rw [he] at guard; exact guard.2, ?_⟩
    simp only [Result.ok.injEq, Option.some.injEq] at read
    subst sibling
    simp [List.slice, he]
  · simp at read

#print axioms sibling_read_no_wrap
end AspisRefine.Merkle
