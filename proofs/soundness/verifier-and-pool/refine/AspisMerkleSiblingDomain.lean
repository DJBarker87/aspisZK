import AspisMerkleLevelBody

/-! Exact checked-sibling read domain, including the would-wrap branch. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

def siblingSlice (slot : Slice U8) (at_ : Nat) : Slice U8 :=
  Slice.from ((slot.val.drop at_).take 32) (by
    have h := List.length_take_le 32 (slot.val.drop at_)
    scalar_tac)

theorem sibling_get_exact (slot : Slice U8) (at_ : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      slot {start := at_, «end» := Usize.wrapping_add at_ 32#usize} =
      .ok (if at_.val+32 ≤ slot.val.length then some (siblingSlice slot at_.val) else none) := by
  by_cases enough : at_.val+32 ≤ slot.val.length
  · have endval : (Usize.wrapping_add at_ 32#usize).val = at_.val+32 := by
      rw [Usize.wrapping_add_val_eq]
      change (at_.val+32) % UScalar.size .Usize = _
      apply Nat.mod_eq_of_lt
      have hb := slot.length_ineq
      have hs : Usize.max < UScalar.size .Usize := by
        simp [UScalar.size_UScalarTyUsize, Usize.max, Usize.size]
      omega
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      UScalar.le_equiv, enough, endval, List.slice, siblingSlice]
  · simp only [if_neg enough]
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      UScalar.le_equiv, Slice.length]
    split
    · rename_i guard
      have ha := at_.hSize
      have h32 : 32 < UScalar.size .Usize := by simpa using (32#usize).hSize
      have nowrap : (Usize.wrapping_add at_ 32#usize).val = at_.val+32 := by
        rw [Usize.wrapping_add_val_eq]
        change (at_.val+32) % UScalar.size .Usize = _
        apply Nat.mod_eq_of_lt
        by_contra wrapped
        have hw : UScalar.size .Usize ≤ at_.val+32 := by omega
        have hm : (at_.val+32) % UScalar.size .Usize =
            at_.val+32-UScalar.size .Usize := by
          rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]
        have hg := guard.1
        rw [Usize.wrapping_add_val_eq] at hg
        change at_.val ≤ (at_.val+32) % UScalar.size .Usize at hg
        rw [hm] at hg
        omega
      rw [nowrap] at guard
      exact False.elim (enough guard.2)
    · rfl


#print axioms sibling_get_exact
end AspisRefine.Merkle
end
