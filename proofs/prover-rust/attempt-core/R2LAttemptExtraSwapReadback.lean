import R2LAttemptExtraSwapLoop

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Polymorphic set readback, with only the written coordinate in range. -/
theorem guard_set_read {A : Type} [Inhabited A] {n : Usize} (a : Array A n)
    (i : Usize) (k : Nat) (x : A) (hi : i.val < n.val) :
    (a.set i x)[k]! = if k = i.val then x else a[k]! := by
  by_cases same : k = i.val
  · subst k
    rw [Array.getElem!_Nat_set_eq a i i.val x
      ⟨rfl, by simpa only [Array.length, Array.property] using hi⟩, if_pos rfl]
  · rw [Array.getElem!_Nat_set_ne a i k x (Ne.symm same), if_neg same]

/-- One swap changes exactly the selected coordinate in the two selected rows,
including when those rows rowSame. This retains sequential give-back semantics. -/
theorem extra_swap_cell_readback
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot j : Usize) (hr : rank.val < 4) (hp : pivot.val < 4) (hj : j.val < 5)
    (r k : Nat) :
    ((extraSwapCell matrix rank pivot j)[r]!)[k]! =
      if k = j.val then
        if r = rank.val then (matrix[pivot.val]!)[k]!
        else if r = pivot.val then (matrix[rank.val]!)[k]!
        else (matrix[r]!)[k]!
      else (matrix[r]!)[k]! := by
  have rowCompare : rank.val = pivot.val ↔ pivot.val = rank.val := eq_comm
  by_cases same : k = j.val <;>
    by_cases rr : r = rank.val <;>
      by_cases rp : r = pivot.val <;>
        by_cases rowSame : pivot.val = rank.val <;>
          simp only [extraSwapCell, guard_set_read, hr, hp, hj,
            show (4#usize).val = 4 from rfl, show (5#usize).val = 5 from rfl,
            rowCompare, same, rr, rp, rowSame, ite_true, ite_false] <;> try omega

#print axioms guard_set_read
#print axioms extra_swap_cell_readback
end PTOP.R2L
end
