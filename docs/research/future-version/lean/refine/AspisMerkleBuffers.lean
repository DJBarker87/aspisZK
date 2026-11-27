import AspisMerkleKeys

/-! Non-overwrite facts needed by the merged traversal's in-place index array.
The carried index is essential at w=i: the write replaces idx[i] after its
value has been saved. These local facts do not assert a whole-loop join. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

abbrev Indices := Aeneas.Std.Array U32 22#usize
abbrev Digests := Aeneas.Std.Array DigestBytes 22#usize

/-- A write to an already-consumed index leaves every future read unchanged. -/
theorem write_preserves_unread {α : Type} (xs : List α) (w i : Nat)
    (v : α) (written : w ≤ i) (j : Nat) (unread : i < j)
    (bound : j < xs.length) :
    (xs.set w v)[j]'(by simpa using bound) = xs[j] := by
  simp [List.getElem_set, show w ≠ j by omega]

/-- It also leaves the entire unread suffix unchanged, including when w=i. -/
theorem write_preserves_suffix {α : Type} (xs : List α) (w i : Nat)
    (v : α) (written : w ≤ i) :
    (xs.set w v).drop (i+1) = xs.drop (i+1) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_drop]
    exact write_preserves_unread xs w i v written (i+1+j) (by omega)
      (by simp only [List.length_drop] at h₂; omega)

/-- The mutable output prefix grows by one parent without changing prior parents. -/
theorem write_appends_prefix {α : Type} (xs : List α) (w : Nat)
    (v : α) (bound : w < xs.length) :
    (xs.set w v).take (w+1) = xs.take w ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left (by omega : w+1 ≤ xs.length),
      Nat.min_eq_left (by omega : w ≤ xs.length)]
  · intro j h₁ h₂
    simp only [List.length_take, List.length_set] at h₁
    have hj : j ≤ w := by omega
    by_cases he : j < w
    · simp [List.getElem_append, he, List.getElem_take,
        List.getElem_set, show w ≠ j by omega,
        show j < (xs.take w).length by simp; omega] <;> omega
    · have heq : j = w := by omega
      subst j
      simp [List.getElem_append, List.length_take,
        Nat.min_eq_left (by omega : w ≤ xs.length), List.getElem_set]

/-- S1 verifier:5891,5896,5908,5954,5990: the guarded one-step increment. -/
theorem read_step_no_wrap (i n : Usize) (guard : i.val < n.val) :
    (Usize.wrapping_add i 1#usize).val = i.val+1 := by
  rw [Usize.wrapping_add_val_eq]
  have hb := n.hSize
  exact Nat.mod_eq_of_lt (by change i.val+1 < UScalar.size .Usize; omega)

/-- S1 verifier:5914: the occupied-pair branch consumes two entries. -/
theorem pair_step_no_wrap (i n : Usize) (guard : i.val+1 < n.val) :
    (Usize.wrapping_add i 2#usize).val = i.val+2 := by
  rw [Usize.wrapping_add_val_eq]
  have hb := n.hSize
  exact Nat.mod_eq_of_lt (by change i.val+2 < UScalar.size .Usize; omega)

#print axioms write_preserves_unread
#print axioms write_preserves_suffix
#print axioms write_appends_prefix
#print axioms read_step_no_wrap
#print axioms pair_step_no_wrap
end AspisRefine.Merkle
