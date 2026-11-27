import AspisMerkleSort
import Mathlib.Data.List.Perm.Basic

/-! The moving-hole invariant for the actual adjacent-swap pass. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1

def keyAt (keys : Keys) (i : Nat) : Nat := keys.val[i]!.val

def PrefixOrdered (keys : Keys) (width : Nat) : Prop :=
  ∀ a b, a < b → b < width → keyAt keys a ≤ keyAt keys b

/-- Deleting the current key leaves a sorted prefix; the key is below its suffix. -/
def HoleOrdered (keys : Keys) (width j : Nat) : Prop :=
  (∀ a b, a < b → b < width → a ≠ j → b ≠ j → keyAt keys a ≤ keyAt keys b) ∧
  (∀ b, j < b → b < width → keyAt keys j ≤ keyAt keys b)

theorem swapKeys_at (keys : Keys) (j a : Nat) (bound : a < 22) :
    keyAt (swapKeys keys j) a =
      if a = j then keyAt keys (j-1)
      else if a = j-1 then keyAt keys j else keyAt keys a := by
  have ha : a < keys.val.length := by simpa using bound
  unfold keyAt swapKeys
  rw [Array.from_val]
  rw [getElem!_pos _ a (by simpa only [List.length_set] using ha)]
  simp only [List.getElem_set]
  rw [← getElem!_pos keys.val a ha]
  by_cases haj : a = j
  · simp only [haj, if_pos rfl, eq_self_iff_true, ↓reduceIte]
  · by_cases ha1 : a = j-1
    · simp only [if_neg (Ne.symm haj), if_neg haj, if_pos (Eq.symm ha1), if_pos ha1]
    · simp only [if_neg (Ne.symm haj), if_neg haj,
        if_neg (Ne.symm ha1), if_neg ha1]

theorem hole_start (keys : Keys) (j : Nat) (ordered : PrefixOrdered keys j) :
    HoleOrdered keys (j+1) j := by
  constructor
  · intro a b hab hb ha hj
    exact ordered a b hab (by omega)
  · intro b hb hwidth
    omega

theorem hole_swap (keys : Keys) (width j : Nat) (hw : width ≤ 22)
    (hj : 0 < j) (hwidth : j < width) (inv : HoleOrdered keys width j)
    (swaps : keyAt keys j < keyAt keys (j-1)) :
    HoleOrdered (swapKeys keys j) width (j-1) := by
  constructor
  · intro a b hab hb ha hbj
    rw [swapKeys_at keys j a (by omega), swapKeys_at keys j b (by omega)]
    simp only [if_neg ha, if_neg hbj]
    by_cases haj : a = j
    · by_cases hbj' : b = j
      · omega
      · simp only [if_pos haj, if_neg hbj']
        exact inv.1 (j-1) b (by omega) hb (by omega) hbj'
    · by_cases hbj' : b = j
      · simp only [if_neg haj, if_pos hbj']
        exact inv.1 a (j-1) (by omega) (by omega) haj (by omega)
      · simp only [if_neg haj, if_neg hbj']
        exact inv.1 a b hab hb haj hbj'
  · intro b hb hbwidth
    rw [swapKeys_at keys j (j-1) (by omega), swapKeys_at keys j b (by omega)]
    simp only [show j-1 ≠ j by omega, ↓reduceIte]
    split_ifs with hbj hbj1
    · omega
    · omega
    · exact inv.2 b (by omega) hbwidth

theorem hole_finish (keys : Keys) (width j : Nat) (hj : j < width)
    (inv : HoleOrdered keys width j)
    (stopped : j = 0 ∨ keyAt keys (j-1) ≤ keyAt keys j) :
    PrefixOrdered keys width := by
  intro a b hab hb
  by_cases ha : a = j
  · subst a
    exact inv.2 b hab hb
  · by_cases hbj : b = j
    · subst b
      rcases stopped with hz | hs
      · omega
      · by_cases he : a = j-1
        · simpa [he] using hs
        · exact Nat.le_trans (inv.1 a (j-1) (by omega) (by omega) ha (by omega)) hs
    · exact inv.1 a b hab hb ha hbj

theorem insertPass_ordered (keys : Keys) (width j : Nat)
    (hw : width ≤ 22) (hj : j < width) (inv : HoleOrdered keys width j) :
    PrefixOrdered (insertPass j keys) width := by
  induction j generalizing keys with
  | zero => exact hole_finish keys width 0 hj inv (Or.inl rfl)
  | succ j ih =>
    simp only [insertPass]
    split
    · rename_i swaps
      apply ih _ (by omega)
      apply hole_swap keys width (j+1) hw (by omega) hj inv
      exact swaps
    · rename_i stopped
      exact hole_finish keys width (j+1) hj inv (Or.inr (by exact Nat.le_of_not_gt stopped))

/-- A completed emitted insertion pass extends the ordered prefix by one. -/
theorem insertion_extends_order (keys : Keys) (j : Usize) (bound : j.val < 22)
    (ordered : PrefixOrdered keys j.val) :
    aspis_r1_cost_probe.verifier.candidate.one_tx.merged_keys_loop1_loop0 keys j =
      .ok (insertPass j.val keys) ∧
    PrefixOrdered (insertPass j.val keys) (j.val+1) := by
  exact ⟨insertion_loop keys j bound,
    insertPass_ordered keys (j.val+1) j.val (by omega) (by omega)
      (hole_start keys j.val ordered)⟩

theorem adjacent_writes_perm {α : Type} [Inhabited α] (xs : List α) (j : Nat)
    (bound : j+1 < xs.length) :
    ((xs.set j xs[j+1]!).set (j+1) xs[j]!).Perm xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at bound
    | cons a tail =>
      cases tail with
      | nil => simp at bound
      | cons b rest => simpa using List.Perm.swap a b rest
  | succ j ih =>
    cases xs with
    | nil => simp at bound
    | cons a tail =>
      simpa using List.Perm.cons a (ih tail (by simpa using bound))

theorem insertPass_perm (keys : Keys) (j : Nat) (bound : j < 22) :
    (insertPass j keys).val.Perm keys.val := by
  induction j generalizing keys with
  | zero => exact List.Perm.refl _
  | succ j ih =>
    simp only [insertPass]
    split
    · exact (ih _ (by omega)).trans
        (by simpa only [swapKeys, Array.from_val, Nat.add_sub_cancel] using
          adjacent_writes_perm keys.val j (by simpa using bound))
    · exact List.Perm.refl _

#print axioms insertion_extends_order
#print axioms adjacent_writes_perm
#print axioms insertPass_perm

#print axioms swapKeys_at
#print axioms hole_start
#print axioms hole_swap
#print axioms hole_finish
#print axioms insertPass_ordered
end AspisRefine.Merkle
