import SourceBase

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis

theorem index_bang {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (i : Usize) (h : i.val < a.length) :
    Array.index_usize a i = ok a.val[i.val]! := by
  rw [array_index a i h]
  exact congrArg ok (getElem!_pos a.val i.val h).symm

theorem set_at {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (j : Usize) (z : α) (hj : j.val < a.length) :
    (a.set j z).val[j.val]! = z := by
  simpa only [Array.getElem!_Nat_eq] using
    Array.getElem!_Nat_set_eq a j j.val z ⟨rfl, hj⟩

theorem set_ne {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (j : Usize) (i : Nat) (z : α) (hi : i ≠ j.val) :
    (a.set j z).val[i]! = a.val[i]! := by
  simpa only [Array.getElem!_Nat_eq] using
    Array.getElem!_Nat_set_ne a j i z (Ne.symm hi)

def cell (m : Matrix) (r c : Nat) : F := m.val[r]!.val[c]!

/-- Total native return, with the unique changed matrix cell and complete frame. -/
theorem matrix_cell (m : Matrix) (v : Column) (dest i : Usize)
    (hi : i.val < 112) (ha : dest.val < 258) :
    ∃ out, prover.guard_matrix_cell m v dest i = ok out ∧
      ∀ r c, cell out r c =
        if r = i.val ∧ c = dest.val then v.val[i.val]! else cell m r c := by
  let row := m.val[i.val]!
  let z := v.val[i.val]!
  refine ⟨m.set i (row.set dest z), ?_, ?_⟩
  · unfold prover.guard_matrix_cell
    rw [index_bang m i (by simpa [Array.length_eq] using hi), bind_ok,
      index_bang v i (by simpa [Array.length_eq] using hi), bind_ok,
      array_update row dest z (by simpa [Array.length_eq] using ha), bind_ok,
      array_update m i (row.set dest z) (by simpa [Array.length_eq] using hi)]
  · intro r c
    unfold cell
    by_cases hr : r = i.val
    · subst r
      rw [set_at m i (row.set dest z) (by simpa [Array.length_eq] using hi)]
      by_cases hc : c = dest.val
      · subst c
        rw [set_at row dest z (by simpa [Array.length_eq] using ha)]
        simp only [and_self, ite_true]
        rfl
      · rw [set_ne row dest c z hc]
        simp only [hc, and_false, ite_false]
        rfl
    · rw [set_ne m i r (row.set dest z) hr]
      simp only [hr, false_and, ite_false]

/-- Exact four-limb write, retaining all other coordinates. No field premise. -/
theorem write_limbs (word64 : PlatformWord64) (v : Column) (dest : Usize) (q : K)
    (ha : dest.val + 3 < 112) :
    ∃ out, prover.guard_write_limbs v dest q = ok out ∧ ∀ r,
      out.val[r]! = if r = dest.val then q.c0.a
        else if r = dest.val + 1 then q.c0.b
        else if r = dest.val + 2 then q.c1.a
        else if r = dest.val + 3 then q.c1.b else v.val[r]! := by
  let i1 := Usize.wrapping_add dest 1#usize
  let i2 := Usize.wrapping_add dest 2#usize
  let i3 := Usize.wrapping_add dest 3#usize
  have h1 : i1.val = dest.val + 1 := by
    simpa [i1] using add_val word64 dest 1#usize (by scalar_tac)
  have h2 : i2.val = dest.val + 2 := by
    simpa [i2] using add_val word64 dest 2#usize (by scalar_tac)
  have h3 : i3.val = dest.val + 3 := by
    simpa [i3] using add_val word64 dest 3#usize (by scalar_tac)
  let a := v.set dest q.c0.a
  let b := a.set i1 q.c0.b
  let c := b.set i2 q.c1.a
  refine ⟨c.set i3 q.c1.b, ?_, ?_⟩
  · unfold prover.guard_write_limbs
    rw [array_update v dest q.c0.a (by simp [Array.length_eq]; omega), bind_ok]
    simp only [lift, bind_ok]
    rw [array_update a i1 q.c0.b (by simp [Array.length_eq, h1]; omega), bind_ok,
      array_update b i2 q.c1.a (by simp [Array.length_eq, h2]; omega), bind_ok,
      array_update c i3 q.c1.b (by simp [Array.length_eq, h3]; omega)]
  · intro r
    by_cases h0 : r = dest.val
    · subst r
      rw [set_ne c i3 _ _ (by omega), set_ne b i2 _ _ (by omega),
        set_ne a i1 _ _ (by omega), set_at v dest _ (by simp [Array.length_eq]; omega)]
      simp
    · by_cases hr1 : r = i1.val
      · subst r
        rw [set_ne c i3 _ _ (by omega), set_ne b i2 _ _ (by omega),
          set_at a i1 _ (by simp [Array.length_eq, h1]; omega)]
        simp [h1, h0]
      · by_cases hr2 : r = i2.val
        · subst r
          rw [set_ne c i3 _ _ (by omega), set_at b i2 _ (by simp [Array.length_eq, h2]; omega)]
          simp [h2, h0, hr1, h1] at *
        · by_cases hr3 : r = i3.val
          · subst r
            rw [set_at c i3 _ (by simp [Array.length_eq, h3]; omega)]
            simp [h3, h0, hr1, hr2, h1, h2] at *
          · rw [set_ne c i3 _ _ hr3, set_ne b i2 _ _ hr2,
              set_ne a i1 _ _ hr1, set_ne v dest _ _ h0]
            simp only [h0, ite_false, ← h1, ← h2, ← h3, hr1, hr2, hr3]

#print axioms index_bang
#print axioms set_at
#print axioms set_ne
#print axioms matrix_cell
#print axioms write_limbs
#print axioms prover.guard_matrix_cell
#print axioms prover.guard_write_limbs
end PVSim.SourceGuard
