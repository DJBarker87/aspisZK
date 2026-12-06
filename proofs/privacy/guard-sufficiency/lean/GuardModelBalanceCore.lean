import LateRowsPivot

/-! Sparse source balancing, before transporting the concrete raw chart.
No enumeration of Boolean rows or generated arithmetic is required. -/
noncomputable section
namespace PTOP.GuardModel
attribute [local instance] Classical.propDecidable Classical.decEq

theorem pivot_balanced_unit {F : Type*} [Field F] {n : Nat}
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hp : pivot ∉ inactive) (r : Fin n → Bool) :
    PTOP.LateRowsPivot.balancedAt pivot inactive (Pi.single r (1 : F)) =
      if r ∈ insert pivot inactive then Pi.single r 1 - Pi.single pivot 1
      else Pi.single r 1 := by
  funext s
  by_cases hs : s = pivot
  · subst s
    by_cases hr : r = pivot
    · subst r
      simp [PTOP.LateRowsPivot.balancedAt,hp,Pi.single_apply]
    · by_cases hi : r ∈ inactive <;>
        simp [PTOP.LateRowsPivot.balancedAt,hi,hr,Pi.single_apply,eq_comm]
  · by_cases hi : r ∈ insert pivot inactive <;>
      simp [PTOP.LateRowsPivot.balancedAt,hs,Ne.symm hs,hi,Pi.single_apply,eq_comm]

/-- Two physical rows over F3; the inactive set has no independent cells. -/
theorem smallest_pivot_balancing :
    PTOP.LateRowsPivot.balancedAt (fun _ : Fin 1 => false) ∅
      (Pi.single (fun _ : Fin 1 => true) (1 : ZMod 3)) =
      Pi.single (fun _ : Fin 1 => true) 1 := by
  rw [pivot_balanced_unit _ _ (by simp)]
  have hn : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) := by
    intro h
    have := congrFun h 0
    contradiction
  simp [hn]

#print axioms pivot_balanced_unit
#print axioms smallest_pivot_balancing
end PTOP.GuardModel
