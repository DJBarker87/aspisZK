import LateRowsPivot

/-! The pivot specification's inactive functional is exactly a membership
indicator on unit columns, when the pivot is excluded from the independent set. -/
noncomputable section
namespace PTOP.GuardModel
attribute [local instance] Classical.propDecidable Classical.decEq

theorem inactive_unit_indicator {F : Type*} [Field F] {n : Nat}
    (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hp : pivot ∉ inactive) (row : Fin n → Bool) :
    PTOP.LateRowsPivot.inactiveLAt pivot inactive (Pi.single row (1 : F)) =
      if row ∈ insert pivot inactive then 1 else 0 := by
  by_cases hr : row = pivot
  · subst row
    simp [PTOP.LateRowsPivot.inactiveLAt,hp,Pi.single_apply]
  · by_cases hi : row ∈ inactive <;>
      simp [PTOP.LateRowsPivot.inactiveLAt,hr,hi,Pi.single_apply,eq_comm]

theorem smallest_inactive_indicator :
    PTOP.LateRowsPivot.inactiveLAt (fun _ : Fin 1 => false) ∅
      (Pi.single (fun _ : Fin 1 => false) (1 : ZMod 3)) = 1 := by
  simpa using inactive_unit_indicator (F:=ZMod 3) (fun _ : Fin 1 => false) ∅
    (by simp) (fun _ => false)

#print axioms inactive_unit_indicator
#print axioms smallest_inactive_indicator
end PTOP.GuardModel
