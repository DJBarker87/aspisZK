import AspisAcceptanceAlgebra
import OraclePortStoredDecisionDraftC4

open scoped BigOperators
namespace AspisRefine
open AspisV8R15.ExactTowerBase AspisWideTower AspisR1

/-- Distinct first-fold queries can still name the same second-fold leaf. -/
def firstParentCollisionQueries (j : Fin 22) : Fin 262144 :=
  ⟨if j.val = 1 then 1 else 4*j.val,by have := j.isLt; split_ifs <;> omega⟩

theorem first_parent_collision_distinct : Function.Injective firstParentCollisionQueries := by
  intro a b h
  have hval := congrArg Fin.val h
  dsimp only [firstParentCollisionQueries] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

theorem first_parent_collision_same_parent :
    (firstParentCollisionQueries 0).val/4 = (firstParentCollisionQueries 1).val/4 := by
  decide

/-- The existing model's selection function chooses physical opening zero
for the shared second-fold parent. -/
theorem first_parent_selected_position :
    OraclePortStoredDecisionDraftC4.selectedPosition firstParentCollisionQueries 2 0 = some 0 := by
  classical
  unfold OraclePortStoredDecisionDraftC4.selectedPosition
  rw [show List.range 22 = 0 :: (List.range 21).map Nat.succ from rfl]
  simp only [List.find?_cons]
  have h : OraclePortSelectedDraft.index firstParentCollisionQueries 2 0 = 0 := by
    simp [OraclePortSelectedDraft.index,firstParentCollisionQueries]
  simp [h]

/-- A physical V table with one nonzero, unselected slot in the first opening.
The second opening, which shares that parent, instead has a zero in that slot. -/
noncomputable def firstParentPhysicalV (j : Fin 22) (s : Fin 4) : WideExact :=
  if j.val = 0 ∧ s.val = 1 then 1 else 0

theorem first_parent_physical_rhs_zero :
    (∑ j : Fin 22, firstParentPhysicalV j
      ⟨(firstParentCollisionQueries j).val%4,Nat.mod_lt _ (by decide)⟩) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  unfold firstParentPhysicalV firstParentCollisionQueries
  split_ifs <;> simp_all

/-- First-parent occurrence semantics select slot one from the first opening,
so the model sees V(query 1)=1, although the physical query-1 read is zero. -/
noncomputable def firstParentSelectedV (q : Fin 262144) : WideExact :=
  if q.val/4 = 0 ∧ q.val%4 = 1 then 1 else 0

theorem first_parent_selected_rhs_one :
    (∑ j : Fin 22, firstParentSelectedV (firstParentCollisionQueries j)) = 1 := by
  have hv (j : Fin 22) : firstParentSelectedV (firstParentCollisionQueries j) =
      if j = 1 then 1 else 0 := by
    unfold firstParentSelectedV firstParentCollisionQueries
    by_cases h : j.val = 1
    · have hj : j = 1 := Fin.ext h
      simp [h,hj]
    · have hj : j ≠ 1 := by intro e; subst j; exact h rfl
      simp [h,hj,Nat.mul_mod_right]
  simp only [hv]
  simp

/-- Exact algebraic obstruction to transporting the physical rhs through a
first-parent-selected V word without a coherence fact. This does not assert
that a full guarded Context witness or accepted Rust execution was constructed. -/
theorem first_parent_rhs_transport_false :
    ¬ ((∑ j : Fin 22, firstParentPhysicalV j
        ⟨(firstParentCollisionQueries j).val%4,Nat.mod_lt _ (by decide)⟩) =
      ∑ j : Fin 22, firstParentSelectedV (firstParentCollisionQueries j)) := by
  rw [first_parent_physical_rhs_zero,first_parent_selected_rhs_one]
  exact zero_ne_one

#print axioms first_parent_collision_distinct
#print axioms first_parent_collision_same_parent
#print axioms first_parent_selected_position
#print axioms first_parent_physical_rhs_zero
#print axioms first_parent_selected_rhs_one
#print axioms first_parent_rhs_transport_false
end AspisRefine
