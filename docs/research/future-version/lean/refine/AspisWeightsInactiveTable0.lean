import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 0; each tactic goal is a single bounded mask bit. -/
theorem table_at_0 (s : Fin 16) :
    inactiveAt 0 s = (masks (group 0)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_0

/-- High position 1; each tactic goal is a single bounded mask bit. -/
theorem table_at_1 (s : Fin 16) :
    inactiveAt 1 s = (masks (group 1)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_1

/-- High position 2; each tactic goal is a single bounded mask bit. -/
theorem table_at_2 (s : Fin 16) :
    inactiveAt 2 s = (masks (group 2)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_2

/-- High position 3; each tactic goal is a single bounded mask bit. -/
theorem table_at_3 (s : Fin 16) :
    inactiveAt 3 s = (masks (group 3)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_3

/-- High position 4; each tactic goal is a single bounded mask bit. -/
theorem table_at_4 (s : Fin 16) :
    inactiveAt 4 s = (masks (group 4)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_4

/-- High position 5; each tactic goal is a single bounded mask bit. -/
theorem table_at_5 (s : Fin 16) :
    inactiveAt 5 s = (masks (group 5)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_5

/-- High position 6; each tactic goal is a single bounded mask bit. -/
theorem table_at_6 (s : Fin 16) :
    inactiveAt 6 s = (masks (group 6)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_6

/-- High position 7; each tactic goal is a single bounded mask bit. -/
theorem table_at_7 (s : Fin 16) :
    inactiveAt 7 s = (masks (group 7)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_7
end AspisWeightsInactive
