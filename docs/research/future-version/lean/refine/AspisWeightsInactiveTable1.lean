import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 8; each tactic goal is a single bounded mask bit. -/
theorem table_at_8 (s : Fin 16) :
    inactiveAt 8 s = (masks (group 8)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_8

/-- High position 9; each tactic goal is a single bounded mask bit. -/
theorem table_at_9 (s : Fin 16) :
    inactiveAt 9 s = (masks (group 9)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_9

/-- High position 10; each tactic goal is a single bounded mask bit. -/
theorem table_at_10 (s : Fin 16) :
    inactiveAt 10 s = (masks (group 10)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_10

/-- High position 11; each tactic goal is a single bounded mask bit. -/
theorem table_at_11 (s : Fin 16) :
    inactiveAt 11 s = (masks (group 11)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_11

/-- High position 12; each tactic goal is a single bounded mask bit. -/
theorem table_at_12 (s : Fin 16) :
    inactiveAt 12 s = (masks (group 12)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_12

/-- High position 13; each tactic goal is a single bounded mask bit. -/
theorem table_at_13 (s : Fin 16) :
    inactiveAt 13 s = (masks (group 13)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_13

/-- High position 14; each tactic goal is a single bounded mask bit. -/
theorem table_at_14 (s : Fin 16) :
    inactiveAt 14 s = (masks (group 14)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_14

/-- High position 15; each tactic goal is a single bounded mask bit. -/
theorem table_at_15 (s : Fin 16) :
    inactiveAt 15 s = (masks (group 15)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_15
end AspisWeightsInactive
