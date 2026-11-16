import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 48; each tactic goal is a single bounded mask bit. -/
theorem table_at_48 (s : Fin 16) :
    inactiveAt 48 s = (masks (group 48)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_48

/-- High position 49; each tactic goal is a single bounded mask bit. -/
theorem table_at_49 (s : Fin 16) :
    inactiveAt 49 s = (masks (group 49)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_49

/-- High position 50; each tactic goal is a single bounded mask bit. -/
theorem table_at_50 (s : Fin 16) :
    inactiveAt 50 s = (masks (group 50)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_50

/-- High position 51; each tactic goal is a single bounded mask bit. -/
theorem table_at_51 (s : Fin 16) :
    inactiveAt 51 s = (masks (group 51)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_51

/-- High position 52; each tactic goal is a single bounded mask bit. -/
theorem table_at_52 (s : Fin 16) :
    inactiveAt 52 s = (masks (group 52)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_52

/-- High position 53; each tactic goal is a single bounded mask bit. -/
theorem table_at_53 (s : Fin 16) :
    inactiveAt 53 s = (masks (group 53)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_53

/-- High position 54; each tactic goal is a single bounded mask bit. -/
theorem table_at_54 (s : Fin 16) :
    inactiveAt 54 s = (masks (group 54)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_54

/-- High position 55; each tactic goal is a single bounded mask bit. -/
theorem table_at_55 (s : Fin 16) :
    inactiveAt 55 s = (masks (group 55)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_55
end AspisWeightsInactive
