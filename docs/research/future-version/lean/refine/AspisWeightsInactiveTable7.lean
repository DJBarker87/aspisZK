import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 56; each tactic goal is a single bounded mask bit. -/
theorem table_at_56 (s : Fin 16) :
    inactiveAt 56 s = (masks (group 56)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_56

/-- High position 57; each tactic goal is a single bounded mask bit. -/
theorem table_at_57 (s : Fin 16) :
    inactiveAt 57 s = (masks (group 57)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_57

/-- High position 58; each tactic goal is a single bounded mask bit. -/
theorem table_at_58 (s : Fin 16) :
    inactiveAt 58 s = (masks (group 58)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_58

/-- High position 59; each tactic goal is a single bounded mask bit. -/
theorem table_at_59 (s : Fin 16) :
    inactiveAt 59 s = (masks (group 59)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_59

/-- High position 60; each tactic goal is a single bounded mask bit. -/
theorem table_at_60 (s : Fin 16) :
    inactiveAt 60 s = (masks (group 60)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_60

/-- High position 61; each tactic goal is a single bounded mask bit. -/
theorem table_at_61 (s : Fin 16) :
    inactiveAt 61 s = (masks (group 61)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_61

/-- High position 62; each tactic goal is a single bounded mask bit. -/
theorem table_at_62 (s : Fin 16) :
    inactiveAt 62 s = (masks (group 62)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_62

/-- High position 63; each tactic goal is a single bounded mask bit. -/
theorem table_at_63 (s : Fin 16) :
    inactiveAt 63 s = (masks (group 63)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_63
end AspisWeightsInactive
