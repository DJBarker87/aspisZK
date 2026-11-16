import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 40; each tactic goal is a single bounded mask bit. -/
theorem table_at_40 (s : Fin 16) :
    inactiveAt 40 s = (masks (group 40)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_40

/-- High position 41; each tactic goal is a single bounded mask bit. -/
theorem table_at_41 (s : Fin 16) :
    inactiveAt 41 s = (masks (group 41)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_41

/-- High position 42; each tactic goal is a single bounded mask bit. -/
theorem table_at_42 (s : Fin 16) :
    inactiveAt 42 s = (masks (group 42)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_42

/-- High position 43; each tactic goal is a single bounded mask bit. -/
theorem table_at_43 (s : Fin 16) :
    inactiveAt 43 s = (masks (group 43)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_43

/-- High position 44; each tactic goal is a single bounded mask bit. -/
theorem table_at_44 (s : Fin 16) :
    inactiveAt 44 s = (masks (group 44)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_44

/-- High position 45; each tactic goal is a single bounded mask bit. -/
theorem table_at_45 (s : Fin 16) :
    inactiveAt 45 s = (masks (group 45)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_45

/-- High position 46; each tactic goal is a single bounded mask bit. -/
theorem table_at_46 (s : Fin 16) :
    inactiveAt 46 s = (masks (group 46)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_46

/-- High position 47; each tactic goal is a single bounded mask bit. -/
theorem table_at_47 (s : Fin 16) :
    inactiveAt 47 s = (masks (group 47)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_47
end AspisWeightsInactive
