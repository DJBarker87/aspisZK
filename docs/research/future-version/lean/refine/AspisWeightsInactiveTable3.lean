import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 24; each tactic goal is a single bounded mask bit. -/
theorem table_at_24 (s : Fin 16) :
    inactiveAt 24 s = (masks (group 24)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_24

/-- High position 25; each tactic goal is a single bounded mask bit. -/
theorem table_at_25 (s : Fin 16) :
    inactiveAt 25 s = (masks (group 25)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_25

/-- High position 26; each tactic goal is a single bounded mask bit. -/
theorem table_at_26 (s : Fin 16) :
    inactiveAt 26 s = (masks (group 26)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_26

/-- High position 27; each tactic goal is a single bounded mask bit. -/
theorem table_at_27 (s : Fin 16) :
    inactiveAt 27 s = (masks (group 27)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_27

/-- High position 28; each tactic goal is a single bounded mask bit. -/
theorem table_at_28 (s : Fin 16) :
    inactiveAt 28 s = (masks (group 28)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_28

/-- High position 29; each tactic goal is a single bounded mask bit. -/
theorem table_at_29 (s : Fin 16) :
    inactiveAt 29 s = (masks (group 29)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_29

/-- High position 30; each tactic goal is a single bounded mask bit. -/
theorem table_at_30 (s : Fin 16) :
    inactiveAt 30 s = (masks (group 30)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_30

/-- High position 31; each tactic goal is a single bounded mask bit. -/
theorem table_at_31 (s : Fin 16) :
    inactiveAt 31 s = (masks (group 31)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_31
end AspisWeightsInactive
