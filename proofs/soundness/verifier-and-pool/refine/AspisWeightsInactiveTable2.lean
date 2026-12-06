import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 16; each tactic goal is a single bounded mask bit. -/
theorem table_at_16 (s : Fin 16) :
    inactiveAt 16 s = (masks (group 16)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_16

/-- High position 17; each tactic goal is a single bounded mask bit. -/
theorem table_at_17 (s : Fin 16) :
    inactiveAt 17 s = (masks (group 17)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_17

/-- High position 18; each tactic goal is a single bounded mask bit. -/
theorem table_at_18 (s : Fin 16) :
    inactiveAt 18 s = (masks (group 18)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_18

/-- High position 19; each tactic goal is a single bounded mask bit. -/
theorem table_at_19 (s : Fin 16) :
    inactiveAt 19 s = (masks (group 19)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_19

/-- High position 20; each tactic goal is a single bounded mask bit. -/
theorem table_at_20 (s : Fin 16) :
    inactiveAt 20 s = (masks (group 20)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_20

/-- High position 21; each tactic goal is a single bounded mask bit. -/
theorem table_at_21 (s : Fin 16) :
    inactiveAt 21 s = (masks (group 21)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_21

/-- High position 22; each tactic goal is a single bounded mask bit. -/
theorem table_at_22 (s : Fin 16) :
    inactiveAt 22 s = (masks (group 22)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_22

/-- High position 23; each tactic goal is a single bounded mask bit. -/
theorem table_at_23 (s : Fin 16) :
    inactiveAt 23 s = (masks (group 23)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_23
end AspisWeightsInactive
