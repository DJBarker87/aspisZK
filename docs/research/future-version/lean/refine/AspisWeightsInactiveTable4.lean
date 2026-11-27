import AspisWeightsInactiveTableBase

set_option autoImplicit false
namespace AspisWeightsInactive

/-- High position 32; each tactic goal is a single bounded mask bit. -/
theorem table_at_32 (s : Fin 16) :
    inactiveAt 32 s = (masks (group 32)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_32

/-- High position 33; each tactic goal is a single bounded mask bit. -/
theorem table_at_33 (s : Fin 16) :
    inactiveAt 33 s = (masks (group 33)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_33

/-- High position 34; each tactic goal is a single bounded mask bit. -/
theorem table_at_34 (s : Fin 16) :
    inactiveAt 34 s = (masks (group 34)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_34

/-- High position 35; each tactic goal is a single bounded mask bit. -/
theorem table_at_35 (s : Fin 16) :
    inactiveAt 35 s = (masks (group 35)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_35

/-- High position 36; each tactic goal is a single bounded mask bit. -/
theorem table_at_36 (s : Fin 16) :
    inactiveAt 36 s = (masks (group 36)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_36

/-- High position 37; each tactic goal is a single bounded mask bit. -/
theorem table_at_37 (s : Fin 16) :
    inactiveAt 37 s = (masks (group 37)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_37

/-- High position 38; each tactic goal is a single bounded mask bit. -/
theorem table_at_38 (s : Fin 16) :
    inactiveAt 38 s = (masks (group 38)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_38

/-- High position 39; each tactic goal is a single bounded mask bit. -/
theorem table_at_39 (s : Fin 16) :
    inactiveAt 39 s = (masks (group 39)).testBit s.val := by
  fin_cases s <;> decide

#print axioms table_at_39
end AspisWeightsInactive
