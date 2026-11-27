import AspisFinalEquality
import AspisWeightsEqualityTableInputs

set_option autoImplicit false
namespace AspisRefine

/-- Discharge the exact equality-table interface with the emitted constructor refinement. -/
theorem geomFact_equalityTables : GeomFact_equalityTables :=
  fun r hr => final_equality_tables_refines r hr

#print axioms geomFact_equalityTables
end AspisRefine
