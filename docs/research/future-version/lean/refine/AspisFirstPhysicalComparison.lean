import AspisFirstBatchPhysical
import AspisWideEqualityRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- The exact emitted lhs1/rhs1 test implies equality of their model values
on the canonical domain established by first_batch_physical. -/
theorem first_physical_comparison (x y : aspis_core.field.wide_exact.WideExact)
    (cx : CanonE x) (cy : CanonE y)
    (h : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact x y = Result.ok false) :
    absE x = absE y := by
  classical
  have heq := wide_equality_refines x y cx cy
  simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact,
    heq,bind_tc_eq,pure_tc_eq] using h

#print axioms first_physical_comparison
end AspisRefine
