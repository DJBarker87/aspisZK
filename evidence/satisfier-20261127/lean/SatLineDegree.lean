import I3OracleSumDegree

noncomputable section
namespace PTOP.Satisfier
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] m31PrimeFact cm31Rootless qm31Rootless
attribute [local irreducible] I3.actualMaskPolynomial I3.actualTerminalPolynomial I3.actualExtraPolynomial

/-- Capture the field instance before composition imports introduce another
presentation of the same tower. -/
def nativeDegreeField : Field QM31Exact := inferInstance

/-- Isolated degree leaf with all native representations kept as parameters. -/
theorem native_line_bound (sp : I3.DigestPublic) (columns : I3.QColumns)
    (ch : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (bc : Nat → QM31Exact) (r : Fin 10) :
    (I3.actualMaskPolynomial columns (I3.selectorLine bc r.val) +
      C (PVQM31.absQM31 eta) * I3.actualTerminalPolynomial sp columns ch (I3.selectorLine bc r.val) +
      I3.actualExtraPolynomial coefficients (I3.selectorLine bc r.val)).natDegree ≤ 27 :=
  I3.oracle_sum_degree sp columns ch eta coefficients bc r

#print axioms native_line_bound
end PTOP.Satisfier
end
