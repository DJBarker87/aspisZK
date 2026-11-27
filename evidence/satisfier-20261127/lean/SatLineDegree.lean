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

/-- Constructed before the composition-field instance imports. Keeping this
constructor named prevents conversion from expanding the terminal expression. -/
def nativeLinePolynomial (sp : I3.DigestPublic) (columns : I3.QColumns)
    (ch : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (bc : Nat → QM31Exact) (r : Fin 10) : Polynomial QM31Exact :=
  I3.actualMaskPolynomial columns (I3.selectorLine bc r.val) +
    C (PVQM31.absQM31 eta) * I3.actualTerminalPolynomial sp columns ch (I3.selectorLine bc r.val) +
    I3.actualExtraPolynomial coefficients (I3.selectorLine bc r.val)

/-- Transport degree through polynomial equality before inspecting a concrete
polynomial. This keeps natDegree from driving kernel normalization. -/
theorem line_bound_transport {K : Type} [Semiring K] (p q : Polynomial K)
    (he : p = q) (hq : q.natDegree ≤ 27) : p.natDegree ≤ 27 :=
  Eq.mpr (congrArg (fun z : Polynomial K => z.natDegree ≤ 27) he) hq

/-- Isolated degree leaf with all native representations kept as parameters. -/
theorem native_line_bound (sp : I3.DigestPublic) (columns : I3.QColumns)
    (ch : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (bc : Nat → QM31Exact) (r : Fin 10) :
    (nativeLinePolynomial sp columns ch eta coefficients bc r).natDegree ≤ 27 :=
  line_bound_transport (nativeLinePolynomial sp columns ch eta coefficients bc r)
    (I3.actualMaskPolynomial columns (I3.selectorLine bc r.val) +
      C (PVQM31.absQM31 eta) * I3.actualTerminalPolynomial sp columns ch (I3.selectorLine bc r.val) +
      I3.actualExtraPolynomial coefficients (I3.selectorLine bc r.val)) rfl
    (I3.oracle_sum_degree sp columns ch eta coefficients bc r)

#print axioms native_line_bound
end PTOP.Satisfier
end
