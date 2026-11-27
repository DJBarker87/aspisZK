import R1OpeningPolynomialView
import AspisOneTxDecision

namespace AspisRefine.Relation
open AspisWideTower AspisV8R15.ExactTowerBase

abbrev wideDirectSemiring : Semiring WideExact :=
  (QuadraticAlgebra.instCommSemiring (R := QM31Exact) (a := wideU) (b := 0)).toSemiring

/-- The field-projected semiring used inside the unchanged generic Data model. -/
abbrev wideFieldSemiring : Semiring WideExact :=
  (QuadraticAlgebra.instField (K := QM31Exact) (a := wideU) (b := 0)).toSemifield.toCommSemiring.toSemiring

/-- Closed dictionary equality, checked before any polynomial expression. -/
theorem wide_semiring_instances : wideFieldSemiring = wideDirectSemiring := by
  rfl

/-- Resolve the tower's semiring-instance diamond on an arbitrary symbolic
polynomial, before instantiating the concrete seven-coefficient expression. -/
theorem polynomial_eval_field_agrees (p : @Polynomial WideExact wideDirectSemiring) (x : WideExact) :
    @Polynomial.eval WideExact wideFieldSemiring x p = @Polynomial.eval WideExact wideDirectSemiring x p := by
  rfl

abbrev BoundaryData : Type := (fun {α : Type} (_ : α → Prop) => α) AspisOneTx.Boundaries

/-- Normalize the model's evaluation instance while its data are still symbolic.
This leaves Boundaries itself and every mathematical equation unchanged. -/
theorem boundaries_direct_eval (data : BoundaryData) :
    AspisOneTx.Boundaries data ↔
      (AspisR1.TwoRoundComparison.boundary data.p1 =
        AspisR1.RoundPairing.quarter *
          @Polynomial.eval WideExact wideDirectSemiring data.alpha0 data.p0 ∧
       AspisR1.TwoRoundComparison.boundary data.p0 =
        AspisR1.RoundPairing.quarter * AspisR1.JointFunctionalBinding.claimedValue
          data.Y data.c0 data.gamma data.kappa) := by
  unfold AspisOneTx.Boundaries
  have he := polynomial_eval_field_agrees data.p0 data.alpha0
  have hprop := congrArg (fun z : WideExact =>
    AspisR1.TwoRoundComparison.boundary data.p1 = AspisR1.RoundPairing.quarter * z) he
  exact and_congr (Iff.of_eq hprop) Iff.rfl

#print axioms wide_semiring_instances
#print axioms polynomial_eval_field_agrees
#print axioms boundaries_direct_eval
end AspisRefine.Relation
