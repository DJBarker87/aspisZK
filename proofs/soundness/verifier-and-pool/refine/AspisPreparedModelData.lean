import AspisPreparedValues
import AspisRelationRound
import AspisPolynomialInstances
import AspisOneTxDecision

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Preserve the exact model instance parameters, rather than resynthesizing them. -/
abbrev ModelData : Type := (fun {α : Type} (_ : α → Prop) => α) AspisOneTx.Boundaries

/-- An adapter into the unchanged model. Unrelated relation, word, and functional
fields remain supplied by the caller; no Good/AcceptedPairing fact is inserted. -/
def matchingDataPoly (base : ModelData)
    {H : Type} (sem : r1_semantic.Verified H) (v : verifier.View)
    (ys : Fin 29 → WideExact) (s : PreparedSamples) (p0 p1 : @Polynomial WideExact wideFieldSemiring) :
    ModelData := {
  base with
  Y := fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l
  c0 := absE v.inactive
  gamma := absE s.gamma
  kappa := absE s.kappa
  alpha0 := absE s.alpha0
  alpha1 := absE s.alpha1
  p0 := p0
  p1 := p1 }

def matchingData (base : ModelData) {H : Type} (sem : r1_semantic.Verified H)
    (v : verifier.View) (ys : Fin 29 → WideExact) (s : PreparedSamples)
    (c0 c1 : Fin 7 → WideExact) : ModelData :=
  matchingDataPoly base sem v ys s (AspisR1.OpeningPolynomialView.polynomial c0)
    (AspisR1.OpeningPolynomialView.polynomial c1)

/-- Instance transport is checked on arbitrary polynomials, before the concrete
opening-coefficient expressions are supplied. -/
theorem matching_data_poly_boundaries (base : ModelData) {H : Type}
    (sem : r1_semantic.Verified H) (v : verifier.View) (ys : Fin 29 → WideExact)
    (s : PreparedSamples) (p0 p1 : @Polynomial WideExact wideFieldSemiring) :
    AspisOneTx.Boundaries (matchingDataPoly base sem v ys s p0 p1) ↔
      RelationBoundaries (AspisR1.TwoRoundComparison.boundary p0)
        (AspisR1.TwoRoundComparison.boundary p1)
        (@Polynomial.eval WideExact wideFieldSemiring (absE s.alpha0) p0)
        (AspisR1.JointFunctionalBinding.claimedValue
          (fun j l => claimY sem ys (Usize.ofNat j.val (by scalar_tac)) l)
          (absE v.inactive) (absE s.gamma) (absE s.kappa)) := by
  unfold AspisOneTx.Boundaries RelationBoundaries
  simp only [matchingDataPoly]

/-- The value observation in prepared_new_refines is exactly the existing model
field tuple and claimedValue, with rho retained separately. -/
theorem prepared_model_value_fields (base : ModelData) {H : Type}
    (sem : r1_semantic.Verified H) (v : verifier.View) (ys : Fin 29 → WideExact)
    (s : PreparedSamples) (c0 c1 : Fin 7 → WideExact) :
    preparedModelValue sem v ys s =
      ((matchingData base sem v ys s c0 c1).gamma,
       (matchingData base sem v ys s c0 c1).kappa,
       (matchingData base sem v ys s c0 c1).alpha0,
       (matchingData base sem v ys s c0 c1).alpha1,absQM31 s.rho,
       AspisR1.JointFunctionalBinding.claimedValue
         (matchingData base sem v ys s c0 c1).Y (matchingData base sem v ys s c0 c1).c0
         (matchingData base sem v ys s c0 c1).gamma (matchingData base sem v ys s c0 c1).kappa) := by
  rfl


#print axioms matching_data_poly_boundaries
#print axioms prepared_model_value_fields
end
end AspisRefine.Relation
