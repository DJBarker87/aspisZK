import AspisWeightsRowComponents

/-! Intermediate MODEL relation-weight MLE for the existing selected rows.
Semantic columns/Libra blocks are contracts for the source optimisations. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators
namespace AspisWeightsModel
open AspisWeightsComponents AspisWeightsFactors AspisWeightsSelected
open AspisR1.SelectedOpeningFunctionals AspisR1.RoundPairing AspisFuture.StageD
open AspisCircleGroupOrder
variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod P) E]

theorem selected_two_ne_zero : (2 : E) ≠ 0 := by
  have hbase : (2 : ZMod P) ≠ 0 := by
    intro hz
    have hdiv : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2) (by norm_num [P] : 2 < P)) hdiv
  intro h
  apply hbase
  apply (algebraMap (ZMod P) E).injective
  simpa only [map_ofNat, map_zero] using h

local instance : NeZero (2 : E) := ⟨selected_two_ne_zero⟩

/-- Semantic parts in the source's inactive/point/Libra/circle kind order. -/
def mleParts (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (a0 a1 r0 r1 r2 r3 r4 r5 : E) : Fin 7 → E :=
  let r := [r0, r1, r2, r3, r4, r5]
  let p := AspisR1.SemanticTransport.points (alpha cs)
  ![inactiveTensor a0 a1 (columns r (rows cs z 0)),
    pointMle (RingHom.id E) a0 a1 (p 0) r0 r1 r2 r3 r4 r5,
    pointMle (RingHom.id E) a0 a1 (p 1) r0 r1 r2 r3 r4 r5,
    pointMle (RingHom.id E) a0 a1 (p 2) r0 r1 r2 r3 r4 r5,
    libraAt r (alpha cs) a0 a1,
    circleMle (RingHom.id E) a0 a1 (z 0).val.1 (z 0).val.2 r0 r1 r2 r3 r4 r5,
    circleMle (RingHom.id E) a0 a1 (z 1).val.1 (z 1).val.2 r0 r1 r2 r3 r4 r5]

/-- The factored semantic intermediate; constructor optimisations remain to prove. -/
def relWMle (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (kappa a0 a1 r0 r1 r2 r3 r4 r5 : E) : E :=
  ∑ h : Fin 7, kappa ^ h.val * mleParts cs z a0 a1 r0 r1 r2 r3 r4 r5 h

theorem selected_rowPart_eq_part (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (a0 a1 r0 r1 r2 r3 r4 r5 : E) (h : Fin 7) :
    rowPart (RingHom.id E) [r0, r1, r2, r3, r4, r5] a0 a1 (rows cs z h) =
      mleParts cs z a0 a1 r0 r1 r2 r3 r4 r5 h := by
  fin_cases h
  · exact rowPart_eq_inactiveTensor _ _ _ _
  · change rowPart _ _ _ _ (AspisR1.tensorPoint
      (AspisR1.SemanticTransport.points (alpha cs) 0)) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_point_eq_pointMle _ _ _ _ _ _ _ _ _ _
  · change rowPart _ _ _ _ (AspisR1.tensorPoint
      (AspisR1.SemanticTransport.points (alpha cs) 1)) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_point_eq_pointMle _ _ _ _ _ _ _ _ _ _
  · change rowPart _ _ _ _ (AspisR1.tensorPoint
      (AspisR1.SemanticTransport.points (alpha cs) 2)) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_point_eq_pointMle _ _ _ _ _ _ _ _ _ _
  · change rowPart _ _ _ _ (R0P.SemSource.libraWeight (alpha cs)) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_libra_eq_libraAt _ (by rfl) _ _ _
  · change rowPart _ _ _ _ (fun j : Fin 1024 =>
      AspisR1.SelectedCircleWeightModel.circleWeight (z 0).val.1 (z 0).val.2 j.val) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_circle_eq_circleMle _ _ _ _ _ _ _ _ _ _ _
  · change rowPart _ _ _ _ (fun j : Fin 1024 =>
      AspisR1.SelectedCircleWeightModel.circleWeight (z 1).val.1 (z 1).val.2 j.val) = _
    rw [← fold_row_eq_rowPart _ (by rfl)]
    exact fold_circle_eq_circleMle _ _ _ _ _ _ _ _ _ _ _

/-- The unchanged functional model, instantiated with its existing selected
rows, equals the intermediate component contract. -/
theorem fold_selected_eq_relWMle (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (kappa a0 a1 r0 r1 r2 r3 r4 r5 : E) :
    foldAll (RingHom.id E) [r0, r1, r2, r3, r4, r5]
      (AspisAcceptance.natVec (dualFold (n := 64) a1 (dualFold (n := 256) a0
        (AspisR1.FunctionalWeights.weights (functionals cs z) (rawBase cs z) kappa)))) 0 =
      relWMle cs z kappa a0 a1 r0 r1 r2 r3 r4 r5 := by
  rw [fold_selected_eq_parts _ (by rfl)]
  unfold relWMle
  apply Finset.sum_congr rfl
  intro h _
  rw [selected_rowPart_eq_part]

/-- Direct relW interface on the existing RawOpening selected-row instance. -/
theorem relW_selected_eq_relWMle (d : AspisR1.MatchingSupport.Data E)
    (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (r0 r1 r2 r3 r4 r5 : E) :
    foldAll (RingHom.id E) [r0, r1, r2, r3, r4, r5]
      (AspisAcceptance.natVec (AspisAcceptance.relW
        (AspisR1.RawOpening.withRows (RingHom.id E) (rows cs z) d))) 0 =
      relWMle cs z d.kappa d.alpha0 d.alpha1 r0 r1 r2 r3 r4 r5 :=
  fold_selected_eq_relWMle cs z d.kappa d.alpha0 d.alpha1 r0 r1 r2 r3 r4 r5

#print axioms selected_rowPart_eq_part
#print axioms selected_two_ne_zero
#print axioms fold_selected_eq_relWMle
#print axioms relW_selected_eq_relWMle
end AspisWeightsModel
