import GSConcreteInterpolation
import GSConcreteReceivedWordInputs

set_option autoImplicit false
namespace AspisRRFastDec

open CompPoly CompPoly.GuruswamiSudan
open AspisR1.RRConcreteState AspisR1.GSRawStateCoefficientBridge
open AspisR1.GSConcreteInterpolation
open AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.GSConcreteReceivedWordPoints
open AspisWide.GSConcreteReceivedWordInputs
open AspisWide.GSWideExactAgreementInputs

section Interface

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

/-- Contract for an arbitrary initial-round Guruswami-Sudan interpolation backend:
on any input array of size 1048576 with distinct x-coordinates, it returns `some Q`
satisfying `ValidInterpolationWitness points initialParams Q`. -/
def InterpOK (interp : Array (K × K) → Option (CBivariate K)) : Prop :=
  ∀ (points : Array (K × K)),
    points.size = 1048576 →
    DistinctXCoordinates points →
    ∃ Q, interp points = some Q ∧ ValidInterpolationWitness points initialParams Q

theorem interp_spec
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (points : Array (K × K)) (hs : points.size = 1048576)
    (hdist : DistinctXCoordinates points)
    (Q : CBivariate K) (hrun : interp points = some Q) :
    ValidInterpolationWitness points initialParams Q := by
  obtain ⟨R, hR, hw⟩ := hok points hs hdist
  have he : Q = R := Option.some.inj (hrun.symm.trans hR)
  subst R
  exact hw

theorem interp_state_contract
    (interp : Array (K × K) → Option (CBivariate K)) (hok : InterpOK interp)
    (points : Array (K × K)) (hs : points.size = 1048576)
    (hdist : DistinctXCoordinates points)
    (Q : CBivariate K) (hrun : interp points = some Q) :
    model (initialState Q) = CBivariate.toPoly Q ∧
    (∀ i ≤ (initialState Q).maxX,
      (RRVectorRowPolynomialBridge.inputPolynomial (initialState Q).rows i).natDegree ≤ 112) ∧
    model (initialState Q) ≠ 0 := by
  have hw := interp_spec interp hok points hs hdist Q hrun
  have hd := hw.2.1
  change Q.natWeightedDegree 1 1024 ≤ 114689 at hd
  have hc := gsState_contract Q 114689 112 1024 hd (by norm_num)
  dsimp only [initialState, gsState]
  dsimp only [gsState] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2 hw.1⟩

end Interface

section ReceivedWordDistinct

theorem initialPoints_distinct (received : InitialWord WideExact) :
    DistinctXCoordinates (initialPoints received) := by
  rw [initialPoints_eq_normalized received]
  exact initial_points_distinct received

theorem fromWords_initialPoints_distinct {finalCount : Nat}
    (W : Fin 29 → InitialWord WideExact)
    (V : Fin finalCount → FinalWord WideExact) (i : Fin 29) :
    DistinctXCoordinates ((fromWords W V).initialPoints i) := by
  rw [initialPoints_normalized W V i]
  exact initial_points_distinct (W i)

end ReceivedWordDistinct

#check @InterpOK
#check @interp_spec
#check @interp_state_contract
#check @initialPoints_distinct
#check @fromWords_initialPoints_distinct

#print axioms InterpOK
#print axioms interp_spec
#print axioms interp_state_contract
#print axioms initialPoints_distinct
#print axioms fromWords_initialPoints_distinct

end AspisRRFastDec
