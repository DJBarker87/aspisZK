import GuardModelSemanticInputs
import GuardBridgeEarlyFlatten3

/-! G2 exact initial/round polynomial interpretation of the authored M/G
semantic cells. All row values and challenges remain symbolic. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 Polynomial
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyFlatten3
open PTOP.GuardBridgeEarlySuffix2 PTOP.GuardBridgeEarlySplit

 theorem semantic_initial_weight {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (AddedLaneNonD : lane≠28) :
    semantics c lane row.val 0 =
      weightPower (fun i : Fin 10 => semanticWeight lane i.val)
        (semanticTower lane) (if lane=27 then 1 else 0) (exponent lane)
        (booleanPoint (physicalRow row)) := by
  change (if lane=28 then _ else _) = _
  rw [if_neg AddedLaneNonD]
  change ((∑ j : Fin 10, if bit row.val j.val then semanticWeight lane j.val else 0)^exponent lane+
    if lane=27 then 1 else 0)*semanticTower lane = _
  rw [semantic_boolean_linear]
  exact mul_comm _ _

 theorem semantic_round_polynomial {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (i : Fin 10) (k : Fin 27) (AddedLaneNonD : lane≠28) :
    semantics c lane row.val (roundIndex i k) =
      (roundPolynomial (semanticPrefix c row.val i.val*semanticTower lane)
        (semanticLinear c lane row.val i.val) (semanticWeight lane i.val)
        (if lane=27 then 1 else 0) (exponent lane) (physicalRow row i)).coeff (k.val+1) := by
  have h0 : (roundIndex i k).val≠0 := by simp only [roundIndex]; omega
  have hr : ((roundIndex i k).val-1)/27=i.val := by simp only [roundIndex]; omega
  have hk : ((roundIndex i k).val-1)%27=k.val := by simp only [roundIndex]; omega
  simp only [semantics,if_neg AddedLaneNonD,if_neg h0,hr,hk]
  rw [roundPolynomial_coeff,
    ←fixed_polyCoefficient c lane row.val i.val (k.val+1),
    ←fixed_polyCoefficient c lane row.val i.val k.val]
  have hb : physicalRow row i=bit row.val i.val := rfl
  rw [hb]
  cases h : bit row.val i.val <;> simp [h,sub_eq_add_neg]

#print axioms semantic_initial_weight
#print axioms semantic_round_polynomial
end PTOP.GuardModel
