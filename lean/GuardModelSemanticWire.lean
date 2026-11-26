import GuardModelSemanticPolynomial
import GuardBridgeEarlyMGBalancedTable2

/-! G2 packing and wire dictionary for the full M/G semantic vector.
No supplied source coefficient or chart equation is used. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 Polynomial PTOP.EarlyRows
open PTOP.GuardBridgeEarlyMGRound PTOP.GuardBridgeEarlyFlatten3
open PTOP.GuardBridgeEarlyChartCore2 PTOP.GuardBridgeEarlyMGTable
open PTOP.GuardBridgeEarlyMGBalancedTable2 PTOP.GuardBridgeEarlyWeightTable

 def semanticRoundPoly {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (i : Fin 10) : Polynomial QM31 :=
  roundPolynomial (semanticPrefix c row.val i.val*semanticTower lane)
    (semanticLinear c lane row.val i.val) (semanticWeight lane i.val)
    (if lane=27 then 1 else 0) (exponent lane) (physicalRow row i)

 def semanticWire {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (i : Fin 10) : Wire QM31 := coeffWire (semanticRoundPoly c lane row i)

 theorem pack_round_coeff {F : Type*} [Field F] (initial : F)
    (p : Fin 10 → Polynomial F) (i : Fin 10) (k : Fin 27) :
    pack (initial,fun r => tail (coeffWire (p r))) (roundIndex i k)=(p i).coeff (k.val+1) := by
  rw [pack_round]
  by_cases h : k.val=0
  · simp [h,tail,coeffWire]
  · rw [dif_neg h]
    change (p i).coeff (k.val-1+2)=(p i).coeff (k.val+1)
    congr 1
    omega

 theorem semantics_pack_wire {Ch : Type} (c : Public Ch) (lane : Nat)
    (row : Fin 1024) (AddedLaneNonD : lane≠28) :
    semantics c lane row.val =
      pack (semantics c lane row.val 0,fun i => tail (semanticWire c lane row i)) := by
  funext j
  by_cases h : j.val=0
  · have hj : j=0 := Fin.ext h
    subst j
    simp [pack]
  · let i := roundOf j h
    let k := coeffOf j
    have hj : roundIndex i k=j := by
      apply Fin.ext
      exact slot_decompose j h
    rw [←hj]
    exact (semantic_round_polynomial c lane row i k AddedLaneNonD).trans
      (pack_round_coeff _ (semanticRoundPoly c lane row) i k).symm

 theorem semanticWire_m {Ch : Type} (c : Public Ch) (j : Fin 10)
    (row : Fin 1024) (i : Fin 10) :
    semanticWire c (16+j.val) row i =
      tableWire (sourceScalar 0) (mTower tower j) 0 (mExponent j) (physicalRow row) 1 c.alpha i := by
  unfold semanticWire semanticRoundPoly tableWire
  rw [semanticPrefix_rowWeight,semanticLinear_split,semantic_tower_m,semantic_exponent_m]
  have h : 16+j.val≠27 := by omega
  simp [semanticWeight,sourceScalar,h]

 theorem semanticWire_g {Ch : Type} (c : Public Ch) (row : Fin 1024) (i : Fin 10) :
    semanticWire c 27 row i =
      tableWire (sourceScalar 16) 1 1 26 (physicalRow row) 1 c.alpha i := by
  unfold semanticWire semanticRoundPoly tableWire
  rw [semanticPrefix_rowWeight,semanticLinear_split]
  simp [semanticTower,exponent,semanticWeight,sourceScalar]

#print axioms pack_round_coeff
#print axioms semantics_pack_wire
#print axioms semanticWire_m
#print axioms semanticWire_g
end PTOP.GuardModel
