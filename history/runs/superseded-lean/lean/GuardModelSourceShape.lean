import GuardModelSourceWeights
import GuardModelBaseCoordinates
import GuardModelExtraDegree
import GuardModelSourceShapeCore

/-! G1 actual canonical source shape for the explicitly source-weighted model.
No weight equation or linearSourceShape premise is retained. Nodes injectivity
is the deferred public-model geometry input. Order and first can be arbitrary:
the degree argument is valid for any linear extra-coefficient map. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows
open PTOP.GuardBridgeEarlyLinear2
open scoped BigOperators

 theorem sourceA_mask_prefixDegree (C : Columns QM31 10) :
    PrefixDegree 10 (fun x => mask sourceAWeights C x) := by
  exact mask_prefixDegree_of_units sourceAWeights
    (fun lane row => sourceA_unit_prefixDegree lane row 1) C

 theorem installed_source_oracle {Ch : Type} (c : Public Ch)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) (C : Columns QM31 10) :
    linearOracle (installAWeights c).w dc (aColumns C) =
      linearOracle sourceAWeights dc (aColumns C) := by
  apply linearOracle_aColumns_weights_congr
  intro lane h
  simp only [installAWeights,if_pos h]

 theorem installed_source_prefixDegree {Ch : Type} (c : Public Ch)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) (C : Columns QM31 10) :
    PrefixDegree 10 (linearOracle (installAWeights c).w dc (aColumns C)) := by
  rw [installed_source_oracle]
  exact prefixDegree_add _ _ (sourceA_mask_prefixDegree (aColumns C))
    (prefixDegree_extra dc (aColumns C 28) 8 9)

 def installed_linearSourceShape {Ch : Type} (c : Public Ch)
    (AddedNodesInjective : Function.Injective c.nodes) :=
  PTOP.EndLinkPivot.linearSourceShape_of_degree (physicalRow 0) (installAWeights c)
    (PTOP.ConcreteSources.aSource qmBase 10) AddedNodesInjective
    (fun a => degree27_of_prefixDegree 10 c.alpha
      (linearOracle (installAWeights c).w
        (PTOP.LateRowsPivot.extraCoefficients c.order c.first)
        (aColumns (PTOP.LateRowsPivot.balanceColumnsAt (physicalRow 0) c.inactive
          (PTOP.ConcreteSources.aSource qmBase 10 a))))
      (installed_source_prefixDegree c _ _))

#print installed_linearSourceShape

#print axioms sourceA_mask_prefixDegree
#print axioms installed_source_oracle
#print axioms installed_source_prefixDegree
#print axioms installed_linearSourceShape
end PTOP.GuardModel
