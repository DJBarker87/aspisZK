import GuardModelSourceShape

/-! G1 general consumer with an explicitly named weight binding. The issued
source-layout module discharges that binding from its constructor. This is
not a new premise for the intended source-fixed headline. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows

 theorem bound_source_prefixDegree {Ch : Type} (c : Public Ch)
    (AddedSourceWeights : ∀ lane, aLane lane → c.w lane=sourceAWeights lane)
    (dc : Column QM31 10 →ₗ[QM31] (Fin 56 → QM31)) (C : Columns QM31 10) :
    PrefixDegree 10 (linearOracle c.w dc (aColumns C)) := by
  rw [linearOracle_aColumns_weights_congr c.w sourceAWeights dc C AddedSourceWeights]
  exact prefixDegree_add _ _ (sourceA_mask_prefixDegree (aColumns C))
    (prefixDegree_extra dc (aColumns C 28) 8 9)

 def bound_linearSourceShape {Ch : Type} (c : Public Ch)
    (AddedSourceWeights : ∀ lane, aLane lane → c.w lane=sourceAWeights lane)
    (AddedNodesInjective : Function.Injective c.nodes) :=
  PTOP.EndLinkPivot.linearSourceShape_of_degree (physicalRow 0) c
    (PTOP.ConcreteSources.aSource qmBase 10) AddedNodesInjective
    (fun a => degree27_of_prefixDegree 10 c.alpha
      (linearOracle c.w (PTOP.LateRowsPivot.extraCoefficients c.order c.first)
        (aColumns (PTOP.LateRowsPivot.balanceColumnsAt (physicalRow 0) c.inactive
          (PTOP.ConcreteSources.aSource qmBase 10 a))))
      (bound_source_prefixDegree c AddedSourceWeights _ _))

#print bound_linearSourceShape
#print axioms bound_source_prefixDegree
#print axioms bound_linearSourceShape
end PTOP.GuardModel
