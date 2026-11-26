import GuardModelBalancedObservation

/-! Concrete independent M-lane observations. A unit in one lane has zero
own observation in every other lane, before any compensation. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencyCompensatedUnit PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySectionDecoder
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

def modelLaneOwn {Ch : Type} (c : Public Ch) (lane : Fin 10) :=
  (coordinates qmCoordinates).toLinearMap.comp
    ((laneOwn lane).comp (sourceOwn qmBaseRead (modelSource c)))

theorem model_unit_own_other {Ch : Type} (c : Public Ch)
    (lane other : Fin 10) (hne : other ≠ lane) (r : Fin 1024) :
    modelLaneOwn c other (unitA qmBase lane (physicalRow r) 1) = 0 := by
  have hm : PTOP.TypedSpecPivot.mLane other ≠ PTOP.TypedSpecPivot.mLane lane := by
    intro h
    apply hne
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [PTOP.TypedSpecPivot.mLane] at hv
    omega
  change coordinates qmCoordinates (laneOwn other (mOwn (decodeOwn qmBaseRead
    (PTOP.SpecAttemptPivot.sL (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c
      (unitA qmBase lane (physicalRow r) 1))))) = 0
  rw [source_lane_own,sourceC_unit]
  simp only [Pi.single_apply,hm,ite_false]
  rw [←model_observation_is_own,map_zero,map_zero]

theorem model_unit_own_all {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (lane other : Fin 10) (r : Fin 1024) :
    modelLaneOwn c other (unitA qmBase lane (physicalRow r) 1) =
      if other = lane then balancedRaw c 0 r else 0 := by
  by_cases h : other = lane
  · subst other
    exact (model_unit_own c AddedPivotExcluded lane r).trans (if_pos rfl).symm
  · rw [if_neg h]
    exact model_unit_own_other c lane other h r

theorem model_own_ext (x y : MOwn M31 QM31)
    (h : ∀ lane : Fin 10, laneOwn lane x = laneOwn lane y) : x = y := by
  apply Prod.ext
  · funext p lane
    exact congrFun (congrArg Prod.fst (h lane)) p
  · funext q s lane
    exact congrFun (congrFun (congrArg Prod.snd (h lane)) q) s

#print axioms model_unit_own_other
#print axioms model_unit_own_all
#print axioms model_own_ext
end PTOP.GuardModel
