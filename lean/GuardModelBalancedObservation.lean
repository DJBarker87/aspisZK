import GuardModelObservedSource
import GuardModelAggregateSource

/-! Actual balanced source-unit observations match the model's own columns.
The pivot-exclusion condition is explicitly ADDED public geometry; no
balanced-column or own-entry equation is assumed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows PTOP.ProtocolRecords
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencyCompensatedUnit PTOP.GuardSufficiencySourceCompensation
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

theorem model_packed_raw {Ch : Type} (c : Public Ch) (r : Fin 1024) :
    coordinates qmCoordinates (modelObservation c (Pi.single (physicalRow r) 1)) = raw c r := by
  have h := model_observation_raw c r
  change coordinates qmCoordinates (modelObservation c (embedBaseColumn _)) = _ at h
  rwa [embedBaseColumn_unit] at h

theorem model_balanced_observation {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (r : Fin 1024) :
    coordinates qmCoordinates (observation qmBaseRead c
      (PTOP.LateRowsPivot.balancedAt (physicalRow 0) c.inactive
        (Pi.single (physicalRow r) 1))) = balancedRaw c 0 r := by
  rw [← model_observation_is_own,
    pivot_balanced_unit (physicalRow 0) c.inactive AddedPivotExcluded]
  by_cases h : inactive c r
  · have hm : physicalRow r ∈ insert (physicalRow 0) c.inactive := h
    rw [if_pos hm,map_sub,map_sub,model_packed_raw,model_packed_raw]
    simp only [balancedRaw,if_pos h]
  · have hm : physicalRow r ∉ insert (physicalRow 0) c.inactive := h
    rw [if_neg hm,model_packed_raw]
    simp only [balancedRaw,if_neg h]

theorem model_unit_own {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (lane : Fin 10) (r : Fin 1024) :
    coordinates qmCoordinates (laneOwn lane
      (sourceOwn qmBaseRead (modelSource c) (unitA qmBase lane (physicalRow r) 1))) =
      balancedRaw c 0 r := by
  change coordinates qmCoordinates (laneOwn lane
    (PTOP.GuardSufficiencyPhysicalDetection.mOwn
      (PTOP.GuardSufficiencySectionDecoder.decodeOwn qmBaseRead
        (PTOP.SpecAttemptPivot.sL (physicalRow 0) (PTOP.ConcreteSources.aSource qmBase 10) c
          (unitA qmBase lane (physicalRow r) 1))))) = _
  rw [own_unit_common]
  exact model_balanced_observation c AddedPivotExcluded r

#print axioms model_packed_raw
#print axioms model_balanced_observation
#print axioms model_unit_own
end PTOP.GuardModel
