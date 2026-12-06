import GuardModelOwnProduct
import GuardModelSectionCore

/-! Construct the actual common-own source section at the model instance.
Guard4 supplies its chart rank; no preliminary/right-section premise remains.
Compensation then kills every aggregate slot without changing the own data. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndLink
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencyCompensatedUnit PTOP.GuardSufficiencySourceCompensation
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

def modelLaneLift {Ch : Type} (c : Public Ch) (lane : Fin 10) :=
  inverseSourceLift (fun j => balancedRaw c 0 (ownRows j))
    (fun j => unitA qmBase lane (physicalRow (ownRows j)) 1)

theorem model_lane_lift_self {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4 c) (lane : Fin 10) :
    (modelLaneOwn c lane).comp (modelLaneLift c lane) = LinearMap.id :=
  searched_source_section _ _ _ (fun j => model_unit_own c AddedPivotExcluded lane (ownRows j))
    (model_own_rank c passed)

theorem model_lane_lift_other {Ch : Type} (c : Public Ch)
    (lane other : Fin 10) (hne : other ≠ lane) :
    (modelLaneOwn c other).comp (modelLaneLift c lane) = 0 :=
  inverse_source_aggregate_zero _ _ _ (fun j => model_unit_own_other c lane other hne (ownRows j))

def modelPreliminary {Ch : Type} (c : Public Ch) :=
  ∑ lane : Fin 10, (modelLaneLift c lane).comp
    ((coordinates qmCoordinates).toLinearMap.comp (laneOwn lane))

theorem model_preliminary_own {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4 c) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelPreliminary c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply model_own_ext
  intro lane
  apply (coordinates qmCoordinates).injective
  change modelLaneOwn c lane (modelPreliminary c x) = coordinates qmCoordinates (laneOwn lane x)
  simp only [modelPreliminary,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  rw [Finset.sum_eq_single lane]
  · exact DFunLike.congr_fun (model_lane_lift_self c AddedPivotExcluded passed lane) _
  · intro other _ hne
    exact DFunLike.congr_fun (model_lane_lift_other c other lane (Ne.symm hne)) _
  · simp

def modelLocalLift {Ch : Type} (c : Public Ch) :=
  (modelCompensation c).comp (modelPreliminary c)

theorem model_local_own {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4 c) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelLocalLift c) = LinearMap.id := by
  rw [modelLocalLift,←LinearMap.comp_assoc,model_compensation_own,
    model_preliminary_own c AddedPivotExcluded passed]

theorem model_local_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4 c) :
    (sourceAggregate c.gamma (modelSource c)).comp (modelLocalLift c) = 0 := by
  rw [modelLocalLift,←LinearMap.comp_assoc,model_compensation_aggregate c AddedEmbedding passed,
    LinearMap.zero_comp]

#print axioms model_preliminary_own
#print axioms model_local_own
#print axioms model_local_aggregate
end PTOP.GuardModel
