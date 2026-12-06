import GuardModelCorrectedDefs
import GuardModelLocalSection

/-! Transport the constructed source section to the corrected guard4 predicate.
No implication to the old guard4 predicate is assumed: its tails differed.
All source maps are the same actual canonical source maps as before. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EndLink PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencySourceCompensation PTOP.GuardSufficiencyConcreteAggregate
open PTOP.GuardSufficiencySelectedAggregate PTOP.GuardSufficiencyBalancedSource
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem fixed_own_rank {Ch : Type} (c : Public Ch) (passed : guard4Fixed c) :
    (searchColumns (List.ofFn (fun j => balancedRaw c 0 (ownRows j)))).rank = 112 :=
  passed.2.2.1 ((matricesFixed c).semanticLane 0) ⟨0,rfl⟩

theorem fixed_pair_det_nonzero {Ch : Type} (c : Public Ch) (passed : guard4Fixed c) :
    PTOP.GuardSufficiencyCompensation.determinant
      (widePair (c.gamma^27)) (widePair (c.gamma^28)) ≠ 0 := by
  rw [model_pair_det]
  exact passed.2.2.2.1

theorem fixed_selected_aggregate_entries {Ch : Type} (c : Public Ch)
    (AddedGeometry : geo (physicalRow 0) c)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4Fixed c) :
    (((PTOP.GuardSufficiencyPQLinear.select
      (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly).restrictScalars M31).comp
      (sourceAggregate c.gamma (modelSource c))).comp (modelAggregateSources c) =
    (balancedMap c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)
      (Tail (physicalRow 0) c)).restrictScalars M31 :=
  selected_aggregate_entries (physicalRow 0) qmBase c widePair AddedGeometry AddedEmbedding
    (fixed_pair_det_nonzero c passed)

theorem fixed_compensation_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4Fixed c) :
    (sourceAggregate c.gamma (modelSource c)).comp (modelCompensation c) = 0 :=
  PTOP.GuardSufficiencyCompensationLinear.aggregate_compensation
    (physicalRow 0) qmBase c widePair AddedEmbedding (fixed_pair_det_nonzero c passed)

theorem fixed_lane_lift_self {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4Fixed c) (lane : Fin 10) :
    (modelLaneOwn c lane).comp (modelLaneLift c lane) = LinearMap.id :=
  searched_source_section _ _ _ (fun j => model_unit_own c AddedPivotExcluded lane (ownRows j))
    (fixed_own_rank c passed)

theorem fixed_preliminary_own {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4Fixed c) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelPreliminary c) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply model_own_ext
  intro lane
  apply (coordinates qmCoordinates).injective
  change modelLaneOwn c lane (modelPreliminary c x) = coordinates qmCoordinates (laneOwn lane x)
  simp only [modelPreliminary,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  rw [Finset.sum_eq_single lane]
  · exact DFunLike.congr_fun (fixed_lane_lift_self c AddedPivotExcluded passed lane) _
  · intro other _ hne
    exact DFunLike.congr_fun (model_lane_lift_other c other lane (Ne.symm hne)) _
  · simp

theorem fixed_local_own {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive) (passed : guard4Fixed c) :
    (sourceOwn qmBaseRead (modelSource c)).comp (modelLocalLift c) = LinearMap.id := by
  rw [modelLocalLift,←LinearMap.comp_assoc,model_compensation_own,
    fixed_preliminary_own c AddedPivotExcluded passed]

theorem fixed_local_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4Fixed c) :
    (sourceAggregate c.gamma (modelSource c)).comp (modelLocalLift c) = 0 := by
  rw [modelLocalLift,←LinearMap.comp_assoc,fixed_compensation_aggregate c AddedEmbedding passed,
    LinearMap.zero_comp]

#print axioms fixed_selected_aggregate_entries
#print axioms fixed_local_own
#print axioms fixed_local_aggregate
end PTOP.GuardModel
