import GuardModelAggregateRank
import GuardModelSourceFinite
import GuardModelSelectedRankCore

/-! Actual-source physical rank lower bound from the already-derived213.
GeometryBase is an ADDED public-model identification. No rank premise remains.
The graph parameter is an arbitrary linear coordinate choice. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
open PTOP.GuardSufficiencySelectedAggregate Module

 theorem fixed_physical_lower2824 {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c)
    (AddedGeometryBase : PTOP.TypedSpecPivot.geoBase qmBase c)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4Fixed c)
    (graph : (Fin 64 → WideE) →ₗ[M31] (Fin 96 → M31)) :
    2824 ≤ finrank M31
      (PTOP.GuardSufficiencySourceCompensation.sourcePhysical
        qmCoordinates wideCoordinates qmBaseRead graph (modelSource c)).range := by
  have hQ : finrank WideE
      (balancedMap c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c) (Tail (physicalRow 0) c)).range=213 := by
    rw [balancedMap,LinearMap.range_domRestrict]
    exact fixed_aggregate_rank213 c lineNode AddedNodeEmbedding AddedGeometry AddedEmbedding passed
  exact physical_lower_of_selected_rank qmCoordinates wideCoordinates qmBaseRead graph
    (physicalRow 0) qmBase (PTOP.ConcreteSources.aSource qmBase 10) c
    (modelSource c) (fun _ => rfl) qmBaseRead_recover
    (fun a => PTOP.TypedSpecPivot.aColumns_typed qmBase _
      (PTOP.ConcreteSources.aTyped_concrete qmBase 10 a)) AddedGeometryBase
    (modelLocalLift c) (fixed_local_own c AddedGeometry.1 passed)
    (PTOP.GuardSufficiencyPQLinear.select (fun i => c.embedding (c.cx i))
      (fun i => c.embedding (c.cy i)) c.lx c.ly)
    (modelAggregateSources c)
    (balancedMap c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c) (Tail (physicalRow 0) c))
    (model_aggregate_own_zero c) (fixed_selected_aggregate_entries c AddedGeometry AddedEmbedding passed) hQ

#print fixed_physical_lower2824
#print axioms fixed_physical_lower2824
end PTOP.GuardModel
