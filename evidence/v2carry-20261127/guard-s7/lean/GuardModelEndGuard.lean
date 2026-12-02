import GuardModelResidualEntries
import GuardModelPhysicalRank
import GuardSufficiencyGuard4Literal
import GuardModelZeroComposition

/-! G6 specializes the literal end-guard consumer to the canonical model.
Only public-model identifications and guard4Fixed remain as propositions.
The graph is an arbitrary linear coordinate map. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencySourceCompensation
open PTOP.GuardSufficiencyGuard4Literal
attribute [local irreducible] modelSource modelCompensation modelSemanticColumns matricesFixed modelEarlyMap modelLocalLift

 theorem model_semantic_column_aggregate_zero {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (passed : guard4Fixed c)
    (lane : Fin 10) (row : Fin 1024) :
    sourceAggregate c.gamma (modelSource c) (modelSemanticColumn c lane row)=0 := by
  unfold modelSemanticColumn
  exact zero_composition_value (sourceAggregate c.gamma (modelSource c)) (modelCompensation c)
    (fixed_compensation_aggregate c AddedEmbedding passed) _

 theorem model_semantic_columns_aggregate {Ch : Type} (c : Public Ch)
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (passed : guard4Fixed c) (i : Fin 1080) :
    sourceAggregate c.gamma (modelSource c) (modelSemanticColumns c i)=0 := by
  unfold modelSemanticColumns
  exact model_semantic_column_aggregate_zero c AddedEmbedding passed (semanticCell i).1 (semanticCell i).2

 def source_layout_endGuard {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, (installSourceLayout c).node n=algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (AddedGeometryBase : PTOP.TypedSpecPivot.geoBase qmBase (installSourceLayout c))
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE)
    (passed : guard4Fixed (installSourceLayout c))
    (graph : (Fin 64 → WideE) →ₗ[M31] (Fin 96 → M31)) :=
  guard4_endGuard_literal qmCoordinates wideCoordinates qmBaseRead graph
    (physicalRow 0) qmBase (PTOP.ConcreteSources.aSource qmBase 10) (installSourceLayout c)
    (modelSource (installSourceLayout c)) (fun _ => by unfold modelSource; rfl)
    (modelEarlyMap (installSourceLayout c) AddedGeometry)
    (modelEarlyMap_kernel (installSourceLayout c) AddedGeometry) qmBaseRead_recover AddedEmbedding
    (fun a => PTOP.TypedSpecPivot.aColumns_typed qmBase _
      (PTOP.ConcreteSources.aTyped_concrete qmBase 10 a))
    (installed_linearSourceShape (sourceLayoutOnly c) sourceNodes_injective)
    AddedGeometry AddedGeometryBase (matricesFixed (installSourceLayout c)) widePair (by unfold matricesFixed; rfl) (by unfold matricesFixed; rfl)
    (modelLocalLift (installSourceLayout c)) (modelSemanticColumns (installSourceLayout c))
    (fixed_local_own (installSourceLayout c) AddedGeometry.1 passed)
    (fixed_local_aggregate (installSourceLayout c) AddedEmbedding passed)
    (model_semantic_columns_aggregate (installSourceLayout c) AddedEmbedding passed)
    (fun i => source_layout_residual_entries c AddedGeometry AddedEmbedding i)
    (fixed_physical_lower2824 (installSourceLayout c) lineNode AddedNodeEmbedding AddedGeometry
      AddedGeometryBase AddedEmbedding passed graph)
    passed.2.2.2.1 passed.2.2.2.2.1

#print source_layout_endGuard
#print axioms model_semantic_column_aggregate_zero
#print axioms model_semantic_columns_aggregate
#print axioms source_layout_endGuard
end PTOP.GuardModel
