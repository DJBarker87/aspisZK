import GuardModelEndGuard
import GuardModelEarlyLiteralBounds

/-! E4 at the actual source-layout model. All source rank and residual
inputs of the literal consumer are discharged. No early-search hypothesis. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencySourceCompensation
attribute [local irreducible] modelSource modelCompensation modelSemanticColumns matricesFixed modelEarlyMap modelLocalLift

 theorem source_layout_early_map_onto {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, (installSourceLayout c).node n=algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (AddedGeometryBase : PTOP.TypedSpecPivot.geoBase qmBase (installSourceLayout c))
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE)
    (passed : guard4Fixed (installSourceLayout c))
    (graph : (Fin 64 → WideE) →ₗ[M31] (Fin 96 → M31)) :
    Function.Surjective (modelEarlyMap (installSourceLayout c) AddedGeometry) := by
  have hs := guard4_compensated_lower_literal qmCoordinates wideCoordinates qmBaseRead graph
    (physicalRow 0) qmBase (PTOP.ConcreteSources.aSource qmBase 10) (installSourceLayout c)
    (modelSource (installSourceLayout c)) (fun _ => by unfold modelSource; rfl)
    qmBaseRead_recover
    (fun a => PTOP.TypedSpecPivot.aColumns_typed qmBase _
      (PTOP.ConcreteSources.aTyped_concrete qmBase 10 a)) AddedGeometryBase
    (matricesFixed (installSourceLayout c)) widePair
    (by unfold matricesFixed; rfl) (by unfold matricesFixed; rfl)
    (modelEarlyMap (installSourceLayout c) AddedGeometry)
    (modelLocalLift (installSourceLayout c)) (modelSemanticColumns (installSourceLayout c))
    (fixed_local_own (installSourceLayout c) AddedGeometry.1 passed)
    (fixed_local_aggregate (installSourceLayout c) AddedEmbedding passed)
    (model_semantic_columns_aggregate (installSourceLayout c) AddedEmbedding passed)
    (fun i => source_layout_residual_entries c AddedGeometry AddedEmbedding i)
    passed.2.2.2.1 passed.2.2.2.2.1
  apply early_coordinate_onto_from_source_bounds qmCoordinates wideCoordinates qmBaseRead graph
    (physicalRow 0) qmBase (PTOP.ConcreteSources.aSource qmBase 10) (installSourceLayout c)
    (modelEarlyMap (installSourceLayout c) AddedGeometry)
    (sourcePhysical qmCoordinates wideCoordinates qmBaseRead graph (modelSource (installSourceLayout c)))
    (modelEarlyMap_kernel (installSourceLayout c) AddedGeometry)
    (fun _ => by unfold sourcePhysical modelSource; rfl)
    qmBaseRead_recover AddedEmbedding
    (fun a => PTOP.TypedSpecPivot.aColumns_typed qmBase _
      (PTOP.ConcreteSources.aTyped_concrete qmBase 10 a))
    (installed_linearSourceShape (sourceLayoutOnly c) sourceNodes_injective)
    AddedGeometry AddedGeometryBase
  · exact fixed_physical_lower2824 (installSourceLayout c) lineNode AddedNodeEmbedding
      AddedGeometry AddedGeometryBase AddedEmbedding passed graph
  · exact hs

 theorem source_layout_early_onto {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, (installSourceLayout c).node n=algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (AddedGeometryBase : PTOP.TypedSpecPivot.geoBase qmBase (installSourceLayout c))
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE)
    (passed : guard4Fixed (installSourceLayout c)) :
    Function.Surjective (PTOP.SpecAttemptPivot.sE (physicalRow 0)
      (PTOP.ConcreteSources.aSource qmBase 10) (installSourceLayout c)) := by
  intro y
  obtain ⟨a,ha⟩ := source_layout_early_map_onto c lineNode AddedNodeEmbedding
    AddedGeometry AddedGeometryBase AddedEmbedding passed 0
    (modelEarlyCoordinates (installSourceLayout c) AddedGeometry y)
  refine ⟨a,(modelEarlyCoordinates (installSourceLayout c) AddedGeometry).injective ?_⟩
  rw [←modelEarlyMap_apply]
  exact ha

#print source_layout_early_onto
#print axioms source_layout_early_map_onto
#print axioms source_layout_early_onto
end PTOP.GuardModel
