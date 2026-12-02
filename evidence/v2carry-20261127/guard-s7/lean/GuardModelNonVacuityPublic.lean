import GuardModelNonVacuityCandidate
import GuardModelWitnessOpening
import GuardModelGammaNorm

/-! All five instance public hypotheses, NonDegenerate and the gamma gate
at one separated-query issued candidate. This still omits the rank gates. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq

theorem candidate_nodes : candidateIssued.nodes=sourceNodes := rfl

attribute [local irreducible] candidateIssued candidateTemplate

theorem candidate_Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) candidateIssued := by
  exact candidate_geometry_of_entries (algebraMap M31 WideE) candidateIssued
    candidate_pivot_excluded candidate_NodeEmbedding candidate_queries
    candidate_lx candidate_ly candidate_emb_cx candidate_emb_cy
    (by rw [candidate_nodes]; exact sourceNodes_injective)

theorem candidate_GeometryBase : PTOP.TypedSpecPivot.geoBase qmBase candidateIssued := by
  apply witness_geoBase_of_coordinates qmBase
  · intro i; rw [candidate_cx]; exact ⟨candidateX i,rfl⟩
  · intro i; rw [candidate_cy]; exact ⟨candidateY i,rfl⟩

theorem candidate_public_hypotheses :
    (∀ n, candidateIssued.node n = algebraMap M31 WideE (candidateLineNode n)) ∧
    PTOP.SpecAttemptPivot.geo (physicalRow 0) candidateIssued ∧
    PTOP.TypedSpecPivot.geoBase qmBase candidateIssued ∧
    candidateTemplate.embedding = algebraMap QM31 WideE ∧ inactive candidateIssued 1023 :=
  ⟨candidate_NodeEmbedding,candidate_Geometry,candidate_GeometryBase,
    candidate_Embedding,candidate_LastInactive⟩

theorem candidate_NonDegenerate : NonDegenerate candidateIssued := by
  change candidateIssued.kappa.im ≠ 0 ∧ candidateIssued.alpha0.im ≠ 0
  rw [candidate_kappa,candidate_alpha0]
  exact ⟨one_ne_zero,one_ne_zero⟩

theorem candidate_G4c : PTOP.EndLink.G4c (matricesFixed candidateIssued) := by
  apply (gamma_gate_iff candidateIssued).mpr
  rw [candidate_gamma]
  exact one_ne_zero

theorem candidate_queries_injective : Function.Injective candidateIssued.queries := by
  intro i j h
  rw [candidate_queries,candidate_queries] at h
  apply Fin.ext
  omega

theorem candidate_query_blocks_injective :
    Function.Injective (fun i => candidateIssued.queries i/4) := by
  intro i j h
  change candidateIssued.queries i/4 = candidateIssued.queries j/4 at h
  rw [candidate_queries,candidate_queries] at h
  apply Fin.ext
  omega

#print axioms candidate_public_hypotheses
#print axioms candidate_NonDegenerate
#print axioms candidate_G4c
end PTOP.GuardModel
