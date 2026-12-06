import GuardModelLocalExpansion
import GuardModelIssuedSemanticEntries

/-! G3: actual inverse-own-chart residual entries on all 1080 canonical
columns, first at the source layout and then at challengeOf22. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencySourceCompensation

 def modelSemanticColumns {Ch : Type} (c : Public Ch) (i : Fin 1080) :=
  modelSemanticColumn c (semanticCell i).1 (semanticCell i).2

 theorem fixed_matrix_residual {Ch : Type} (c : Public Ch) :
    (matricesFixed c).residuals=semanticResidual c := rfl

 theorem source_layout_residual_entries {Ch : Type} (c : Public Ch)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (installSourceLayout c))
    (AddedEmbedding : c.embedding=algebraMap QM31 WideE) (i : Fin 1080) :
    modelEarlyMap (installSourceLayout c) AddedGeometry
      (modelSemanticColumns (installSourceLayout c) i-modelLocalLift (installSourceLayout c)
        (sourceOwn qmBaseRead (modelSource (installSourceLayout c))
          (modelSemanticColumns (installSourceLayout c) i)))=(matricesFixed (installSourceLayout c)).residuals i := by
  rw [fixed_matrix_residual]
  unfold modelSemanticColumns semanticResidual
  rw [map_sub,model_local_semantic_expansion _ AddedGeometry.1,map_sum]
  simp only [map_smul,source_layout_early_compensated c AddedGeometry AddedEmbedding]

 theorem source_issued_residual_entries
    (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch))
    (AddedEmbedding : g.embedding=algebraMap QM31 WideE) (i : Fin 1080) :
    modelEarlyMap (sourceIssued g rep ext queryPoint foldPoint ch) AddedGeometry
      (modelSemanticColumns (sourceIssued g rep ext queryPoint foldPoint ch) i-
        modelLocalLift (sourceIssued g rep ext queryPoint foldPoint ch)
          (sourceOwn qmBaseRead (modelSource (sourceIssued g rep ext queryPoint foldPoint ch))
            (modelSemanticColumns (sourceIssued g rep ext queryPoint foldPoint ch) i)))=
      (matricesFixed (sourceIssued g rep ext queryPoint foldPoint ch)).residuals i := by
  generalize hc : sourceIssued g rep ext queryPoint foldPoint ch=c at AddedGeometry ⊢
  have he : c=installSourceLayout
      (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch) :=
    hc.symm.trans (sourceIssued_commute_layout g rep ext queryPoint foldPoint ch)
  cases he
  exact source_layout_residual_entries
    (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch)
    AddedGeometry AddedEmbedding i

#print axioms fixed_matrix_residual
#print axioms source_layout_residual_entries
#print axioms source_issued_residual_entries
end PTOP.GuardModel
