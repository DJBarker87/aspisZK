import GuardModelEarlySemanticProjection
import GuardModelSourceIssued

/-! G2 at the actual challengeOf22 source-layout datum. The constructor
commutes with sampled challenge installation; template-indexed B is unchanged. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

 variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)

 theorem sourceIssued_commute_layout :
    sourceIssued g rep ext queryPoint foldPoint ch=
      installSourceLayout (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch) := rfl

 theorem source_issued_early_compensated
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) (sourceIssued g rep ext queryPoint foldPoint ch))
    (AddedEmbedding : g.embedding=algebraMap QM31 WideE) (lane : Fin 10) (row : Fin 1024) :
    modelEarlyMap (sourceIssued g rep ext queryPoint foldPoint ch) AddedGeometry
      (modelSemanticColumn (sourceIssued g rep ext queryPoint foldPoint ch) lane row)=
        compensated (sourceIssued g rep ext queryPoint foldPoint ch) lane row := by
  generalize hc : sourceIssued g rep ext queryPoint foldPoint ch=c at AddedGeometry ⊢
  have he : c=installSourceLayout
      (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch) :=
    hc.symm.trans (sourceIssued_commute_layout g rep ext queryPoint foldPoint ch)
  cases he
  exact source_layout_early_compensated
    (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch)
    AddedGeometry AddedEmbedding lane row

#print axioms sourceIssued_commute_layout
#print axioms source_issued_early_compensated
end PTOP.GuardModel
