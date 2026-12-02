import GuardModelEarlyOnto

/-! The closed early/end bridges at challengeOf22. These do not change the
still-template-indexed B source, which the remaining trace bridge must use. -/
noncomputable section
set_option synthInstance.maxSize 4096
namespace PTOP.GuardModel
open FieldInstance54
variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, (sourceIssued g rep ext queryPoint foldPoint ch).node n=
      algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0)
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (AddedGeometryBase : PTOP.TypedSpecPivot.geoBase qmBase
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (AddedEmbedding : g.embedding=algebraMap QM31 WideE)
    (passed : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch))

include AddedNodeEmbedding AddedGeometry AddedGeometryBase AddedEmbedding passed

 theorem source_issued_early_onto :
    Function.Surjective (PTOP.SpecAttemptPivot.sE (physicalRow 0)
      (PTOP.ConcreteSources.aSource qmBase 10) (sourceIssued g rep ext queryPoint foldPoint ch)) := by
  rw [sourceIssued_commute_layout] at AddedNodeEmbedding AddedGeometry AddedGeometryBase passed ⊢
  exact source_layout_early_onto
    (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch) lineNode
    AddedNodeEmbedding AddedGeometry AddedGeometryBase AddedEmbedding passed

 def source_issued_endGuard :=
  source_layout_endGuard
    (PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch) lineNode
    AddedNodeEmbedding AddedGeometry AddedGeometryBase AddedEmbedding passed 0

#print source_issued_early_onto
#print source_issued_endGuard
#print axioms source_issued_early_onto
#print axioms source_issued_endGuard
end PTOP.GuardModel
