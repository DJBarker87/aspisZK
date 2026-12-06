import GuardModelIssuedBridges
import GuardModelIssuedTrace

/-! Model-instance composition. All public-record obligations are separate
arguments, rather than fields of a new assumptions record. The template-indexed
B source is the same one installed in instance23. No native routine is attached. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
set_option synthInstance.maxSize 4096

variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, (sourceIssued g rep ext queryPoint foldPoint ch).node n =
      algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0)
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (GeometryBase : PTOP.TypedSpecPivot.geoBase qmBase
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (Embedding : g.embedding = algebraMap QM31 WideE)
    (LastInactive : inactive (sourceIssued g rep ext queryPoint foldPoint ch) 1023)

include NodeEmbedding Geometry GeometryBase Embedding LastInactive

/-- The two mathematical guards suffice at the issued model challenge.
NodeEmbedding, Geometry and Embedding are added public-record hypotheses;
GeometryBase and LastInactive have the accepted privacy-input derivations. -/
theorem source_issued_guards_imply_specPassT
    (passedTrace : traceGuard (sourceIssued g rep ext queryPoint foldPoint ch))
    (passedGuard4 : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch)) :
    PTOP.TypedSpecPivot.specPassT (physicalRow 0) qmBase
      (PTOP.ConcreteSources.aSource qmBase 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))
      (sourceIssued g rep ext queryPoint foldPoint ch)
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g))) := by
  refine ⟨source_issued_early_onto g rep ext queryPoint foldPoint ch lineNode
      NodeEmbedding Geometry GeometryBase Embedding passedGuard4, ?_,
    source_issued_endGuard g rep ext queryPoint foldPoint ch lineNode
      NodeEmbedding Geometry GeometryBase Embedding passedGuard4, Geometry, GeometryBase⟩
  exact model_trace_onto (sourceIssued g rep ext queryPoint foldPoint ch)
    Geometry.1 LastInactive GeometryBase passedTrace passedGuard4

/-- The weaker three-test form expected by the quick prover. -/
theorem source_issued_guards_NonDegenerate_imply_specPassT
    (_nondegenerate : NonDegenerate (sourceIssued g rep ext queryPoint foldPoint ch))
    (passedTrace : traceGuard (sourceIssued g rep ext queryPoint foldPoint ch))
    (passedGuard4 : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch)) :
    PTOP.TypedSpecPivot.specPassT (physicalRow 0) qmBase
      (PTOP.ConcreteSources.aSource qmBase 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))
      (sourceIssued g rep ext queryPoint foldPoint ch)
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g))) :=
  source_issued_guards_imply_specPassT g rep ext queryPoint foldPoint ch lineNode
    NodeEmbedding Geometry GeometryBase Embedding LastInactive passedTrace passedGuard4

#print source_issued_guards_imply_specPassT
#print axioms source_issued_guards_imply_specPassT
#print axioms source_issued_guards_NonDegenerate_imply_specPassT
#print axioms source_issued_trace_onto
#print axioms source_issued_early_onto
#print axioms source_issued_endGuard
end PTOP.GuardModel
