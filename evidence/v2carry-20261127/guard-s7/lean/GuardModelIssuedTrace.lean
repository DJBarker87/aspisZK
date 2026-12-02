import GuardModelPublicTrace

/-! Issued trace bridge with the privacy theorem's own named layout inputs.
No new LastInactive or NonDegenerate input is introduced. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
set_option synthInstance.maxSize 4096

 theorem source_issued_trace_onto
    (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)
    (terminalShape : PTOP.TraceReadsP.TerminalShape (physicalRow 0) (installSourceLayout g))
    (Code : Finset (Fin 10 → Bool))
    (hfacts : PTOP.ComposeFinal53.FamilyInactiveFacts (physicalRow 0)
      (installSourceLayout g).inactive Code)
    (geometry : PTOP.ComposeFinal52P.GeoPoint52 (installSourceLayout g) qmBase queryPoint)
    (hq : ∀ q∈ch.queries, q<2^18)
    (passedTrace : traceGuard (sourceIssued g rep ext queryPoint foldPoint ch))
    (passedGuard4 : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch)) :
    Function.Surjective (PTOP.TypedSpecPivot.sMT (physicalRow 0) qmBase
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))
      (sourceIssued g rep ext queryPoint foldPoint ch)
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))) := by
  exact model_trace_onto (sourceIssued g rep ext queryPoint foldPoint ch)
    (public_pivotExcluded g rep ext queryPoint foldPoint ch Code hfacts)
    (public_lastInactive g rep ext queryPoint foldPoint ch terminalShape)
    (public_geometryBase g rep ext queryPoint foldPoint ch geometry hq)
    passedTrace passedGuard4

#print source_issued_trace_onto
#print axioms source_issued_trace_onto
end PTOP.GuardModel
