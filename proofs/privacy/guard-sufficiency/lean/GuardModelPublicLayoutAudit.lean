import GuardModelPublicTrace

noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq
variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)

/-- One unobserved wide coordinate is changed, leaving node.re untouched. -/
 def offBaseNodes (g : Public SourceChallenges) : Public SourceChallenges :=
  {g with node := fun n => ⟨(g.node n).re,1⟩}

 theorem offBase_terminalShape
    (terminalShape : PTOP.TraceReadsP.TerminalShape (physicalRow 0) (installSourceLayout g)) :
    PTOP.TraceReadsP.TerminalShape (physicalRow 0) (installSourceLayout (offBaseNodes g)) := by
  exact ⟨⟨⟨terminalShape.lastInactive⟩,terminalShape.shiftedPoint⟩,terminalShape.inactiveCopy⟩

 theorem offBase_geoPoint
    (geometry : PTOP.ComposeFinal52P.GeoPoint52 (installSourceLayout g) qmBase queryPoint) :
    PTOP.ComposeFinal52P.GeoPoint52 (installSourceLayout (offBaseNodes g)) qmBase queryPoint :=
  geometry

 theorem offBase_familyFacts (Code : Finset (Fin 10 → Bool))
    (hfacts : PTOP.ComposeFinal53.FamilyInactiveFacts (physicalRow 0)
      (installSourceLayout g).inactive Code) :
    PTOP.ComposeFinal53.FamilyInactiveFacts (physicalRow 0)
      (installSourceLayout (offBaseNodes g)).inactive Code := hfacts

 theorem offBase_traceGuard :
    traceGuard (sourceIssued (offBaseNodes g) rep ext queryPoint foldPoint ch) ↔
      traceGuard (sourceIssued g rep ext queryPoint foldPoint ch) := Iff.rfl

 theorem offBase_not_NodeEmbedding :
    ¬∃ lineNode : Nat → M31, ∀ n,
      (sourceIssued (offBaseNodes g) rep ext queryPoint foldPoint ch).node n=
        algebraMap M31 WideE (lineNode n) := by
  rintro ⟨lineNode,h⟩
  have he := congrArg (fun z : WideE => z.im) (h 0)
  change (1 : QM31)=0 at he
  exact one_ne_zero he

#print axioms offBase_terminalShape
#print axioms offBase_geoPoint
#print axioms offBase_familyFacts
#print axioms offBase_traceGuard
#print axioms offBase_not_NodeEmbedding
end PTOP.GuardModel
