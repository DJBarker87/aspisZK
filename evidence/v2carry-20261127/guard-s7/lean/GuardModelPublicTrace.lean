import GuardModelTraceOnto
import ComposeFinal52bP
import ComposeFinal53

/-! Public-hypothesis audit, at the sourceIssued layout. The surviving template
is still parametric; changing unobserved node limbs preserves the named privacy
layout hypotheses. No public-layout hypothesis is silently strengthened. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)

 theorem public_lastInactive
    (terminalShape : PTOP.TraceReadsP.TerminalShape (physicalRow 0) (installSourceLayout g)) :
    inactive (sourceIssued g rep ext queryPoint foldPoint ch) 1023 := terminalShape.lastInactive

 theorem public_pivotExcluded (Code : Finset (Fin 10 → Bool))
    (hfacts : PTOP.ComposeFinal53.FamilyInactiveFacts (physicalRow 0)
      (installSourceLayout g).inactive Code) :
    physicalRow 0∉(sourceIssued g rep ext queryPoint foldPoint ch).inactive := hfacts.pv_notin

 theorem public_geometryBase
    (geometry : PTOP.ComposeFinal52P.GeoPoint52 (installSourceLayout g) qmBase queryPoint)
    (hq : ∀ q∈ch.queries, q<2^18) :
    PTOP.TypedSpecPivot.geoBase qmBase (sourceIssued g rep ext queryPoint foldPoint ch) :=
  PTOP.ComposeFinal52P.geometry_of_point52 (installSourceLayout g) qmBase rep ext
    queryPoint foldPoint geometry ch hq


#print axioms public_lastInactive
#print axioms public_pivotExcluded
#print axioms public_geometryBase
end PTOP.GuardModel
