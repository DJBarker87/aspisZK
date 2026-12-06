import GuardModelSourceLayout
import GuardModelBoundSourceShape
import GuardModelCorrectedStatement

/-! G1 at challengeOf22: source weights, S2 chart, first coefficient indices
and canonical interpolation nodes are fixed by construction. The derived
source shape retains no identification/shape premise. This is the explicit
source-layout specialization of IssuedTargetFixed, not its unrestricted
arbitrary-template version. The target B-source remains template-indexed. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows

 abbrev SourceChallenges := PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31

 def sourceIssued (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7) :=
  PTOP.ComposeArithmetic22P.challengeOf22 (installSourceLayout g) rep ext queryPoint foldPoint ch

 def SourceIssuedTargetFixed (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE) : Prop :=
  ∀ ch, ModelTargetFixed (installSourceLayout g) (sourceIssued g rep ext queryPoint foldPoint ch) qmBase

 theorem source_issued_target_identification (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE) :
    SourceIssuedTargetFixed g rep ext queryPoint foldPoint =
      IssuedTargetFixed (installSourceLayout g) rep ext qmBase queryPoint foldPoint := rfl

 variable (g : Public SourceChallenges)
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31) (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)
    (ch : PVSim.Causal.PublicChallenges7)

 theorem source_issued_weights (lane : Fin 29) (h : aLane lane) :
    (sourceIssued g rep ext queryPoint foldPoint ch).w lane=sourceAWeights lane := by
  change (installSourceLayout g).w lane=sourceAWeights lane
  simp only [installSourceLayout,installAWeights,if_pos h]

 theorem source_issued_order (j : Fin 1024) :
    (sourceIssued g rep ext queryPoint foldPoint ch).order j=
      physicalRow (PTOP.ProtocolRecords.s2Row j) := source_layout_order g j

 theorem source_issued_first (i : Fin 56) :
    ((sourceIssued g rep ext queryPoint foldPoint ch).first i).val=i.val := rfl

 theorem source_issued_nodes :
    (sourceIssued g rep ext queryPoint foldPoint ch).nodes=sourceNodes := rfl

 def source_issued_linearSourceShape :=
  bound_linearSourceShape (sourceIssued g rep ext queryPoint foldPoint ch)
    (source_issued_weights g rep ext queryPoint foldPoint ch) sourceNodes_injective

#print source_issued_linearSourceShape
#print axioms source_issued_target_identification
#print axioms source_issued_weights
#print axioms source_issued_order
#print axioms source_issued_first
#print axioms source_issued_nodes
#print axioms source_issued_linearSourceShape
end PTOP.GuardModel
