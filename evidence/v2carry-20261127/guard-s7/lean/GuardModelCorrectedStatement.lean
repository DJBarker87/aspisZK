import GuardModelCorrectedDefs
import ComposeArithmetic22P

/-! Definition-only statement at the issued challenge constructor, after the
raw-weight-zero source-reading correction. Geometry/layout remain explicit
public model-identification obligations, not silently assumed metadata. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54

def IssuedTargetFixed (g : Public (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31))
    (rep : _root_.Equiv PVSim.Causal.Q4 QM31)
    (ext : _root_.Equiv PVSim.Causal.E5 WideE)
    (base : Subfield QM31) (queryPoint : Nat → QM31 × QM31)
    (foldPoint : Nat → WideE × WideE) : Prop :=
  ∀ ch : PVSim.Causal.PublicChallenges7,
    let c := PTOP.ComposeArithmetic22P.challengeOf22 g rep ext queryPoint foldPoint ch
    ModelTargetFixed g c base

#print axioms weightAtFixed
#print axioms guard4Fixed
#print axioms ModelTargetFixed
#print axioms IssuedTargetFixed
end PTOP.GuardModel
