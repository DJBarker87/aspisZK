import AspisRRSalt65Install
import AspisRRSalt43Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt66
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt50
open AspisRR.RoundSalt61 AspisRR.RoundSalt65

def callCodeI (node : NodeAddress) (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => installedCall node D tape x h 18 (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩

def genR3I {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR D.P D.acc tape) (callCodeI node D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3I node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table := by
  exact RoundSalt43.campaign_visit_agree (sampleR D.P D.acc tape) (callCodeI node D tape)
    Round155.tape Round155.tape (C.toAdv 0) dec K v hv

/-- The constructed nodeC stage is valid at an installed-campaign visit. -/
theorem visit_captured_root_stage {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genR3I nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State) (x : Public) :
    let root := (eval K (program nodeC (addrC D tape v.history m y c) 18 0)).2
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K 18) := by
  dsimp only
  rw [RoundSalt61.captured_root D tape v.history m y c id seed K x]
  exact RoundSalt60.computed_root_stage D tape v.history v.history m y c id seed K 18 x
    (visit_agree nodeC D tape C dec K v hv)

#print axioms visit_captured_root_stage
#print axioms visit_agree
end AspisRR.RoundSalt66
end
