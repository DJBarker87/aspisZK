import AspisRRSalt67End
import AspisRRKS14Decision

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt68
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt9 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt66

def terminal (node : NodeAddress) : Decision :=
  RoundKS14.decision (fun c => node (c 0) (c 1))

theorem terminal_old : terminal (nodeAddrT 0x12) = AspisR33.dV_aspisR33 := by
  have h : (fun c => nodeAddrT 0x12 (c 0) (c 1)) = RoundKS14.oldNode := by
    funext c
    rfl
  simp only [terminal, h, RoundKS14.decision_old]

theorem terminal_nodeC : terminal nodeC = RoundKS14.decision RoundKS14.separatedNode := by
  rfl

def genI {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec (terminal node)
    (VisitTrace.game (sampleR D.P D.acc tape) (callCodeI node D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

def genPlain {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec (terminal node)
    (VisitTrace.game (sampleR D.P D.acc tape) (RoundSalt61.callCode node D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genI node D tape C dec)).1, (run K (genI node D tape C dec)).2.1) =
    ((run K (genPlain node D tape C dec)).1, (run K (genPlain node D tape C dec)).2.1) := by
  rw [run_projection, run_projection]
  simp only [genI, genPlain, erase_experiment, AspisRR.experiment, eval_bind]
  rw [RoundSalt67.campaign_game]

#print axioms terminal_old
#print axioms terminal_nodeC
#print axioms campaign_replay
end AspisRR.RoundSalt68
end
