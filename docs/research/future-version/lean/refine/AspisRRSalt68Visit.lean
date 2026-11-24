import AspisRRSalt68Terminal
import AspisRR133HiddenLabelQuery

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt68
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt9 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt50
open AspisRR.RoundSalt61 AspisRR.RoundSalt66

theorem old_installed {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    genI (nodeAddrT 0x12) D tape C dec = genR3I (nodeAddrT 0x12) D tape C dec := by
  simp only [genI, genR3I, terminal_old]

theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table := by
  apply RoundSalt43.vagree_member K _ _ v hv
  apply RoundSalt43.vagree_experiment
  apply RoundSalt43.vagree_game
  intro a w hit
  simp [Round168.Fixed.initial, emptyTable] at hit

theorem visit_stage {n : Nat} (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State) (x : Public) :
    let root := (eval K (program nodeC (addrC D tape v.history m y c) 18 0)).2
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K 18) := by
  dsimp only
  rw [RoundSalt61.captured_root D tape v.history m y c id seed K x]
  exact RoundSalt60.computed_root_stage D tape v.history v.history m y c id seed K 18 x
    (visit_agree nodeC D tape C dec K v hv)

#print axioms old_installed
#print axioms visit_agree
#print axioms visit_stage
end AspisRR.RoundSalt68
end
