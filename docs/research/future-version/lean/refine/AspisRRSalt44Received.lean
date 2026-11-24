import AspisRRSalt44Projection

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt44
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt35 AspisRR.RoundSalt39 AspisRR.RoundSalt43

/-- A projected stage supplies its leaf's oracle label at a campaign visit. -/
theorem projected_visit_received {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun) (n i off j k : Nat)
    (projectable : ∀ e ∈ treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off,
      ∃ old, e.toDefault = some old)
    (events : r.events = (treeEvents D.tag (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root H) H n i off).filterMap TreeEvent.toDefault) :
    let l := stageLeaf D tape v.history m y c id root H k
    Round50.receivedAt x v.history r j l.address (H l.address) = l.label := by
  apply visit_stage_received sample code nc pc adv dec H v hv D tape m y c id root x r
  exact projected_stage_consistent D tape v.history m y c id root H n i off x r projectable events

#print axioms projected_visit_received
end AspisRR.RoundSalt44
end
