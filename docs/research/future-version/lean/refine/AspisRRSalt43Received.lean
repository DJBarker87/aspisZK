import AspisRRSalt43Visit
import AspisRRSalt40Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt43
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt39

/-- A stage leaf receives its oracle label at any campaign visit when the
    consumer's structured reads are consistent with that same oracle. -/
theorem visit_stage_received {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun)
    (consistent : ∀ av ∈ allReads x r.erase.events, av.2 = H av.1)
    (j i : Nat) :
    let l := stageLeaf D tape v.history m y c id root H i
    Round50.receivedAt x v.history r j l.address (H l.address) = l.label := by
  exact RoundSalt40.stage_received_of_agreement D tape v.history m y c id root H x r
    (campaign_visit_agree sample code nc pc adv dec H v hv) consistent j i

#print axioms visit_stage_received
end AspisRR.RoundSalt43
end
