import AspisRRSalt49Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt49
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48

/-- Every campaign visit has an agreeing starting cache; consistent structured
reads then recover the stage leaf's label with the pinned node format. -/
theorem visit_stage_received_nodeC {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run H (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (root : State) (x : Public) (r : SRun)
    (consistent : ∀ av ∈ r.events.flatMap (eventReads nodeC x), av.2 = H av.1)
    (j i : Nat) :
    let l := stageLeaf D tape v.history m y c id root H i
    receivedAt nodeC x v.history r j l.address (H l.address) = l.label := by
  exact stage_received_nodeC D tape v.history m y c id root H x r
    (RoundSalt43.campaign_visit_agree sample code nc pc adv dec H v hv) consistent j i

#print axioms visit_stage_received_nodeC
end AspisRR.RoundSalt49
end
