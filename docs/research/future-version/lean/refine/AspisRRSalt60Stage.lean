import AspisRRSalt59Consumer
import AspisRRSalt43Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt60
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50

/-- The stage root is independent of the root stored in leaf metadata. -/
theorem stage_value_root_independent (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (r s : State)
    (K : Bytes → State) (n i : Nat) :
    value nodeC (stageLeaf D tape h m y c id r K) K n i =
      value nodeC (stageLeaf D tape h m y c id s K) K n i := by
  induction n generalizing i with
  | zero =>
    simp only [value, stage_leaf_address]
  | succ n ih => simp only [value, ih]

/-- Installing the computed root gives a well-formed stage for every agreeing cache. -/
theorem computed_root_stage (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (seed : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let root := value nodeC (stageLeaf D tape h m y c id seed K) K n 0
    RoundSalt55.WellFormedTree nodeC x start (stageRun D tape h m y c id root K n) := by
  dsimp only
  apply RoundSalt59.stage_wellFormedTree D tape h start m y c id _ K n x agree
  exact stage_value_root_independent D tape h m y c id _ seed K n 0

/-- This stage construction is valid at any visit of the generic campaign. -/
theorem visit_computed_root_stage {Tape Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall Tape))
    (nc pc : Nat → Seed) (adv : Adversary) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (v : Invocation Tape)
    (hv : v ∈ (run K (VisitTrace.experiment dec AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 Round168.Fixed.initial))).2.2.2)
    (D : R3Data) (tape : RTape) (m : Nat) (y : Yc) (c : State)
    (id : CommitmentId) (seed : State) (n : Nat) (x : Public) :
    let root := value nodeC (stageLeaf D tape v.history m y c id seed K) K n 0
    RoundSalt55.WellFormedTree nodeC x v.history
      (stageRun D tape v.history m y c id root K n) := by
  exact computed_root_stage D tape v.history v.history m y c id seed K n x
    (RoundSalt43.campaign_visit_agree sample code nc pc adv dec K v hv)

#print axioms stage_value_root_independent
#print axioms computed_root_stage
#print axioms visit_computed_root_stage
end AspisRR.RoundSalt60
end
