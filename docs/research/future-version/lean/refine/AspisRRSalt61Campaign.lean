import AspisRRSalt60Stage
import AspisRRSalt28Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt61
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt9 AspisRR.RoundSalt11
open AspisRR.RoundSalt34 AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt50

/-- A campaign stage chain parameterised by the complete node address. -/
def chain (node : NodeAddress) (D : R3Data) (tape : RTape) (x : Public) (h : History) :
    Nat → Yc → Program Bytes State (JointCall SRun)
  | 0, y => finC D tape x h y
  | k + 1, y => bind (Round87.capture (midC D h.replies.length y)) fun mid =>
      bind (Round87.capture (program node (addrC D tape h h.replies.length y mid.2) 18 0)) fun tree =>
        chain node D tape x h k (updC y mid tree)

def callCode (node : NodeAddress) (D : R3Data) (tape : RTape) :
    Fin 1 → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => chain node D tape x h (3 * nAttempts D tape h) ⟨0, 0, 0, []⟩

def genR3Node {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment dec AspisR33.dV_aspisR33
    (VisitTrace.game (sampleR D.P D.acc tape) (callCode node D tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

theorem chain_old (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (k : Nat) (y : Yc) :
    chain (nodeAddrT D.tag) D tape x h k y =
      chainProg D.tag TT3 (midC D h.replies.length) (addrC D tape h h.replies.length)
        updC (finC D tape x h) k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    simp only [chain, chainProg, old_program, stage_program, TT3, ih]

theorem campaign_old {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) :
    genR3Node (nodeAddrT D.tag) D tape C dec = genR3 D tape C dec := by
  have hc : callCode (nodeAddrT D.tag) D tape = callCodeR3 D tape := by
    funext s x h
    exact chain_old D tape x h _ _
  simp only [genR3Node, genR3, hc]

/-- The actual captured tree root is the root computed by the stage grammar. -/
theorem captured_root (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (seed : State) (K : Bytes → State) (x : Public) :
    (eval K (program nodeC (addrC D tape h m y c) 18 0)).2 =
      value nodeC (stageLeaf D tape h m y c id seed K) K 18 0 := by
  have eq := stage_replay_nodeC D tape h m y c id seed K 18 0 0 x
  exact congrArg Prod.snd eq

#print axioms chain_old
#print axioms campaign_old
#print axioms captured_root
end AspisRR.RoundSalt61
end
