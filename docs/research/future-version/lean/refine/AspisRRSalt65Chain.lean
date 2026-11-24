import AspisRRSalt64Root
import AspisRRSalt61Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt65
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48
open AspisRR.RoundSalt61 AspisRR.RoundSalt64

def stageId (m : Nat) (y : Yc) : CommitmentId :=
  ⟨8 * m + y.s / 3, ⟨y.s % 3, Nat.mod_lt _ (by decide)⟩⟩

def instrumented (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (height : Nat) : Nat → Yc → List SEvent →
      Program Bytes State (JointCall SRun × List SEvent)
  | 0, y, es => bind (finC D tape x h y) fun o => .done (o, es)
  | k+1, y, es => bind (Round87.capture (midC D h.replies.length y)) fun mid =>
      bind (Round87.capture (rootedStage node (famT (stageFamily y))
        (stageId h.replies.length y)
        (stageLeaf D tape h h.replies.length y mid.2 (stageId h.replies.length y) 0
          (fun _ => 0)) height)) fun tree =>
        instrumented node D tape x h height k (updC y mid (tree.1, tree.2.2)) (es ++ tree.2.1)

def plain (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (height : Nat) : Nat → Yc → Program Bytes State (JointCall SRun)
  | 0, y => finC D tape x h y
  | k+1, y => bind (Round87.capture (midC D h.replies.length y)) fun mid =>
      bind (Round87.capture (program node (addrC D tape h h.replies.length y mid.2) height 0)) fun tree =>
        plain node D tape x h height k (updC y mid tree)

/-- The instrumented call retains the original reads and call result. -/
theorem instrumented_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    let a := eval K (instrumented node D tape x h height k y es)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.1 = b.2 := by
  induction k generalizing y es with
  | zero => simp [instrumented, plain, eval_bind, eval]
  | succ k ih =>
    have addr (y : Yc) (c : State) :
        (fun j => (stageLeaf D tape h h.replies.length y c (stageId h.replies.length y) 0
          (fun _ => 0) j).address) = addrC D tape h h.replies.length y c := by
      funext j
      exact stage_leaf_address D tape h h.replies.length y c _ _ _ j
    simp only [instrumented, plain, eval_bind, Round87.capture_eval]
    have obs := rootedStage_observation node (famT (stageFamily y))
      (stageId h.replies.length y)
      (stageLeaf D tape h h.replies.length y (eval K (midC D h.replies.length y)).2
        (stageId h.replies.length y) 0 (fun _ => 0)) K height
    dsimp only at obs
    rw [addr] at obs
    simp only [obs.1, obs.2, ih, and_self]

#print axioms instrumented_replay
end AspisRR.RoundSalt65
end
