import AspisRRSalt70Chain

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt74
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt64 AspisRR.RoundSalt65 AspisRR.RoundSalt69

def shiftEvent (offset : Nat) : SEvent → SEvent
  | .buildNode id t level index l r left right answer p c o =>
      .buildNode id t level index (offset + l) (offset + r) left right answer p c o
  | .treeBuilt id t height rootEvent root => .treeBuilt id t height (offset + rootEvent) root
  | e => e

def instrumented (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (height : Nat) : Nat → Yc → List SEvent →
      Program Bytes State (JointCall SRun × List SEvent)
  | 0, y, es => bind (finC D tape x h y) fun o => .done (o, es)
  | k+1, y, es => bind (Round87.capture (midC D h.replies.length y)) fun mid =>
      bind (Round87.capture (rootedStage node (famT (stageFamily y))
        (stageId h.replies.length y)
        (stageLeaf D tape h h.replies.length y mid.2 (stageId h.replies.length y) 0
          (fun _ => 0)) height)) fun tree =>
        instrumented node D tape x h height k (updC y mid (tree.1, tree.2.2))
          (es ++ tree.2.1.map (shiftEvent es.length))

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

def installedCall (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (height k : Nat) (y : Yc) : Program Bytes State (JointCall SRun) :=
  bind (instrumented node D tape x h height k y []) fun out =>
    .done { out.1 with privateRun := { out.1.privateRun with events := out.2 } }

theorem installedCall_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.toCallRecord = b.2.toCallRecord := by
  have hr := instrumented_replay node D tape x h K height k y []
  dsimp only at hr ⊢
  simp only [installedCall, eval_bind, eval, List.append_nil]
  exact ⟨hr.1, congrArg JointCall.toCallRecord hr.2⟩

#print axioms instrumented_replay
#print axioms installedCall_replay
end AspisRR.RoundSalt74
end
