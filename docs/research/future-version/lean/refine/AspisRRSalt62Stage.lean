import AspisRRSalt62Online

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt62
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

/-- Complete a single online stage by installing its marker after its indexed events. -/
def onlineStage (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc)
    (c : State) (id : CommitmentId) (root : State) (K : Bytes → State) (n : Nat) :
    Program Bytes State (List SEvent × State) :=
  bind (online nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) n 0 0)
    fun out => .done (out.1 ++ [.treeBuilt id (famT (stageFamily y)) n
      (cellCount n - 1) out.2], out.2)

theorem onlineStage_eval (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc)
    (c : State) (id : CommitmentId) (root : State) (K : Bytes → State) (n : Nat) (x : Public) :
    eval K (onlineStage D tape h m y c id root K n) =
      ((eval K (program nodeC (addrC D tape h m y c) n 0)).1,
       (completed nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n,
        (eval K (program nodeC (addrC D tape h m y c) n 0)).2)) := by
  have labels : ∀ i, (stageLeaf D tape h m y c id root K i).label =
      K (stageLeaf D tape h m y c id root K i).address := fun i =>
    (stage_leaf_metadata D tape h m y c id root K i).2.2.2
  have addr : (fun j => (stageLeaf D tape h m y c id root K j).address) = addrC D tape h m y c := by
    funext j
    exact stage_leaf_address D tape h m y c id root K j
  have hv := congrArg Prod.snd (replay nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id root K) K n 0 0 x)
  rw [addr] at hv
  simp only [onlineStage, eval_bind, online_eval _ _ _ _ _ x labels, eval, List.append_nil,
    completed, addr, hv]

#print axioms onlineStage_eval
end AspisRR.RoundSalt62
end
