import AspisRRSalt69Online

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt69
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt62 AspisRR.RoundSalt64
open AspisRR.Round89 (cellCount)

theorem rooted_stage_eval (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (K : Bytes → State) (n : Nat) (x : Public) :
    let leaf := stageLeaf D tape h m y c id 0 (fun _ => 0)
    let root := (eval K (program nodeC (addrC D tape h m y c) n 0)).2
    eval K (rootedStage nodeC (famT (stageFamily y)) id leaf n) =
      ((eval K (program nodeC (addrC D tape h m y c) n 0)).1,
       (completed nodeC (famT (stageFamily y)) id
         (stageLeaf D tape h m y c id root K) K n, root)) := by
  dsimp only
  let leaf := stageLeaf D tape h m y c id 0 (fun _ => 0)
  have norm : (fun j => {leaf j with label := K (leaf j).address}) =
      stageLeaf D tape h m y c id 0 K := by
    change corrected leaf K 0 = _
    exact stage_template D tape h m y c id K 0
  have labels : ∀ i, (stageLeaf D tape h m y c id 0 K i).label =
      K (stageLeaf D tape h m y c id 0 K i).address := fun i =>
    (stage_leaf_metadata D tape h m y c id 0 K i).2.2.2
  have ho := online_eval nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id 0 K) K x labels n 0 0
  rw [← norm, online_labels, norm] at ho
  have addr : (fun j => (stageLeaf D tape h m y c id 0 K j).address) = addrC D tape h m y c := by
    funext j
    exact stage_leaf_address D tape h m y c id 0 K j
  rw [addr] at ho
  have hv := congrArg Prod.snd (replay nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h m y c id 0 K) K n 0 0 x)
  rw [addr] at hv
  have ha := events_attach nodeC (famT (stageFamily y)) id leaf K
    ((eval K (program nodeC (addrC D tape h m y c) n 0)).2) n 0 0
  rw [stage_template D tape h m y c id K 0, stage_template D tape h m y c id K _] at ha
  change eval K (rootedStage nodeC (famT (stageFamily y)) id leaf n) = _
  simp only [rootedStage, eval_bind, ho, eval, List.append_nil, completed]
  dsimp only at hv
  rw [← hv, ha]
  rw [RoundSalt60.stage_value_root_independent D tape h m y c id _ 0 K n 0, ← hv]

#print axioms rooted_stage_eval
end AspisRR.RoundSalt69
end
