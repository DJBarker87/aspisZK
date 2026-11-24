import AspisRRSalt46Grammar
import AspisRRSalt42StageCache

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt46
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt9 AspisRR.RoundSalt11
open AspisRR.RoundSalt34 AspisRR.RoundSalt35 AspisRR.RoundSalt39
open AspisRR.Round89 (cellCount)

theorem old_events (family : Tree) (id : CommitmentId) (leaf : Nat → Leaf)
    (K : Bytes → State) (n i off : Nat) :
    events (nodeAddrT 0x12) family id leaf K n i off =
      (treeEvents 0x12 family id leaf K n i off).filterMap TreeEvent.toDefault := by
  induction n generalizing i off with
  | zero => simp [events, treeEvents, TreeEvent.toDefault, old_value]
  | succ n ih =>
    simp only [events, treeEvents, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, TreeEvent.toDefault, old_value, ih]
    rfl

theorem stage_replay_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) :
    eval K (program nodeC (addrC D tape h m y c) n i) =
      ((events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap
        (eventReads nodeC x), value nodeC (stageLeaf D tape h m y c id root K) K n i) := by
  have eq : (fun j => (stageLeaf D tape h m y c id root K j).address) = addrC D tape h m y c := by
    funext j
    exact stage_leaf_address D tape h m y c id root K j
  rw [← eq]
  exact replay _ _ _ _ _ _ _ _ _

theorem stage_reads_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) :
    ∀ av ∈ (events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap
      (eventReads nodeC x), av.2 = K av.1 := by
  have hc := FS.eval_consistent K (program nodeC (addrC D tape h m y c) n i)
  rw [stage_replay_nodeC D tape h m y c id root K n i off x] at hc
  exact hc

theorem stage_cache_nodeC (D : R3Data) (tape : RTape) (h : History) (m : Nat)
    (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n i off : Nat) (x : Public) (s : Acc)
    (agree : TableAgrees K s.table) :
    let reads := (events nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n i off).flatMap (eventReads nodeC x)
    TableAgrees K (reads.foldl readOne s).table ∧ (reads.foldl readOne s).log = s.log ++ reads := by
  exact Round87.reads_exact K s _ agree (stage_reads_nodeC D tape h m y c id root K n i off x)

#print axioms old_events
#print axioms stage_replay_nodeC
#print axioms stage_reads_nodeC
#print axioms stage_cache_nodeC
end AspisRR.RoundSalt46
end
