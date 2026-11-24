import AspisRRSalt84Stages
import AspisRRSalt56Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt85
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70

def nextStage (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height : Nat) (y : Yc) : Yc :=
  let mid := eval K (Round87.capture (midC D h.replies.length y))
  let tree := eval K (program nodeC (addrC D tape h h.replies.length y mid.2.2) height 0)
  updC y mid.2 (tree.1, tree.2)

def stageState (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height : Nat) : Nat → Yc → Yc
  | 0, y => y
  | i+1, y => stageState D tape h K height i (nextStage D tape h K height y)

def stageEntry (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height : Nat) (y : Yc) : List SEvent :=
  let mid := eval K (Round87.capture (midC D h.replies.length y))
  let tree := eval K (program nodeC (addrC D tape h h.replies.length y mid.2.2) height 0)
  let id := stageId h.replies.length y
  completed nodeC (famT (stageFamily y)) id
    (stageLeaf D tape h h.replies.length y mid.2.2 id tree.2 K) K height

theorem stageLists_lookup (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i k : Nat) (y : Yc) (hi : i < k) :
    (stageLists D tape h K height k y)[i]? =
      some (stageEntry D tape h K height (stageState D tape h K height i y)) := by
  induction i generalizing k y with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [stageLists, stageState, stageEntry]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simpa only [stageLists, stageState, nextStage, List.getElem?_cons_succ] using
        ih k (nextStage D tape h K height y) (by omega)

theorem stageState_counter (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i : Nat) (y : Yc) :
    (stageState D tape h K height i y).s = y.s + i := by
  induction i generalizing y with
  | zero => simp [stageState]
  | succ i ih => simp only [stageState, ih, nextStage, updC]; omega

theorem stageState_id_unique (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i j : Nat) (y : Yc)
    (same : stageId h.replies.length (stageState D tape h K height i y) =
      stageId h.replies.length (stageState D tape h K height j y)) : i = j := by
  have hs := RoundSalt84.stageId_counter_injective h.replies.length _ _ same
  rw [stageState_counter, stageState_counter] at hs
  omega

/-- A completion marker in a stage entry carries that entry's identifier. -/
theorem stageEntry_marker_id (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height : Nat) (y : Yc)
    (id : CommitmentId) (t : Tree) (n rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t n rootEvent root ∈ stageEntry D tape h K height y) :
    id = stageId h.replies.length y := by
  simp only [stageEntry, completed, List.mem_append, List.mem_singleton] at hit
  rcases hit with hit | hit
  · exact False.elim (RoundSalt56.events_no_marker _ _ _ _ _ _ _ _ _ _ _ _ _ hit)
  · exact (SEvent.treeBuilt.inj hit).1

/-- Two stage positions carrying the same marker identifier are one occurrence. -/
theorem stageLists_marker_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j : Nat) (y : Yc) (id : CommitmentId)
    (t1 t2 : Tree) (n1 n2 e1 e2 : Nat) (r1 r2 : State)
    (h1 : SEvent.treeBuilt id t1 n1 e1 r1 ∈
      stageEntry D tape h K height (stageState D tape h K height i y))
    (h2 : SEvent.treeBuilt id t2 n2 e2 r2 ∈
      stageEntry D tape h K height (stageState D tape h K height j y)) : i = j := by
  apply stageState_id_unique D tape h K height i j y
  exact (stageEntry_marker_id D tape h K height _ id t1 n1 e1 r1 h1).symm.trans
    (stageEntry_marker_id D tape h K height _ id t2 n2 e2 r2 h2)

/-- Equal identifiers in one deterministic stage traversal select the same list occurrence. -/
theorem stageLists_occurrence_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j k : Nat) (y : Yc) (hi : i < k)
    (same : stageId h.replies.length (stageState D tape h K height i y) =
      stageId h.replies.length (stageState D tape h K height j y)) :
    i = j ∧ ∃ stage, (stageLists D tape h K height k y)[i]? = some stage ∧
      (stageLists D tape h K height k y)[j]? = some stage := by
  have eq := stageState_id_unique D tape h K height i j y same
  refine ⟨eq, _, stageLists_lookup D tape h K height i k y hi, ?_⟩
  rw [← eq]
  exact stageLists_lookup D tape h K height i k y hi

#print axioms stageEntry_marker_id
#print axioms stageLists_marker_unique
#print axioms stageLists_occurrence_unique
#print axioms stageLists_lookup
#print axioms stageState_counter
#print axioms stageState_id_unique
end AspisRR.RoundSalt85
end
