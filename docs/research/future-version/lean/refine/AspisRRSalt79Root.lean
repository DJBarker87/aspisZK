import AspisRRSalt78Marker
import AspisRRSalt69Rooted

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt79
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- The stage list records the computed root in its leaf metadata. -/
theorem stage_list_rooted (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (x : Public) (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (y' : Yc) (c : State) (id : CommitmentId) (root : State),
      es = completed nodeC (famT (stageFamily y')) id
        (stageLeaf D tape h h.replies.length y' c id root K) K height ∧
      value nodeC (stageLeaf D tape h h.replies.length y' c id root K) K height 0 = root := by
  induction k generalizing y with
  | zero => simp [stageLists] at mem
  | succ k ih =>
    simp only [stageLists, List.mem_cons] at mem
    rcases mem with he | he
    · let c := (eval K (Round87.capture (midC D h.replies.length y))).2.2
      let id := stageId h.replies.length y
      let root := (eval K (program nodeC (addrC D tape h h.replies.length y c) height 0)).2
      refine ⟨y,c,id,root,he,?_⟩
      have addr : (fun j => (stageLeaf D tape h h.replies.length y c id root K j).address) =
          addrC D tape h h.replies.length y c := by
        funext j
        exact stage_leaf_address D tape h h.replies.length y c id root K j
      have hv := congrArg Prod.snd (RoundSalt46.replay nodeC (famT (stageFamily y)) id
        (stageLeaf D tape h h.replies.length y c id root K) K height 0 0 x)
      rw [addr] at hv
      exact hv.symm
    · exact ih _ he

#print axioms stage_list_rooted
end AspisRR.RoundSalt79
end
