import AspisRRSalt97Saved

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt98
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- The leaves of a build lie within its indexed subtree interval. -/
theorem build_leaf_bounded (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (height start off j : Nat) (l : Leaf)
    (mem : (j,l) ∈ (RoundSalt47.build node leaf K height start off).leaves) :
    ∃ i, l = leaf i ∧ start * 2^height ≤ i ∧ i < (start + 1) * 2^height := by
  induction height generalizing start off with
  | zero =>
    simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_singleton,
      Prod.mk.injEq] at mem
    exact ⟨start, mem.2, by simp, by simp⟩
  | succ h ih =>
    simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_append] at mem
    rcases mem with left | right
    · obtain ⟨i, eq, lo, hi⟩ := ih (2 * start) off left
      refine ⟨i, eq, ?_, ?_⟩ <;> rw [pow_succ] <;> nlinarith
    · obtain ⟨i, eq, lo, hi⟩ := ih (2 * start + 1) (off + Round89.cellCount h) right
      refine ⟨i, eq, ?_, ?_⟩ <;> rw [pow_succ] <;> nlinarith

/-- A saved leaf is indexed within an actual completed height-18 stage. -/
theorem saved_stage_bounded {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State)
      (id : CommitmentId) (r : State) (i : Nat),
      RoundSalt82.visitStages D tape K v = pre ++
        completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post ∧
      l = stageLeaf D tape v.history v.history.replies.length y mid id r K i ∧ i < 2^18 := by
  obtain ⟨j,done,height,event,pre,post,y,mid,id,r,marker,shape,localmarker,member,coverage⟩ :=
    RoundSalt93.saved_selected_coverage D tape C dec K v hv t l saved
  obtain ⟨i,hi,lo,upper⟩ := build_leaf_bounded nodeC
    (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
    (appendShifted [] pre).length j l member
  exact ⟨pre,post,y,mid,id,r,i,shape,hi, by simpa using upper⟩

#print axioms build_leaf_bounded
#print axioms saved_stage_bounded
end AspisRR.RoundSalt98
end
