import AspisRRSalt96Presampling
import AspisRRSalt94Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt97
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every listed leaf of a generated build is one of the supplied leaves. -/
theorem build_leaf_origin (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (height start off j : Nat) (l : Leaf)
    (mem : (j,l) ∈ (RoundSalt47.build node leaf K height start off).leaves) :
    ∃ i, l = leaf i := by
  induction height generalizing start off with
  | zero =>
    simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_singleton,
      Prod.mk.injEq] at mem
    exact ⟨start, mem.2⟩
  | succ h ih =>
    simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_append] at mem
    rcases mem with left | right
    · exact ih (2 * start) off left
    · exact ih (2 * start + 1) (off + Round89.cellCount h) right

/-- A saved leaf in an installed visit is a leaf of one of its actual stages. -/
theorem saved_stage_origin {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State)
      (id : CommitmentId) (r : State) (i : Nat),
      RoundSalt82.visitStages D tape K v = pre ++
        completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post ∧
      l = stageLeaf D tape v.history v.history.replies.length y mid id r K i := by
  obtain ⟨j,done,height,event,pre,post,y,mid,id,r,marker,shape,localmarker,member,coverage⟩ :=
    RoundSalt93.saved_selected_coverage D tape C dec K v hv t l saved
  obtain ⟨i,hi⟩ := build_leaf_origin nodeC
    (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
    (appendShifted [] pre).length j l member
  exact ⟨pre,post,y,mid,id,r,i,shape,hi⟩

/-- Saved labels agree with the same oracle that executes the installed campaign. -/
theorem saved_label_eq {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) : l.label = K l.address := by
  obtain ⟨pre,post,y,mid,id,r,i,shape,eq⟩ := saved_stage_origin D tape C dec K v hv t l saved
  rw [eq]
  exact (stage_leaf_metadata D tape v.history v.history.replies.length y mid id r K i).2.2.2

/-- The same consistency holds for every honest save in the full observation. -/
theorem campaign_saved_label {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run K (genI nodeC D tape C dec)).2.2.2 t l) :
    l.label = K l.address := by
  obtain ⟨v,hv,hs⟩ := saved
  exact saved_label_eq D tape C dec K v hv t l hs

#print axioms campaign_saved_label
#print axioms build_leaf_origin
#print axioms saved_stage_origin
#print axioms saved_label_eq
end AspisRR.RoundSalt97
end
