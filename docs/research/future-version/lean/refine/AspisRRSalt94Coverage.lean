import AspisRRSalt93Coverage
import AspisRRSalt88Offset

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt94
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.RoundSalt85

attribute [local irreducible] RoundSalt82.visitStages stageLists stageEntry stageState appendShifted

/-- Two occurrences containing markers with the same identifier have the same prefix. -/
theorem marker_prefix_unique (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) (pre post pre' post' : List (List SEvent))
    (a b : List SEvent) (id : CommitmentId) (t t' : Tree)
    (height height' event event' : Nat) (root root' : State)
    (ea : RoundSalt82.visitStages D tape K v = pre ++ a :: post)
    (eb : RoundSalt82.visitStages D tape K v = pre' ++ b :: post')
    (ha : SEvent.treeBuilt id t height event root ∈ a)
    (hb : SEvent.treeBuilt id t' height' event' root' ∈ b) : pre = pre' ∧ a = b := by
  have la := RoundSalt88.lookup_decomposition _ pre post a ea
  have lb := RoundSalt88.lookup_decomposition _ pre' post' b eb
  have ia : pre.length < 3 * nAttempts D tape v.history := by
    have h : pre.length < (RoundSalt82.visitStages D tape K v).length := by rw [ea]; simp
    simpa [RoundSalt82.visitStages, RoundSalt86.stageLists_length] using h
  have ib : pre'.length < 3 * nAttempts D tape v.history := by
    have h : pre'.length < (RoundSalt82.visitStages D tape K v).length := by rw [eb]; simp
    simpa [RoundSalt82.visitStages, RoundSalt86.stageLists_length] using h
  have xa := stageLists_lookup D tape v.history K 18 pre.length _ ⟨0,0,0,[]⟩ ia
  have xb := stageLists_lookup D tape v.history K 18 pre'.length _ ⟨0,0,0,[]⟩ ib
  unfold RoundSalt82.visitStages at la lb
  rw [la] at xa
  rw [lb] at xb
  have ae := Option.some.inj xa
  have be := Option.some.inj xb
  rw [ae] at ha
  rw [be] at hb
  have pos := stageLists_marker_unique D tape v.history K 18 pre.length pre'.length
    ⟨0,0,0,[]⟩ id t t' height height' event event' root root' ha hb
  have prefixes : pre = pre' := by
    have h := congrArg (List.take pre.length) (ea.symm.trans eb)
    simpa [← pos] using h
  exact ⟨prefixes, ae.trans (by rw [pos]; exact be.symm)⟩

/-- A marker-selected build contains every visit commit with its identifier. -/
theorem selected_all_commits {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State)
    (done : Nat) (family : Tree) (height event : Nat) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post)
    (marker : ((completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18).map
        (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
      some (.treeBuilt id family height event root))
    (j : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool) (o : State × List Bytes)
    (same : l.instanceId = id)
    (hit : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt id family height event root)) :
    (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
      (appendShifted [] pre).length).leaves := by
  have hm' : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height event root) := by simpa [same] using hm
  obtain ⟨pre',stage,post',eq,lo,_,commit,marker'⟩ :=
    RoundSalt88.visit_commit_marker_offset D tape C dec K v hv j done t l value p c o
      family height event root hit hm'
  obtain ⟨e, ma⟩ := RoundSalt87.unshift_marker _ _ id family height event root (List.mem_of_getElem? marker)
  obtain ⟨e', mb⟩ := RoundSalt87.unshift_marker _ _ l.instanceId family height event root (List.mem_of_getElem? marker')
  rw [same] at mb
  obtain ⟨pe, se⟩ := marker_prefix_unique D tape K v pre post pre' post' _ stage id
    family family height height e e' root root shape eq ma mb
  subst pre'
  rw [← se] at commit
  have h := RoundSalt88.shifted_commit_in_build nodeC (famT (stageFamily y)) id
    (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18
    (appendShifted [] pre).length (j - (appendShifted [] pre).length) t l value p c o commit
  simpa only [Nat.add_sub_of_le lo] using h

#print axioms marker_prefix_unique
#print axioms selected_all_commits
end AspisRR.RoundSalt94
end
