import AspisRR86RootsAudit

/-! CORRECTION of an honest-code premise, not a security-event change.
Only completed roots require validated owning reads. The fixed all-query
observer is UNCHANGED. Joint source-call satisfiability is round 87. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round86
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85
attribute [local instance] Classical.propDecidable

/-- Completed roots, retaining the actual answer of the completed build.
Merely filtering values by BuiltRoot would make the old conclusion tautological.
RootRead additionally validates the root query and the answer it received. -/
def CompletedRootsBody (x : Public) (h : History) (r : SRun) : Prop :=
  ∀ root, Round54.BuiltRoot r root → Round54.RootRead x h r root

def RootsBuilt' {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  ∀ seed x h H, CompletedRootsBody x h
    (eval (complete h.table H) (code seed x h)).2.privateRun

def HonestCodeWellFormed2' {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  Round50.HonestCodeWellFormed code ∧ RootsBuilt' code

def HonestCodeWellFormed3' {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  HonestCodeWellFormed2' code ∧ Round68.SavesStructured code

def HonestCodeWellFormed4' {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  HonestCodeWellFormed3' code ∧ Round77.TranscriptChained code

def HonestRunsClassified' {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
  HonestCodeWellFormed4' code ∧ Round84.HonestReadsClassified code

/-- Unlike the old all-answer clause, the correction follows from the already
retained complete-build validity. No source conformance is assumed discharged. -/
theorem wellformed_completed (x : Public) (h : History) (r : SRun)
    (good : WellFormedTree x h r) : CompletedRootsBody x h r :=
  fun root built => Round54.built_root_read x h r root good built

theorem h2_corrected_iff {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun)) :
    HonestCodeWellFormed2' code ↔ Round50.HonestCodeWellFormed code := by
  constructor
  · exact And.left
  · intro good
    exact ⟨good,fun seed x h H => wellformed_completed x h _ (good seed x h H).2⟩

theorem old_h2_to_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (old : Round54.HonestCodeWellFormed2 code) : HonestCodeWellFormed2' code :=
  (h2_corrected_iff code).mpr old.1

/-- A completion annotation with no root query violates the corrected clause.
No claim that this malformed marker is a real client execution. -/
def badCompletion (id : CommitmentId) (root : State) : SRun :=
  ⟨[],[.treeBuilt id .C1 18 0 root],none⟩

theorem completed_violator (x : Public) (h : History) (id : CommitmentId) (root : State) :
    ¬ CompletedRootsBody x h (badCompletion id root) := by
  intro good
  obtain ⟨done,i,t,n,e,marker,reader⟩ := good root ⟨0,id,.C1,18,0,rfl⟩
  cases done with
  | zero =>
    have eq : id = i ∧ Tree.C1 = t ∧ 18 = n ∧ 0 = e ∧ root = root := by
      simpa [badCompletion,SRun.eventAt] using marker
    obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
    rcases reader with leaf | node
    · omega
    · obtain ⟨level,le,re,a,b,v,p,c,o,_,hit,_⟩ := node
      simp [badCompletion,SRun.eventAt] at hit
  | succ done => simp [badCompletion,SRun.eventAt] at marker

/-- Cheap consumer recheck: read classification and retained build validity
suffice for the source-width first-leaf bridge. All other predicates retained. -/
theorem first_leaf_own_tree_corrected {Seed : Type}
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (good : HonestRunsClassified' code) (seed : Seed) (x : Public) (h : History)
    (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
    (width : SourceLeaf t target)
    (read : (eval (complete h.table H) (code seed x h)).1[i]? = some (target.address,v)) :
    let r := (eval (complete h.table H) (code seed x h)).2.privateRun
    ∃ (ownTree : Tree) (ownLeaf : Leaf) (n : Nat) (b : TreeBuild n) (done : Nat),
      SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧ v = ownLeaf.label ∧
      Round49.Saved r ownTree ownLeaf ∧ b.root = ownLeaf.root ∧
      b.valid x h r ownLeaf.instanceId ownTree ownLeaf.root 0 ∧ b.event < done ∧
      r.eventAt done = some (.treeBuilt ownLeaf.instanceId ownTree n b.event ownLeaf.root) ∧
      ∃ j, (j,ownLeaf) ∈ b.leaves := by
  obtain ⟨u,l,source,addr,label,saved⟩ :=
    Round84.leaf_read_saved code good.2 seed x h H i t target v width read
  obtain ⟨n,b,done,root,valid,prior,marker,mem⟩ :=
    saved_build x h _ (good.1.1.1.1 seed x h H).2 u l saved
  exact ⟨u,l,n,b,done,source,addr,label,saved,root,valid,prior,marker,mem⟩

#print axioms wellformed_completed
#print axioms h2_corrected_iff
#print axioms old_h2_to_corrected
#print axioms completed_violator
#print axioms first_leaf_own_tree_corrected
end AspisRR.Round86
end
