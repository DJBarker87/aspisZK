import AspisRR86CompletedRoots

/-! Structural obstruction to the proposed all-answer/completed-root core.
These are local model lemmas, NOT an accepted-experiment counterexample.
No production-height restriction follows from HonestRunsClassified'. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round88
open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50

/-- Left descent preserves index zero, even in a height-19 completed build.
The root field in leaf metadata remains the FULL build's root. -/
theorem left_valid_zero (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
    (a b : TreeBuild 18) (v : State)
    (valid : (TreeBuild.node j a b v).valid x h r id t root 0) :
    a.valid x h r id t root 0 := by
  simpa only [Nat.mul_zero] using valid.2.2.2.1

/-- The left height-18 subtree authenticates exactly the usual 18-slot paths,
at the SAME leaf positions, without needing a completion marker of its own. -/
theorem left_subtree_paths (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
    (a b : TreeBuild 18) (v : State)
    (valid : (TreeBuild.node j a b v).valid x h r id t root 0)
    (k : Nat) (l : Leaf) (member : (k,l) ∈ a.leaves) :
    ∃ path : Path (BinMultiproof.slots 18 l.position),
      foldPath H path (H l.address) = a.root ∧
      RecordedInputs H (Round49.sharedLog x h r)
        (BinMerkle32Leaf.fullTrace H path l.address) := by
  obtain ⟨ss,len,pos,path,fold,reads⟩ := Round51.build_path H x h r consistent
    id t root a 0 k l (left_valid_zero x h r id t root j a b v valid) member
  have eq : BinMultiproof.slots 18 l.position = ss := by
    rw [pos,← len]
    exact Round51.position_slots ss 0
  rw [eq]
  exact ⟨path,fold,reads⟩

/-- A serializer which marks only its full root does not thereby mark the
distinct root of an internal subtree. This is a shape lemma, not a new
honest-code assumption and not an absence inferred from noncollision. -/
theorem only_full_root_marked (r : SRun) (root child : State)
    (markers : ∀ done id t n e value,
      r.eventAt done = some (.treeBuilt id t n e value) → value = root)
    (different : child ≠ root) : ¬ Round54.BuiltRoot r child := by
  rintro ⟨done,id,t,n,e,hit⟩
  exact different (markers done id t n e child hit)

/-- Combined structural diagnostic, retaining ALL helper hypotheses visibly.
It does not assert ReusedAccept, a provider instance, or a joint law. -/
theorem height19_diagnostic (H : Bytes → State) (x : Public) (h : History) (r : SRun)
    (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
    (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
    (a b : TreeBuild 18)
    (valid : (TreeBuild.node j a b root).valid x h r id t root 0)
    (markers : ∀ done iid tt n e value,
      r.eventAt done = some (.treeBuilt iid tt n e value) → value = root)
    (different : a.root ≠ root) :
    ¬ Round54.BuiltRoot r a.root ∧
    ∀ k l, (k,l) ∈ a.leaves →
      ∃ path : Path (BinMultiproof.slots 18 l.position),
        foldPath H path (H l.address) = a.root ∧
        RecordedInputs H (Round49.sharedLog x h r)
          (BinMerkle32Leaf.fullTrace H path l.address) := by
  refine ⟨only_full_root_marked r root a.root markers different,?_⟩
  intro k l member
  exact left_subtree_paths H x h r consistent id t root j a b root valid k l member

#print axioms left_valid_zero
#print axioms left_subtree_paths
#print axioms only_full_root_marked
#print axioms height19_diagnostic
end AspisRR.Round88
end
