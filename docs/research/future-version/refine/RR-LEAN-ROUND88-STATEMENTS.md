# Round 88 full structural diagnostic statements and proofs

No accepted-experiment theorem is claimed.

SHA256 7ddb7e265016e368b1b52f876ab8cc86e63c6ecdea1920a78281e44b013f9e0d

```lean
1: import AspisRR86CompletedRoots
2: 
3: /-! Structural obstruction to the proposed all-answer/completed-root core.
4: These are local model lemmas, NOT an accepted-experiment counterexample.
5: No production-height restriction follows from HonestRunsClassified'. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round88
9: open FS FS2 AspisV8PairedCommitment AspisR1 BinMerkle32Path
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50
15: 
16: /-- Left descent preserves index zero, even in a height-19 completed build.
17: The root field in leaf metadata remains the FULL build's root. -/
18: theorem left_valid_zero (x : Public) (h : History) (r : SRun)
19:     (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
20:     (a b : TreeBuild 18) (v : State)
21:     (valid : (TreeBuild.node j a b v).valid x h r id t root 0) :
22:     a.valid x h r id t root 0 := by
23:   simpa only [Nat.mul_zero] using valid.2.2.2.1
24: 
25: /-- The left height-18 subtree authenticates exactly the usual 18-slot paths,
26: at the SAME leaf positions, without needing a completion marker of its own. -/
27: theorem left_subtree_paths (H : Bytes → State) (x : Public) (h : History) (r : SRun)
28:     (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
29:     (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
30:     (a b : TreeBuild 18) (v : State)
31:     (valid : (TreeBuild.node j a b v).valid x h r id t root 0)
32:     (k : Nat) (l : Leaf) (member : (k,l) ∈ a.leaves) :
33:     ∃ path : Path (BinMultiproof.slots 18 l.position),
34:       foldPath H path (H l.address) = a.root ∧
35:       RecordedInputs H (Round49.sharedLog x h r)
36:         (BinMerkle32Leaf.fullTrace H path l.address) := by
37:   obtain ⟨ss,len,pos,path,fold,reads⟩ := Round51.build_path H x h r consistent
38:     id t root a 0 k l (left_valid_zero x h r id t root j a b v valid) member
39:   have eq : BinMultiproof.slots 18 l.position = ss := by
40:     rw [pos,← len]
41:     exact Round51.position_slots ss 0
42:   rw [eq]
43:   exact ⟨path,fold,reads⟩
44: 
45: /-- A serializer which marks only its full root does not thereby mark the
46: distinct root of an internal subtree. This is a shape lemma, not a new
47: honest-code assumption and not an absence inferred from noncollision. -/
48: theorem only_full_root_marked (r : SRun) (root child : State)
49:     (markers : ∀ done id t n e value,
50:       r.eventAt done = some (.treeBuilt id t n e value) → value = root)
51:     (different : child ≠ root) : ¬ Round54.BuiltRoot r child := by
52:   rintro ⟨done,id,t,n,e,hit⟩
53:   exact different (markers done id t n e child hit)
54: 
55: /-- Combined structural diagnostic, retaining ALL helper hypotheses visibly.
56: It does not assert ReusedAccept, a provider instance, or a joint law. -/
57: theorem height19_diagnostic (H : Bytes → State) (x : Public) (h : History) (r : SRun)
58:     (consistent : ∀ q ∈ Round49.sharedLog x h r, q.2 = H q.1)
59:     (id : CommitmentId) (t : Tree) (root : State) (j : Nat)
60:     (a b : TreeBuild 18)
61:     (valid : (TreeBuild.node j a b root).valid x h r id t root 0)
62:     (markers : ∀ done iid tt n e value,
63:       r.eventAt done = some (.treeBuilt iid tt n e value) → value = root)
64:     (different : a.root ≠ root) :
65:     ¬ Round54.BuiltRoot r a.root ∧
66:     ∀ k l, (k,l) ∈ a.leaves →
67:       ∃ path : Path (BinMultiproof.slots 18 l.position),
68:         foldPath H path (H l.address) = a.root ∧
69:         RecordedInputs H (Round49.sharedLog x h r)
70:           (BinMerkle32Leaf.fullTrace H path l.address) := by
71:   refine ⟨only_full_root_marked r root a.root markers different,?_⟩
72:   intro k l member
73:   exact left_subtree_paths H x h r consistent id t root j a b root valid k l member
74: 
75: #print axioms left_valid_zero
76: #print axioms left_subtree_paths
77: #print axioms only_full_root_marked
78: #print axioms height19_diagnostic
79: end AspisRR.Round88
80: end
```
