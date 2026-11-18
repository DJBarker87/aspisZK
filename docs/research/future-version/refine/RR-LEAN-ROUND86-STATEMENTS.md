# Round 86 full statements and proofs

All authored-model results; no emitted-code refinement or joint satisfiability claim.

## AspisRR86RootsAudit

SHA256 39351070d457e03015727689522c52cc9ade0ba6337467b566177c07a0318c30

```lean
1: import AspisRR85PublicationBoundary
2: 
3: /-! Satisfiability audit. Constant oracle answers are allowed by the existing
4: model. No collision-free or actual-client conformance claim is made. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round86
8: open FS FS2 AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50 Round84 Round85
14: attribute [local instance] Classical.propDecidable
15: 
16: /-- The per-call body of the UNCHANGED Round54 predicate. -/
17: def RootsBody (x : Public) (h : History) (r : SRun) : Prop :=
18:   ∀ value ∈ (Round47.drawn x h (Round47.replay x h r)).roots,
19:     Round54.BuiltRoot r value
20: 
21: /-- A single full-tree completion can cover all three answers if they agree.
22: This case is permitted; collision freeness is not a RootsBuilt premise. -/
23: theorem equal_pair_roots (x : Public) (t : Tree) (l m : Leaf) (root : State)
24:     (left : l.label = root) (right : m.label = root) :
25:     RootsBody x Provenance.empty.history (pairRun t l m root) := by
26:   intro value member
27:   have eq : value = root := by
28:     simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
29:       PVSim.Round23.drawn,drawData,receivedRoots,pairRun,SRun.erase,SEvent.erase,
30:       Provenance.empty,left,right,PVSim.Round23.step,readOne,eventReads,
31:       Repaired.frameAddress,Repaired.completeEntry] at member
32:     split_ifs at member <;> simpa using member
33:   subst value
34:   exact ⟨3,l.instanceId,t,1,2,rfl⟩
35: 
36: /-- Conversely the exact one-completion run must identify its left-leaf
37: answer with its full root. Thus the existential guard is NOT an all-oracle
38: honest-code conformance theorem. -/
39: theorem pair_roots_forces_left (x : Public) (t : Tree) (l m : Leaf) (root : State)
40:     (good : RootsBody x Provenance.empty.history (pairRun t l m root)) :
41:     l.label = root := by
42:   by_contra different
43:   exact pair_fails_roots_body x t l m root different good
44: 
45: /-- The equal-answer guard uses two genuinely DIFFERENT hash inputs. It is
46: therefore inappropriate to present it as a collision-free satisfier. -/
47: theorem leaf_parent_inputs_differ (l : Leaf) (a b : State) :
48:     l.address ≠ Fixed.nodeAddress a b := by
49:   intro eq
50:   have head := congrArg List.head? eq
51:   simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
52:     BinMerkle32Leaf.leafInput] at head
53: 
54: /-- All leaves, internal reads and the completion belong to the SAME full
55: build under the existing bidirectional coverage predicate. -/
56: theorem pair_tree_wellformed (x : Public) (t : Tree) (l m : Leaf) (root : State)
57:     (lr : l.root = root) (mr : m.root = root)
58:     (ids : m.instanceId = l.instanceId) (lp : l.position = 0) (mp : m.position = 1)
59:     (different : m.address ≠ l.address) :
60:     WellFormedTree x Provenance.empty.history (pairRun t l m root) := by
61:   have valid := pair_valid x t l m root lr mr ids lp mp different
62:   have coverage : ∀ j q,
63:       (∃ v p c o, (pairRun t l m root).eventAt j = some (.commit t q v p c o) ∧
64:         q.instanceId = l.instanceId) ↔ (j,q) ∈ (pairBuild l m root).leaves := by
65:     intro j q
66:     cases j with
67:     | zero =>
68:       simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
69:       intro eq; subst q; rfl
70:     | succ j => cases j with
71:       | zero =>
72:         simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves,eq_comm]
73:         intro eq; subst q; exact ids.symm
74:       | succ j => cases j with
75:         | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
76:         | succ j => cases j with
77:           | zero => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
78:           | succ j => simp [SRun.eventAt,pairRun,pairBuild,TreeBuild.leaves]
79:   refine ⟨?_,?_,?_⟩
80:   · intro u q saved
81:     have eq : u = t ∧ (q = l ∨ q = m) := by
82:       obtain ⟨v,p,c,o,mem⟩ := saved
83:       simp only [pairRun,List.mem_cons,List.not_mem_nil,or_false] at mem
84:       rcases mem with eq | eq | eq | eq <;> cases eq
85:       · exact ⟨rfl,Or.inl rfl⟩
86:       · exact ⟨rfl,Or.inr rfl⟩
87:     obtain ⟨eu,eq⟩ := eq
88:     subst u
89:     rcases eq with eq | eq
90:     · subst q
91:       refine ⟨1,pairBuild l m root,3,lr.symm,?_,by change 2 < 3; omega,?_,?_⟩
92:       · simpa only [lr] using valid
93:       · simpa only [lr,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
94:           some (.treeBuilt l.instanceId t 1 2 root) from rfl)
95:       · exact coverage
96:     · subst q
97:       refine ⟨1,pairBuild l m root,3,mr.symm,?_,by change 2 < 3; omega,?_,?_⟩
98:       · simpa only [mr,ids] using valid
99:       · simpa only [mr,ids,pairBuild,TreeBuild.event] using (show (pairRun t l m root).eventAt 3 =
100:           some (.treeBuilt l.instanceId t 1 2 root) from rfl)
101:       · simpa only [ids] using coverage
102:   · intro j id u level index le re a b answer pole commit origin hit
103:     cases j with
104:     | zero => simp [pairRun,SRun.eventAt] at hit
105:     | succ j => cases j with
106:       | zero => simp [pairRun,SRun.eventAt] at hit
107:       | succ j => cases j with
108:         | zero =>
109:           have eq : l.instanceId = id ∧ t = u ∧ 0 = level ∧ 0 = index ∧
110:               0 = le ∧ 1 = re ∧ l.label = a ∧ m.label = b ∧ root = answer ∧
111:               false = pole ∧ false = commit ∧ (root,[]) = origin := by
112:             simpa [pairRun,SRun.eventAt] using hit
113:           rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
114:           exact ⟨1,pairBuild l m root,3,root,rfl,valid,by change 2 < 3; omega,
115:             rfl,by simp [pairBuild,TreeBuild.nodes,TreeBuild.root]⟩
116:         | succ j => cases j with
117:           | zero => simp [pairRun,SRun.eventAt] at hit
118:           | succ j => simp [pairRun,SRun.eventAt] at hit
119:   · intro done id u n e value hit
120:     cases done with
121:     | zero => simp [pairRun,SRun.eventAt] at hit
122:     | succ done => cases done with
123:       | zero => simp [pairRun,SRun.eventAt] at hit
124:       | succ done => cases done with
125:         | zero => simp [pairRun,SRun.eventAt] at hit
126:         | succ done => cases done with
127:           | zero =>
128:             have eq : l.instanceId = id ∧ t = u ∧ 1 = n ∧ 2 = e ∧ root = value := by
129:               simpa [pairRun,SRun.eventAt] using hit
130:             rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
131:             exact ⟨pairBuild l m root,rfl,rfl,valid,by omega⟩
132:           | succ done => simp [pairRun,SRun.eventAt] at hit
133: 
134: /-- Bidirectional full-build coverage checks every structured commit answer.
135: This uses the existing predicate, not a new honest-code assumption. -/
136: theorem tree_implies_commit (x : Public) (h : History) (r : SRun)
137:     (good : WellFormedTree x h r) : Round49.WellFormedCommit x h r := by
138:   intro before after t l v p c o split
139:   have atEvent : r.eventAt before.length = some (.commit t l v p c o) := by
140:     simp [SRun.eventAt,split]
141:   have saved : Round49.Saved r t l := ⟨v,p,c,o,by simp [split]⟩
142:   obtain ⟨n,b,done,root,valid,prior,marker,coverage⟩ := good.1 t l saved
143:   have mem := (coverage before.length l).mp ⟨v,p,c,o,atEvent,rfl⟩
144:   obtain ⟨_,_,vv,pp,cc,oo,hit,received⟩ :=
145:     covered_leaf_receipt x h r l.instanceId t l.root b 0 before.length l valid mem
146:   have eq := Option.some.inj (atEvent.symm.trans hit)
147:   cases eq
148:   have take : r.events.take before.length = before := by simp [split]
149:   simpa only [receivedAt,take] using received.symm
150: 
151: /-- Public input is explicit in the program used below. -/
152: def buildProgram (x : Public) (t : Tree) (l m : Leaf) :
153:     Program Bytes State (JointCall SRun) :=
154:   .ask l.address fun a => .ask m.address fun b =>
155:     .ask (Fixed.nodeAddress a b) fun root =>
156:       .done (Round47.replay x Provenance.empty.history
157:         (pairRun t {l with label := a, root := root}
158:           {m with label := b, root := root} root))
159: 
160: /-- No existential oracle or annotation hypothesis: evaluation at a constant
161: oracle really produces these three queries and this completed binary run. -/
162: theorem program_constant (x : Public) (t : Tree) (l m : Leaf) (root : State)
163:     (left : l.label = root) (right : m.label = root)
164:     (lr : l.root = root) (mr : m.root = root) :
165:     eval (fun _ => root) (buildProgram x t l m) =
166:       ([(l.address,root),(m.address,root),(Fixed.nodeAddress root root,root)],
167:         Round47.replay x Provenance.empty.history (pairRun t l m root)) := by
168:   have le : {l with label := root, root := root} = l := by cases l; simp_all
169:   have me : {m with label := root, root := root} = m := by cases m; simp_all
170:   simp [buildProgram,eval,le,me]
171: 
172: /-- This is a source-width depth-one build, not a depth-zero or read-free
173: satisfier. Its only marker is the parent completion. The leaf inputs differ. -/
174: theorem source_build_satisfier (x : Public) (base : Leaf) :
175:     ∃ l m root,
176:       SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧ m.address ≠ l.address ∧
177:       (pairBuild l m root).valid x Provenance.empty.history (pairRun .C1 l m root)
178:         l.instanceId .C1 root 0 ∧
179:       RootsBody x Provenance.empty.history (pairRun .C1 l m root) ∧
180:       WellFormedTree x Provenance.empty.history (pairRun .C1 l m root) ∧
181:       Round49.WellFormedCommit x Provenance.empty.history (pairRun .C1 l m root) ∧
182:       eval (fun _ => root) (buildProgram x .C1 l m) =
183:         ([(l.address,root),(m.address,root),(Fixed.nodeAddress root root,root)],
184:           Round47.replay x Provenance.empty.history (pairRun .C1 l m root)) := by
185:   let root : State := fun _ => 3
186:   let l : Leaf := {base with root := root,position := 0,tag := treeTag .C1, payload := 0 :: List.replicate 479 0,label := root}
187:   let m : Leaf := {base with root := root,position := 1,tag := treeTag .C1, payload := 1 :: List.replicate 479 1,label := root}
188:   have different : m.address ≠ l.address := by
189:     intro eq
190:     have octet := congrArg (fun a : Bytes => a[2]?) eq
191:     change some (1 : Fin 256) = some 0 at octet
192:     exact (by decide : some (1 : Fin 256) ≠ some 0) octet
193:   refine ⟨l,m,root,?_,?_,different,?_,?_,?_,?_,?_⟩
194:   · exact ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
195:   · exact ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
196:   · exact pair_valid x .C1 l m root rfl rfl rfl rfl rfl different
197:   · exact equal_pair_roots x .C1 l m root rfl rfl
198:   · exact pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different
199:   · exact tree_implies_commit x _ _
200:       (pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different)
201:   · exact program_constant x .C1 l m root rfl rfl rfl rfl
202: 
203: #print axioms equal_pair_roots
204: #print axioms pair_roots_forces_left
205: #print axioms leaf_parent_inputs_differ
206: #print axioms pair_tree_wellformed
207: #print axioms tree_implies_commit
208: #print axioms program_constant
209: #print axioms source_build_satisfier
210: end AspisRR.Round86
211: end
```

## AspisRR86CompletedRoots

SHA256 6a3056ea992c49006214df10e082d91818517e4f6ae3f9158448214ae3167dc5

```lean
1: import AspisRR86RootsAudit
2: 
3: /-! CORRECTION of an honest-code premise, not a security-event change.
4: Only completed roots require validated owning reads. The fixed all-query
5: observer is UNCHANGED. Joint source-call satisfiability is round 87. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round86
9: open FS FS2 AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
12: open AspisRR.Repaired AspisRR.Operational
13: open PVSim.Round23 PVSim.Round23.Provenance
14: open AspisRR.VisitTrace Round50 Round84 Round85
15: attribute [local instance] Classical.propDecidable
16: 
17: /-- Completed roots, retaining the actual answer of the completed build.
18: Merely filtering values by BuiltRoot would make the old conclusion tautological.
19: RootRead additionally validates the root query and the answer it received. -/
20: def CompletedRootsBody (x : Public) (h : History) (r : SRun) : Prop :=
21:   ∀ root, Round54.BuiltRoot r root → Round54.RootRead x h r root
22: 
23: def RootsBuilt' {Seed : Type}
24:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
25:   ∀ seed x h H, CompletedRootsBody x h
26:     (eval (complete h.table H) (code seed x h)).2.privateRun
27: 
28: def HonestCodeWellFormed2' {Seed : Type}
29:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
30:   Round50.HonestCodeWellFormed code ∧ RootsBuilt' code
31: 
32: def HonestCodeWellFormed3' {Seed : Type}
33:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
34:   HonestCodeWellFormed2' code ∧ Round68.SavesStructured code
35: 
36: def HonestCodeWellFormed4' {Seed : Type}
37:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
38:   HonestCodeWellFormed3' code ∧ Round77.TranscriptChained code
39: 
40: def HonestRunsClassified' {Seed : Type}
41:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
42:   HonestCodeWellFormed4' code ∧ Round84.HonestReadsClassified code
43: 
44: /-- Unlike the old all-answer clause, the correction follows from the already
45: retained complete-build validity. No source conformance is assumed discharged. -/
46: theorem wellformed_completed (x : Public) (h : History) (r : SRun)
47:     (good : WellFormedTree x h r) : CompletedRootsBody x h r :=
48:   fun root built => Round54.built_root_read x h r root good built
49: 
50: theorem h2_corrected_iff {Seed : Type}
51:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) :
52:     HonestCodeWellFormed2' code ↔ Round50.HonestCodeWellFormed code := by
53:   constructor
54:   · exact And.left
55:   · intro good
56:     exact ⟨good,fun seed x h H => wellformed_completed x h _ (good seed x h H).2⟩
57: 
58: theorem old_h2_to_corrected {Seed : Type}
59:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
60:     (old : Round54.HonestCodeWellFormed2 code) : HonestCodeWellFormed2' code :=
61:   (h2_corrected_iff code).mpr old.1
62: 
63: /-- A completion annotation with no root query violates the corrected clause.
64: No claim that this malformed marker is a real client execution. -/
65: def badCompletion (id : CommitmentId) (root : State) : SRun :=
66:   ⟨[],[.treeBuilt id .C1 18 0 root],none⟩
67: 
68: theorem completed_violator (x : Public) (h : History) (id : CommitmentId) (root : State) :
69:     ¬ CompletedRootsBody x h (badCompletion id root) := by
70:   intro good
71:   obtain ⟨done,i,t,n,e,marker,reader⟩ := good root ⟨0,id,.C1,18,0,rfl⟩
72:   cases done with
73:   | zero =>
74:     have eq : id = i ∧ Tree.C1 = t ∧ 18 = n ∧ 0 = e ∧ root = root := by
75:       simpa [badCompletion,SRun.eventAt] using marker
76:     obtain ⟨rfl,rfl,rfl,rfl,_⟩ := eq
77:     rcases reader with leaf | node
78:     · omega
79:     · obtain ⟨level,le,re,a,b,v,p,c,o,_,hit,_⟩ := node
80:       simp [badCompletion,SRun.eventAt] at hit
81:   | succ done => simp [badCompletion,SRun.eventAt] at marker
82: 
83: /-- Cheap consumer recheck: read classification and retained build validity
84: suffice for the source-width first-leaf bridge. All other predicates retained. -/
85: theorem first_leaf_own_tree_corrected {Seed : Type}
86:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
87:     (good : HonestRunsClassified' code) (seed : Seed) (x : Public) (h : History)
88:     (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
89:     (width : SourceLeaf t target)
90:     (read : (eval (complete h.table H) (code seed x h)).1[i]? = some (target.address,v)) :
91:     let r := (eval (complete h.table H) (code seed x h)).2.privateRun
92:     ∃ (ownTree : Tree) (ownLeaf : Leaf) (n : Nat) (b : TreeBuild n) (done : Nat),
93:       SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧ v = ownLeaf.label ∧
94:       Round49.Saved r ownTree ownLeaf ∧ b.root = ownLeaf.root ∧
95:       b.valid x h r ownLeaf.instanceId ownTree ownLeaf.root 0 ∧ b.event < done ∧
96:       r.eventAt done = some (.treeBuilt ownLeaf.instanceId ownTree n b.event ownLeaf.root) ∧
97:       ∃ j, (j,ownLeaf) ∈ b.leaves := by
98:   obtain ⟨u,l,source,addr,label,saved⟩ :=
99:     Round84.leaf_read_saved code good.2 seed x h H i t target v width read
100:   obtain ⟨n,b,done,root,valid,prior,marker,mem⟩ :=
101:     saved_build x h _ (good.1.1.1.1 seed x h H).2 u l saved
102:   exact ⟨u,l,n,b,done,source,addr,label,saved,root,valid,prior,marker,mem⟩
103: 
104: #print axioms wellformed_completed
105: #print axioms h2_corrected_iff
106: #print axioms old_h2_to_corrected
107: #print axioms completed_violator
108: #print axioms first_leaf_own_tree_corrected
109: end AspisRR.Round86
110: end
```

## AspisRR86ProfileGuard

SHA256 c33f83eb379f898bb17658547cfa1d04aaae405e5d253f57d742a42edac5cadd

```lean
1: import AspisRR86CompletedRoots
2: 
3: /-! Symbolic completed-root guard with a complete binary source-width C1
4: build of height 18. This is NOT a joint honest-code-conjunction satisfier. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round86
8: open FS FS2 AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50 Round84 Round85
14: attribute [local instance] Classical.propDecidable
15: 
16: def uniformTable (root : State) (tab : Bytes → Option State) : Prop :=
17:   ∀ a, tab a = none ∨ tab a = some root
18: 
19: theorem uniform_answer (root : State) (tab : Bytes → Option State)
20:     (good : uniformTable root tab) (a : Bytes) : (tab a).getD root = root := by
21:   rcases good a with eq | eq <;> simp only [eq,Option.getD_none,Option.getD_some]
22: 
23: theorem uniform_install (root : State) (tab : Bytes → Option State)
24:     (good : uniformTable root tab) (a : Bytes) :
25:     uniformTable root (Repaired.completeEntry tab a root) := by
26:   intro b
27:   by_cases same : b = a
28:   · subst b
29:     right
30:     rcases good a with eq | eq <;> simp [Repaired.completeEntry,eq]
31:   · simpa only [Repaired.completeEntry,if_neg same] using good b
32: 
33: def uniformEvent (root : State) : SEvent → Prop
34:   | .ordinary _ => False
35:   | .commit _ _ answer _ _ _ => answer = root
36:   | .buildNode _ _ _ _ _ _ _ _ answer _ _ _ => answer = root
37:   | .treeBuilt _ _ _ _ answer => answer = root
38: 
39: theorem uniform_step (x : Public) (root : State) (s : Acc) (e : SEvent)
40:     (tab : uniformTable root s.table) (event : uniformEvent root e) :
41:     uniformTable root (sstep x s e).table := by
42:   cases e with
43:   | ordinary e => exact False.elim event
44:   | commit t l v p c o =>
45:     change v = root at event
46:     subst v
47:     simpa only [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,PVSim.Round23.step,
48:       eventReads,readOne,uniform_answer root s.table tab] using
49:       uniform_install root s.table tab (frameAddress x (.leaf l.tag l.payload l.salt))
50:   | buildNode id t n i le re a b v p c o =>
51:     change v = root at event
52:     subst v
53:     simpa only [sstep,SEvent.erase,List.foldl_cons,List.foldl_nil,PVSim.Round23.step,
54:       eventReads,readOne,uniform_answer root s.table tab] using
55:       uniform_install root s.table tab (frameAddress x (.node a b))
56:   | treeBuilt id t n e v => exact tab
57: 
58: theorem uniform_fold (x : Public) (root : State) (es : List SEvent) (s : Acc)
59:     (tab : uniformTable root s.table) (events : ∀ e ∈ es, uniformEvent root e) :
60:     uniformTable root (es.foldl (sstep x) s).table := by
61:   induction es generalizing s with
62:   | nil => exact tab
63:   | cons e es ih =>
64:     exact ih (sstep x s e) (uniform_step x root s e tab (events e (by simp)))
65:       (fun q mem => events q (List.mem_cons_of_mem e mem))
66: 
67: theorem uniform_received (x : Public) (root : State) (r : SRun)
68:     (events : ∀ e ∈ r.events, uniformEvent root e) (j : Nat) (a : Bytes) :
69:     receivedAt x Provenance.empty.history r j a root = root := by
70:   apply uniform_answer root _ _ a
71:   rw [List.foldl_flatMap]
72:   exact uniform_fold x root (r.events.take j) _ (fun _ => Or.inl rfl)
73:     (fun e mem => events e (List.mem_of_mem_take mem))
74: 
75: /-- Symbolic event count: never reduce a height-18 event list. -/
76: def buildSize : Nat → Nat
77:   | 0 => 1
78:   | n+1 => buildSize n + buildSize n + 1
79: 
80: def sourceProfileLeaf (base : Leaf) (root : State) (i : Nat) : Leaf :=
81:   {base with root := root,position := i,tag := treeTag .C1, payload := List.replicate 480 0,label := root}
82: 
83: theorem profile_leaf_source (base : Leaf) (root : State) (i : Nat) :
84:     SourceLeaf .C1 (sourceProfileLeaf base root i) :=
85:   ⟨rfl,by change (List.replicate 480 (0 : Fin 256)).length = 480; exact List.length_replicate⟩
86: 
87: /-- Postorder serialization, exact binary child pointers, source leaf widths.
88: Only the full build gets a completion marker. -/
89: def profileEvents (base : Leaf) (root : State) : Nat → Nat → Nat → List SEvent
90:   | 0, i, _ => [.commit .C1 (sourceProfileLeaf base root i) root false false (root,[])]
91:   | n+1, i, off =>
92:       profileEvents base root n (2*i) off ++
93:       profileEvents base root n (2*i+1) (off+buildSize n) ++
94:       [.buildNode base.instanceId .C1 n i (off+buildSize n-1)
95:         (off+buildSize n+buildSize n-1) root root root false false (root,[])]
96: 
97: def profileBuild (base : Leaf) (root : State) : (n : Nat) → Nat → Nat → TreeBuild n
98:   | 0, i, off => .leaf off (sourceProfileLeaf base root i)
99:   | n+1, i, off => .node (off+buildSize n+buildSize n)
100:       (profileBuild base root n (2*i) off)
101:       (profileBuild base root n (2*i+1) (off+buildSize n)) root
102: 
103: theorem profile_leaf_count (base : Leaf) (root : State) (n i off : Nat) :
104:     (profileBuild base root n i off).leaves.length = 2^n := by
105:   induction n generalizing i off with
106:   | zero => rfl
107:   | succ n ih =>
108:     simp only [profileBuild,TreeBuild.leaves,List.length_append,ih,pow_succ]
109:     omega
110: 
111: theorem profile_build_source (base : Leaf) (root : State) (n i off : Nat) :
112:     ∀ j l, (j,l) ∈ (profileBuild base root n i off).leaves → SourceLeaf .C1 l := by
113:   induction n generalizing i off with
114:   | zero =>
115:     intro j l mem
116:     have eq : (j,l) = (off,sourceProfileLeaf base root i) := by
117:       simpa only [profileBuild,TreeBuild.leaves,List.mem_singleton] using mem
118:     cases eq
119:     exact profile_leaf_source base root i
120:   | succ n ih =>
121:     intro j l mem
122:     rcases List.mem_append.mp mem with mem | mem
123:     · exact ih _ _ j l mem
124:     · exact ih _ _ j l mem
125: 
126: theorem profile_length (base : Leaf) (root : State) (n i off : Nat) :
127:     (profileEvents base root n i off).length = buildSize n := by
128:   induction n generalizing i off with
129:   | zero => rfl
130:   | succ n ih => simp only [profileEvents,List.length_append,List.length_singleton,ih,buildSize]
131: 
132: theorem profile_uniform (base : Leaf) (root : State) (n i off : Nat) :
133:     ∀ e ∈ profileEvents base root n i off, uniformEvent root e := by
134:   induction n generalizing i off with
135:   | zero =>
136:     intro e mem
137:     have eq : e = .commit .C1 (sourceProfileLeaf base root i) root false false (root,[]) := by
138:       simpa only [profileEvents,List.mem_singleton] using mem
139:     subst e; rfl
140:   | succ n ih =>
141:     intro e mem
142:     simp only [profileEvents,List.mem_append,List.mem_singleton] at mem
143:     rcases mem with (mem | mem) | eq
144:     · exact ih _ _ e mem
145:     · exact ih _ _ e mem
146:     · subst e; rfl
147: 
148: def profileRun (base : Leaf) (root : State) (n : Nat) : SRun :=
149:   ⟨[],profileEvents base root n 0 0 ++
150:     [.treeBuilt base.instanceId .C1 n (buildSize n-1) root],none⟩
151: 
152: theorem profile_marker (base : Leaf) (root : State) (n : Nat) :
153:     (profileRun base root n).eventAt (buildSize n) =
154:       some (.treeBuilt base.instanceId .C1 n (buildSize n-1) root) := by
155:   have hit : (profileEvents base root n 0 0 ++
156:       [.treeBuilt base.instanceId .C1 n (buildSize n-1) root])[
157:         (profileEvents base root n 0 0).length]? =
158:       some (.treeBuilt base.instanceId .C1 n (buildSize n-1) root) := by simp
159:   simpa only [profileRun,SRun.eventAt,profile_length] using hit
160: 
161: /-- Only marker values need validating; all generated marker operands are
162: root. Internal and leaf queries remain in the UNCHANGED drawn observer. -/
163: theorem profile_completed (x : Public) (base : Leaf) (root : State) (n : Nat) :
164:     CompletedRootsBody x Provenance.empty.history (profileRun base root (n+1)) := by
165:   have events : ∀ e ∈ (profileRun base root (n+1)).events, uniformEvent root e := by
166:     intro e mem
167:     rcases List.mem_append.mp mem with mem | mem
168:     · exact profile_uniform base root (n+1) 0 0 e mem
169:     · have eq := List.mem_singleton.mp mem
170:       subst e; rfl
171:   intro value built
172:   obtain ⟨done,id,t,height,re,marker⟩ := built
173:   have mem := List.mem_of_getElem? marker
174:   have rootEq : value = root := events _ mem
175:   subst value
176:   refine ⟨buildSize (n+1),base.instanceId,.C1,n+1,buildSize (n+1)-1,
177:     profile_marker base root (n+1),Or.inr ?_⟩
178:   let es := profileEvents base root n 0 0 ++ profileEvents base root n 1 (buildSize n)
179:   have len : es.length = buildSize n+buildSize n := by
180:     simp only [es,List.length_append,profile_length]
181:   have atNode : (profileRun base root (n+1)).eventAt (buildSize (n+1)-1) =
182:       some (.buildNode base.instanceId .C1 n 0 (buildSize n-1)
183:         (buildSize n+buildSize n-1) root root root false false (root,[])) := by
184:     have hit : (es ++ [.buildNode base.instanceId .C1 n 0 (buildSize n-1)
185:         (buildSize n+buildSize n-1) root root root false false (root,[])] ++
186:         [.treeBuilt base.instanceId .C1 (n+1) (buildSize (n+1)-1) root])[es.length]? =
187:       some (.buildNode base.instanceId .C1 n 0 (buildSize n-1)
188:         (buildSize n+buildSize n-1) root root root false false (root,[])) := by simp
189:     simpa only [profileRun,SRun.eventAt,profileEvents,es,buildSize,Nat.add_sub_cancel,
190:       Nat.zero_add,Nat.mul_zero,Nat.zero_add,Nat.add_zero,profile_length,List.length_append] using hit
191:   exact ⟨n,buildSize n-1,buildSize n+buildSize n-1,root,root,root,false,false,(root,[]),
192:     rfl,atNode,uniform_received x root _ events _ _⟩
193: 
194: /-- Height 18, C1 width 480+salt32, 2^18 leaves by binary recursion.
195: No large tree is evaluated and no whole-conjunction claim is made. -/
196: theorem height18_completed (x : Public) (base : Leaf) (root : State) :
197:     CompletedRootsBody x Provenance.empty.history (profileRun base root 18) :=
198:   profile_completed x base root 17
199: 
200: #print axioms uniform_answer
201: #print axioms uniform_install
202: #print axioms uniform_step
203: #print axioms uniform_fold
204: #print axioms uniform_received
205: #print axioms profile_leaf_source
206: #print axioms profile_leaf_count
207: #print axioms profile_build_source
208: #print axioms profile_length
209: #print axioms profile_uniform
210: #print axioms profile_marker
211: #print axioms profile_completed
212: #print axioms height18_completed
213: end AspisRR.Round86
214: end
```

## AspisRR86ConsumerCensus

SHA256 027d61084ef69384696a1234dc9dc8967e32d746a5fd8f997ebc9f6e71d17fb3

```lean
1: import AspisRR62RecoveryResidual
2: import AspisRR63MissingLabelBoundary
3: import AspisRR64MissingLabelSHA2
4: import AspisRR65AllOpeningCoverage
5: import AspisRR67DuplicateHonestLeaf
6: import AspisRR68SavesStructured
7: import AspisRR69AcceptedPositions
8: import AspisRR69DecodedPaths
9: import AspisRR69PositionInterface
10: import AspisRR69VisibleSave
11: import AspisRR70AcceptedCarrier
12: import AspisRR70CarrierTransport
13: import AspisRR71AcceptedCap
14: import AspisRR71HistoricalCap
15: import AspisRR71SourceEnvelope
16: import AspisRR72ChronologicalCandidates
17: import AspisRR72PriorCutAudit
18: import AspisRR73QueryOccurrences
19: import AspisRR73TranscriptQueries
20: import AspisRR75BindingAudit
21: import AspisRR75SamplerCharge
22: import AspisRR76PrefixSourceStop
23: import AspisRR77AcceptedPrefix
24: import AspisRR77ActualCalls
25: import AspisRR77CanonicalReads
26: import AspisRR77CanonicalRecorded
27: import AspisRR77CanonicalState
28: import AspisRR77ChainBinding
29: import AspisRR77ChainedGuard
30: import AspisRR77ChallengeBinding
31: import AspisRR77QueriedOrCollision
32: import AspisRR77QueryReceipts
33: import AspisRR77TranscriptChained
34: import AspisRR79FreshPrediction
35: import AspisRR79PublicationAudit
36: import AspisRR80DescentAudit
37: import AspisRR80Outside
38: import AspisRR81HonestChildAudit
39: import AspisRR82ReadClassificationAudit
40: import AspisRR83FrameOverlap
41: import AspisRR84HonestRunsClassified
42: import AspisRR84SourceWidths
43: import AspisRR85PublicationBoundary
44: import Lean
45: 
46: /-! Reproducible declaration dependency census; no new mathematical theorem. -/
47: open Lean
48: namespace AspisRR.Round86.Census
49: partial def rootPath (env : Environment) (declName : Name) (active : List Name) :
50:     StateM (Std.HashMap Name (Option (List Name))) (Option (List Name)) := do
51:   if declName == `AspisRR.Round54.RootsBuilt then return some [declName]
52:   if active.contains declName then return none
53:   if (declName.toString.splitOn "AspisRR.").length = 1 then return none
54:   if let some cached := (← get).get? declName then return cached
55:   let mut answer := none
56:   if let some ci := env.find? declName then
57:     let exprs := ci.type :: (ci.value? true).toList
58:     for expr in exprs do
59:       for dep in expr.getUsedConstants do
60:         if answer.isNone then
61:           if let some path ← rootPath env dep (declName :: active) then
62:             answer := some (declName :: path)
63:   modify (fun cache => cache.insert declName answer)
64:   return answer
65: 
66: run_cmd do
67:   let env ← getEnv
68:   let candidates := env.constants.toList.filter fun (declName,ci) =>
69:     match ci with
70:     | .thmInfo _ =>
71:       let parts := declName.toString.splitOn "."
72:       declName.toString.startsWith "AspisRR.Round" &&
73:         match ((parts[1]?.getD "").drop 5).toString.toNat? with
74:         | some n => 62 ≤ n && n ≤ 85
75:         | none => false
76:     | _ => false
77:   let sorted := candidates.toArray.qsort (fun a b => a.1.toString < b.1.toString)
78:   let mut cache := ({} : Std.HashMap Name (Option (List Name)))
79:   let mut total := 0
80:   let mut consumers := 0
81:   for (declName,_) in sorted do
82:     total := total + 1
83:     let (path,cache') := (rootPath env declName []).run cache
84:     cache := cache'
85:     if let some path := path then
86:       consumers := consumers + 1
87:       logInfo m!"CONSUMER {declName} | {String.intercalate " -> " (path.map Name.toString)}"
88:   logInfo m!"CENSUS theorems={total} consumers={consumers}"
89: end AspisRR.Round86.Census
```

## AspisRR86ConsumerRecheck

SHA256 6246135ea3ba38b74e845bb6e44f3803aad7db9ed8775fc64e6227859de064af

```lean
1: import AspisRR86CompletedRoots
2: import AspisRR77QueriedOrCollision
3: import AspisRR80DescentAudit
4: import AspisRR82ReadClassificationAudit
5: import AspisRR83FrameOverlap
6: 
7: /-! Cheap consumer rechecks only. Accepted-root consumers are not transported
8: backwards through the weakened honest premise. Joint satisfiability: round 87. -/
9: set_option autoImplicit false
10: noncomputable section
11: namespace AspisRR.Round86
12: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1 OraclePortStoredExperimentC4
13: open AspisRR.Round51
14: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
15: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
16: open AspisRR.Repaired AspisRR.Operational
17: open PVSim.Round23 PVSim.Round23.Provenance
18: open AspisRR.VisitTrace Round50 Round77 Round84 Round85
19: attribute [local instance] Classical.propDecidable
20: 
21: theorem old_h3_to_corrected {Seed : Type}
22:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
23:     (old : Round68.HonestCodeWellFormed3 code) : HonestCodeWellFormed3' code :=
24:   ⟨old_h2_to_corrected code old.1,old.2⟩
25: 
26: theorem old_h4_to_corrected {Seed : Type}
27:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
28:     (old : Round77.HonestCodeWellFormed4 code) : HonestCodeWellFormed4' code :=
29:   ⟨old_h3_to_corrected code old.1,old.2⟩
30: 
31: theorem old_classified_to_corrected {Seed : Type}
32:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
33:     (old : Round84.HonestRunsClassified code) : HonestRunsClassified' code :=
34:   ⟨old_h4_to_corrected code old.1,old.2⟩
35: 
36: theorem observer_code_wellformed_corrected (l : Leaf) :
37:     HonestCodeWellFormed2' (Round67.observerCode l) :=
38:   old_h2_to_corrected _ (Round67.observer_code_wellformed l)
39: 
40: theorem empty_h3_corrected : HonestCodeWellFormed3' Round49.emptyCode :=
41:   old_h3_to_corrected _ Round68.honest_satisfier
42: 
43: theorem old_honest_allows_corrected (s : State) :
44:     HonestCodeWellFormed3' (Round76.unprefixedCode s) :=
45:   old_h3_to_corrected _ (Round76.old_honest_allows s)
46: 
47: theorem chained_satisfier_corrected (c1 : State) (payload : Nat → Bytes) :
48:     HonestCodeWellFormed4' (Round77.chainedCode c1 payload) :=
49:   old_h4_to_corrected _ (Round77.chained_satisfier c1 payload)
50: 
51: theorem unprefixed_violator_corrected (x : Public) (s : State) :
52:     ¬ HonestCodeWellFormed4' (Round76.unprefixedCode s) := by
53:   intro good
54:   apply Round76.code_violator x s
55:   intro seed y h H
56:   exact Round77.chained_implies_row0 y _ (good.2 seed y h H)
57: 
58: theorem independence_diagnostic_corrected :
59:     HonestCodeWellFormed4' Round49.emptyCode ∧
60:       ¬ Round80.SamplerProverIndependent (id : Bool → Bool) id :=
61:   ⟨old_h4_to_corrected _ Round80.honest_predicate_does_not_supply_independence.1,
62:     Round80.independence_violator⟩
63: 
64: theorem opening_honest_corrected (l : Leaf) :
65:     HonestCodeWellFormed4' (Round81.openingCode l) :=
66:   old_h4_to_corrected _ (Round81.opening_honest l)
67: 
68: theorem ghost_not_h4_corrected (x : Public) (l : Leaf) :
69:     ¬ HonestCodeWellFormed4' (Round82.ghostCode l) := by
70:   intro good
71:   have tree := (good.1.1.1 () x Provenance.empty.history (fun _ => l.label)).2
72:   obtain ⟨b,eventEq,_,valid,_⟩ := tree.2.2 0 l.instanceId .C1 1 0 l.root rfl
73:   cases b with
74:   | node j left right value =>
75:     change j = 0 at eventEq
76:     subst j
77:     obtain ⟨_,_,⟨v,p,c,o,hit,_⟩,_,_⟩ := valid
78:     simp [Round82.ghostCode,eval,Round47.replay,Round82.ghostRun,SRun.eventAt] at hit
79: 
80: theorem classification_alone_insufficient_corrected {K : Type} (x : Public) (l : Leaf)
81:     (R : Public → History → JointCall SRun → List (Bytes × State) →
82:       Nat → Bytes → State → K → Prop) :
83:     ¬ (∀ code : Unit → Public → History → Program Bytes State (JointCall SRun),
84:       Round82.EveryReadExactlyOne code R → HonestCodeWellFormed4' code) := by
85:   intro implies
86:   exact ghost_not_h4_corrected x l
87:     (implies (Round82.ghostCode l) (Round82.ghost_classified l R))
88: 
89: theorem prefix_h4_corrected (root : State) :
90:     HonestCodeWellFormed4' (Round83.prefixCode root) :=
91:   old_h4_to_corrected _ (Round83.prefix_h4 root)
92: 
93: theorem retained_h4_corrected {Seed : Type}
94:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
95:     (good : HonestRunsClassified' code) : HonestCodeWellFormed4' code := good.1
96: 
97: theorem nonempty_satisfier_corrected : HonestRunsClassified' Round84.satisfierCode :=
98:   old_classified_to_corrected _ Round84.nonempty_satisfier
99: 
100: theorem opening_violator_corrected (x : Public) (t : Tree) (l : Leaf)
101:     (width : SourceLeaf t l) :
102:     HonestCodeWellFormed4' (Round81.openingCode l) ∧
103:       ¬ HonestRunsClassified' (Round81.openingCode l) := by
104:   refine ⟨opening_honest_corrected l,?_⟩
105:   intro good
106:   obtain ⟨u,q,_,_,_,saved⟩ := Round84.leaf_read_saved (Round81.openingCode l)
107:     good.2 () x Provenance.empty.history (fun _ => l.label) 0 t l l.label width rfl
108:   simp [Round81.openingCode,eval,Round47.replay,Round81.openingRun,Round49.Saved] at saved
109: 
110: theorem queried_or_collision_corrected (H : Bytes → State) (iv : State) (n c Q : Nat)
111:     (sample : Nat → Fin n → Program Bytes State Public)
112:     (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
113:     (provider : ChronologicalProviderFixed n c code)
114:     (honest : HonestCodeWellFormed4' code)
115:     (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
116:     let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩
117:     let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
118:     let r := eval H (VisitTrace.erase T)
119:     (∀ K, FS.firstReads (fun _ => none) (eval K (VisitTrace.erase T)).1 ≤ Q) →
120:     r.2.2 = true →
121:     ∀ (v : Invocation SRun), v ∈ (VisitTrace.run H T).2.2.2 →
122:     ∀ (d : Nat), d < 8 → ∀ (i : Nat) (answer : State),
123:       v.call.log[i]? = some (actualQueryInput D H r.2.1.forgery d,answer) →
124:       r.2.1.forgery.statement ∈ r.2.1.queried ∨ BinCombinedMerkleCollision.Coll iv Q r := by
125:   intro G T r budget accepted v member d hd i answer read
126:   have projection := VisitTrace.run_projection H T
127:   have whole : (VisitTrace.run H T).1 = r.1 := congrArg Prod.fst projection
128:   have output : (VisitTrace.run H T).2.1 = r.2 := congrArg Prod.snd projection
129:   have initialAgree : TableAgrees H (fun _ : Bytes => (none : Option State)) := by
130:     intro a w hit; cases hit
131:   have named := named_experiment H D AspisR33.dV_aspisR33 G []
132:     (named_game H sample code nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩)
133:   have served := named_member H (fun o : Outcome × Bool => o.1.queried) [] T named v member
134:   rw [output] at served
135:   have executed := executed_experiment H code D AspisR33.dV_aspisR33 G
136:     (executed_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
137:   obtain ⟨seed,agree,callEq,logEq⟩ := executed_member H code T executed v member
138:   have chained := honest.2 seed v.publicInput v.history H
139:   rw [complete_agrees H v.history.table agree,logEq] at chained
140:   let s := queryState D H r.2.1.forgery.statement r.2.1.forgery.proof
141:     (queryPayload r.2.1.forgery.proof) d
142:   change v.call.log[i]? = some (Fixed.challengeInput s,answer) at read
143:   obtain ⟨c2,q,m,k,phase,earlier,rightChain⟩ := chained i s answer read
144:   have aligned := aligned_experiment H D AspisR33.dV_aspisR33 G []
145:     (aligned_game H n c sample code provider nc pc adv 0 [] [] 0 ⟨(fun _ => none),[],[]⟩ initialAgree)
146:   have split := invocation_decomposition H T [] aligned v member
147:   have rightMem : ∀ av ∈ v.call.log, av ∈ r.1 := by
148:     intro av mem
149:     rw [← whole]
150:     have eq : (VisitTrace.run H T).1 = v.history.log ++ v.call.log ++ v.after := by
151:       simpa only [List.nil_append] using split
152:     rw [eq]
153:     simp only [List.mem_append]
154:     exact Or.inl (Or.inr mem)
155:   let P := VisitTrace.erase G
156:   let F := forgeryProgram P
157:   have runEq : r = eval H (AspisRR.experiment D AspisR33.dV_aspisR33 P) := by
158:     change eval H (VisitTrace.erase (VisitTrace.experiment D AspisR33.dV_aspisR33 G)) = _
159:     rw [VisitTrace.erase_experiment]
160:   have full : AspisR33.Run.run40 D F H = (r.1,(r.2.1.forgery,r.2.2)) := by
161:     rw [accepted_projection]
162:     rw [← runEq]
163:   have outcome : r.2.1 = (eval H P).2 := by
164:     rw [runEq]
165:     simp only [AspisRR.experiment,eval_bind,eval]
166:   have inputEq : AspisR33.Run.input F H = r.2.1.forgery := by
167:     simp only [AspisR33.Run.input,F,forgeryProgram,eval_bind,eval]
168:     rw [← outcome]
169:   have accept40 : (AspisR33.Run.run40 D F H).2.2 = true := by
170:     rw [full]; exact accepted
171:   obtain ⟨c1,p,leftMem,operandEq⟩ := accepted_query_receipts D F H accept40 d (by omega)
172:   rw [full,inputEq] at leftMem
173:   rw [inputEq] at operandEq
174:   have consistent : ∀ av ∈ r.1, av.2 = H av.1 := FS.eval_consistent H _
175:   have leftChain := build_chain H r.2.1.forgery.statement c1 p (64+d) (by omega)
176:   have same : Fixed.challengeInput (buildState H r.2.1.forgery.statement c1 p (64+d)) =
177:       Fixed.challengeInput s := operandEq.symm
178:   have bound := query_binding iv Q H r consistent (budget H)
179:     r.2.1.forgery.statement v.publicInput
180:     (buildLog H r.2.1.forgery.statement c1 p (64+d)) v.call.log
181:     leftMem rightMem c1 c2 p q d (64+d) k m
182:     (buildState H r.2.1.forgery.statement c1 p (64+d)) s
183:     (by omega) leftChain rightChain phase same
184:   rcases bound with statements | collision
185:   · left
186:     rw [statements]
187:     exact served
188:   · exact Or.inr collision
189: 
190: 
191: /-- Strict correction: a complete source-width tree can satisfy the new
192: completed-root clause while failing the old all-answer clause. -/
193: theorem source_width_correction_separates (x : Public) (base : Leaf) :
194:     ∃ l m root, SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
195:       WellFormedTree x Provenance.empty.history (pairRun .C1 l m root) ∧
196:       CompletedRootsBody x Provenance.empty.history (pairRun .C1 l m root) ∧
197:       ¬ RootsBody x Provenance.empty.history (pairRun .C1 l m root) := by
198:   let root : State := fun _ => 3
199:   let l : Leaf := {base with root := root,position := 0,tag := treeTag .C1, payload := 0 :: List.replicate 479 0,label := fun _ => 1}
200:   let m : Leaf := {base with root := root,position := 1,tag := treeTag .C1, payload := 1 :: List.replicate 479 1,label := fun _ => 2}
201:   have different : m.address ≠ l.address := by
202:     intro eq
203:     have octet := congrArg (fun a : Bytes => a[2]?) eq
204:     change some (1 : Fin 256) = some 0 at octet
205:     exact (by decide : some (1 : Fin 256) ≠ some 0) octet
206:   have outputs : l.label ≠ root := by
207:     intro eq
208:     have byte := congrFun eq 0
209:     change (1 : Fin 256) = 3 at byte
210:     exact (by decide : (1 : Fin 256) ≠ 3) byte
211:   have tree := pair_tree_wellformed x .C1 l m root rfl rfl rfl rfl rfl different
212:   refine ⟨l,m,root,?_,?_,tree,wellformed_completed x _ _ tree,?_⟩
213:   · exact ⟨rfl,by change (0 :: List.replicate 479 (0 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
214:   · exact ⟨rfl,by change (1 :: List.replicate 479 (1 : Fin 256)).length = 480; rw [List.length_cons,List.length_replicate]⟩
215:   · exact pair_fails_roots_body x .C1 l m root outputs
216: 
217: #print axioms old_h3_to_corrected
218: #print axioms old_h4_to_corrected
219: #print axioms old_classified_to_corrected
220: #print axioms observer_code_wellformed_corrected
221: #print axioms empty_h3_corrected
222: #print axioms old_honest_allows_corrected
223: #print axioms chained_satisfier_corrected
224: #print axioms unprefixed_violator_corrected
225: #print axioms independence_diagnostic_corrected
226: #print axioms opening_honest_corrected
227: #print axioms ghost_not_h4_corrected
228: #print axioms classification_alone_insufficient_corrected
229: #print axioms prefix_h4_corrected
230: #print axioms retained_h4_corrected
231: #print axioms nonempty_satisfier_corrected
232: #print axioms opening_violator_corrected
233: #print axioms queried_or_collision_corrected
234: #print axioms source_width_correction_separates
235: end AspisRR.Round86
236: end
```
