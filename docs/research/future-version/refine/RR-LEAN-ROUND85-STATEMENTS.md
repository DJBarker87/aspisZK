# Round 85 full statements and proofs

SHA256 c47defa7c824620153fd22bcbc0668d8c70a12550b5fb439c019d712df6ae61d

```lean
1: import AspisRR84HonestRunsClassified
2: 
3: /-! Audit before composing the unmatched-root route. These are exact byte
4: and observer facts; no accepted-root inclusion or client conformance claim. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round85
8: open FS FS2 AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50 Round84
14: attribute [local instance] Classical.propDecidable
15: 
16: /-- The outer binding is wholly determined by the public operands. Its
17: length is 30 + |PB| + 1 + 81; no transcript state or private seed is read. -/
18: theorem public_binding_length (x : Public) (variant : Fin 256) (digest nonce : State) :
19:     (Fixed.precommitAddress x variant digest nonce).length = 112 + x.pubBytes.length := by
20:   simp [Fixed.precommitAddress, Fixed.contextBytes, bytes_length]
21:   omega
22: 
23: /-- SourcePublic supplies the serialization's divisibility by four. This
24: excludes BOTH absorb families, even when the first 32 bytes equal a state.
25: No fresh-answer event or probabilistic assertion is needed for this pair. -/
26: theorem public_binding_not_absorb (x : Public) (pub : SourcePublic x)
27:     (variant : Fin 256) (digest nonce : State) (s : State) (row n : Nat)
28:     (tag : Fin 256) (payload : Bytes) (width : payload.length = n) :
29:     (semanticShape row = some (tag,n) →
30:       Fixed.precommitAddress x variant digest nonce ≠
31:         Fixed.semanticAbsorbAddress s row tag payload) ∧
32:     (openingWidth row = some n →
33:       Fixed.precommitAddress x variant digest nonce ≠
34:         Fixed.openingAbsorbAddress s row payload) := by
35:   constructor
36:   · intro shape eq
37:     have len := congrArg List.length eq
38:     have multiple := semantic_multiple row n tag shape
39:     rw [public_binding_length] at len
40:     simp [Fixed.semanticAbsorbAddress, RawTranscriptFrameBytes.absorb,
41:       RawTranscriptFrameBytes.lengthBytes, bytes_length, width] at len
42:     have publicMultiple := pub.1
43:     omega
44:   · intro shape eq
45:     have len := congrArg List.length eq
46:     have multiple := opening_multiple row n shape
47:     rw [public_binding_length] at len
48:     simp [Fixed.openingAbsorbAddress, RawTranscriptFrameBytes.absorb,
49:       RawTranscriptFrameBytes.lengthBytes, bytes_length, width] at len
50:     have publicMultiple := pub.1
51:     omega
52: 
53: /-- A minimal ordinary complete binary build: two structured leaf queries,
54: one parent query, then the parent's completion marker. All other fields are
55: execution data. The parent and both leaves retain the same instance. -/
56: def pairRun (t : Tree) (l m : Leaf) (root : State) : SRun :=
57:   ⟨[], [.commit t l l.label false false (l.label,[]),
58:     .commit t m m.label false false (m.label,[]),
59:     .buildNode l.instanceId t 0 0 0 1 l.label m.label root false false (root,[]),
60:     .treeBuilt l.instanceId t 1 2 root], none⟩
61: 
62: def pairBuild (l m : Leaf) (root : State) : TreeBuild 1 :=
63:   .node 2 (.leaf 0 l) (.leaf 1 m) root
64: 
65: /-- This is the existing TreeBuild.valid, not a replacement shape predicate.
66: The inequality excludes a cache hit of the right leaf at the left input. -/
67: theorem pair_valid (x : Public) (t : Tree) (l m : Leaf) (root : State)
68:     (leftRoot : l.root = root) (rightRoot : m.root = root)
69:     (sameId : m.instanceId = l.instanceId)
70:     (leftPosition : l.position = 0) (rightPosition : m.position = 1)
71:     (different : m.address ≠ l.address) :
72:     (pairBuild l m root).valid x Provenance.empty.history (pairRun t l m root)
73:       l.instanceId t root 0 := by
74:   have leftNode : Fixed.nodeAddress l.label m.label ≠ l.address := by
75:     intro eq
76:     have head := congrArg List.head? eq
77:     simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
78:       BinMerkle32Leaf.leafInput] at head
79:   have rightNode : Fixed.nodeAddress l.label m.label ≠ m.address := by
80:     intro eq
81:     have head := congrArg List.head? eq
82:     simp [Fixed.nodeAddress,Leaf.address,Fixed.saltedLeafAddress,
83:       BinMerkle32Leaf.leafInput] at head
84:   refine ⟨by change 0 < 2; omega,by change 1 < 2; omega,?_,?_,?_⟩
85:   · refine ⟨root,false,false,(root,[]),rfl,?_⟩
86:     simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
87:       Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,
88:       TreeBuild.root,Leaf.address] at leftNode rightNode ⊢
89:     simp only [leftNode,rightNode,ite_false,Option.getD_none]
90:   · exact ⟨rfl,leftRoot,leftPosition,l.label,false,false,(l.label,[]),rfl,rfl⟩
91:   · refine ⟨sameId,rightRoot,rightPosition,m.label,false,false,(m.label,[]),rfl,?_⟩
92:     simp [receivedAt,pairRun,SEvent.erase,PVSim.Round23.step,readOne,eventReads,
93:       Provenance.empty,Repaired.frameAddress,Repaired.completeEntry,Leaf.address] at different ⊢
94:     simp only [different,ite_false,Option.getD_none]
95: 
96: /-- The fixed drawn observer treats the first LEAF answer as a root. This
97: holds at every leaf width, including every Round84 source-shaped leaf. -/
98: theorem leaf_answer_drawn (x : Public) (t : Tree) (l m : Leaf) (root : State) :
99:     l.label ∈ (Round47.drawn x Provenance.empty.history
100:       (Round47.replay x Provenance.empty.history (pairRun t l m root))).roots := by
101:   simp [Round47.drawn,Round47.eraseCall,Round47.replay,PVSim.Round23.replay,
102:     PVSim.Round23.drawn,drawData,receivedRoots,pairRun,SRun.erase,SEvent.erase,
103:     Provenance.empty]
104: 
105: /-- The actual run has only the parent completion. Hence the per-call body
106: of RootsBuilt fails whenever the left answer differs from the parent answer.
107: This is an observer/conformance diagnostic, not a counterexample to the full
108: accepted context under HonestRunsClassified, which retains RootsBuilt. -/
109: theorem pair_fails_roots_body (x : Public) (t : Tree) (l m : Leaf) (root : State)
110:     (different : l.label ≠ root) :
111:     ¬ (∀ value ∈ (Round47.drawn x Provenance.empty.history
112:       (Round47.replay x Provenance.empty.history (pairRun t l m root))).roots,
113:       Round54.BuiltRoot (pairRun t l m root) value) := by
114:   intro good
115:   obtain ⟨done,id,u,height,event,hit⟩ := good l.label (leaf_answer_drawn x t l m root)
116:   cases done with
117:   | zero => simp [pairRun,SRun.eventAt] at hit
118:   | succ done => cases done with
119:     | zero => simp [pairRun,SRun.eventAt] at hit
120:     | succ done => cases done with
121:       | zero => simp [pairRun,SRun.eventAt] at hit
122:       | succ done => cases done with
123:         | zero =>
124:           have eq : l.instanceId = id ∧ t = u ∧ 1 = height ∧ 2 = event ∧
125:               root = l.label := by
126:             simpa [pairRun,SRun.eventAt] using hit
127:           exact different eq.2.2.2.2.symm
128:         | succ done => simp [pairRun,SRun.eventAt] at hit
129: 
130: /-- No free shape or inequality premise is needed for the diagnostic domain.
131: Both leaves have the exact C1 width and tag. Depth one is a local model test,
132: not an accepted height-18 execution or a counterexample to the final theorem. -/
133: theorem source_pair_exists (x : Public) (base : Leaf) :
134:     ∃ l m root, SourceLeaf .C1 l ∧ SourceLeaf .C1 m ∧
135:       (pairBuild l m root).valid x Provenance.empty.history (pairRun .C1 l m root)
136:         l.instanceId .C1 root 0 ∧
137:       ¬ (∀ value ∈ (Round47.drawn x Provenance.empty.history
138:         (Round47.replay x Provenance.empty.history (pairRun .C1 l m root))).roots,
139:         Round54.BuiltRoot (pairRun .C1 l m root) value) := by
140:   let root : State := fun _ => 3
141:   let l : Leaf := { base with root := root, position := 0, tag := treeTag .C1, payload := 0 :: List.replicate 479 0, label := fun _ => 1 }
142:   let m : Leaf := { base with root := root, position := 1, tag := treeTag .C1, payload := 1 :: List.replicate 479 1, label := fun _ => 2 }
143:   have different : m.address ≠ l.address := by
144:     intro eq
145:     have octet := congrArg (fun a : Bytes => a[2]?) eq
146:     change some (1 : Fin 256) = some 0 at octet
147:     exact (by decide : some (1 : Fin 256) ≠ some 0) octet
148:   have outputDifferent : l.label ≠ root := by
149:     intro eq
150:     have byte := congrFun eq 0
151:     change (1 : Fin 256) = 3 at byte
152:     exact (by decide : (1 : Fin 256) ≠ 3) byte
153:   refine ⟨l,m,root,?_,?_,?_,pair_fails_roots_body x .C1 l m root outputDifferent⟩
154:   · refine ⟨rfl,?_⟩
155:     change (0 :: List.replicate 479 (0 : Fin 256)).length = 480
156:     rw [List.length_cons,List.length_replicate]
157:   · refine ⟨rfl,?_⟩
158:     change (1 :: List.replicate 479 (1 : Fin 256)).length = 480
159:     rw [List.length_cons,List.length_replicate]
160:   · exact pair_valid x .C1 l m root rfl rfl rfl rfl rfl different
161: 
162: #print axioms public_binding_length
163: #print axioms public_binding_not_absorb
164: #print axioms pair_valid
165: #print axioms leaf_answer_drawn
166: #print axioms pair_fails_roots_body
167: #print axioms source_pair_exists
168: end AspisRR.Round85
169: end
```
