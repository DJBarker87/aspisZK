# Round 84 full statements and numbered source

Authored-model results only; no Rust conformance or security bound.

## AspisRR84HonestRunsClassified.lean

SHA256 fb594841c9d0c68ed83f9405005fb9aa433b68d9b07fc027fd2a8f1331cb8e99

```lean
1: import AspisRR84SourceWidths
2: 
3: /-! The authorized conjunction. All predicates constrain the same evaluated
4: call, including cache hits and rejected calls. Client conformance is open. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round84
8: open FS FS2 AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50
14: attribute [local instance] Classical.propDecidable
15: 
16: /-- The chain stores framed messages, not raw source payloads. -/
17: def SourcePayloads (payload : Nat → Bytes) : Prop :=
18:   (∀ row tag n, semanticShape row = some (tag,n) →
19:     ∃ raw : Bytes, raw.length = n ∧ payload row =
20:       [tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ raw) ∧
21:   (∀ row n, openingWidth row = some n →
22:     ∃ raw : Bytes, raw.length = n ∧ payload row =
23:       RawTranscriptFrameBytes.lengthBytes n ++ raw)
24: 
25: /-- Read-position witnesses use RECEIVED predecessor values in this log.
26: No oracle-output prefix restriction or collision exclusion is assumed. -/
27: def OwnTranscript (x : Public) (call : JointCall SRun) (log : List (Bytes × State))
28:     (i : Nat) (a : Bytes) (v : State) : Prop :=
29:   ∃ c1 payload n, SourcePayloads payload ∧
30:     (∃ done id height rootEvent, call.privateRun.eventAt done =
31:       some (.treeBuilt id .C1 height rootEvent c1)) ∧
32:     (Round77.ChainAt x log c1 payload n i v ∨
33:       ∃ j s, Round77.ChallengePhase n ∧ j < i ∧
34:         Round77.ChainAt x log c1 payload n j s ∧ a = Fixed.challengeInput s)
35: 
36: /-- A source-kind relation. R1 is a structured commit, R2 an indexed build
37: node; H4 supplies their complete valid tree. Private derivation contents are
38: an overapproximation: byte tags/widths are fixed, cryptographic provenance
39: and actual Rust execution attachment remain source conformance. -/
40: def ReadOfKind (x : Public) (h : History) (call : JointCall SRun)
41:     (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State)
42:     (kind : Kind) : Prop :=
43:   Frame x kind a ∧ match kind with
44:   | .leaf => ∃ t l, SourceLeaf t l ∧ a = l.address ∧ v = l.label ∧
45:       Round49.Saved call.privateRun t l
46:   | .node => ∃ j id t level index le re left right answer pole commit origin,
47:       call.privateRun.eventAt j = some
48:         (.buildNode id t level index le re left right answer pole commit origin) ∧
49:       a = Fixed.nodeAddress left right ∧
50:       receivedAt x h call.privateRun j a answer = v
51:   | .initial | .reseed | .semantic | .opening | .squeeze | .advance =>
52:       OwnTranscript x call log i a v
53:   | .tagged | .publicDigest | .binding => True
54: 
55: def HonestReadsClassified {Seed : Type}
56:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
57:   Round82.EveryReadExactlyOne code ReadOfKind
58: 
59: def HonestRunsClassified {Seed : Type}
60:     (code : Seed → Public → History → Program Bytes State (JointCall SRun)) : Prop :=
61:   Round77.HonestCodeWellFormed4 code ∧ HonestReadsClassified code
62: 
63: /-- Nothing is lost from the retained structural premise. -/
64: theorem retained_h4 {Seed : Type}
65:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
66:     (good : HonestRunsClassified code) : Round77.HonestCodeWellFormed4 code := good.1
67: 
68: /-- Existence already gives uniqueness by source frame separation, including
69: private/transcript pairs. This does not impose uniqueness of same-kind reads. -/
70: theorem read_kind_unique (x : Public) (h : History) (call : JointCall SRun)
71:     (log : List (Bytes × State)) (i : Nat) (a : Bytes) (v : State) (k j : Kind)
72:     (hk : ReadOfKind x h call log i a v k) (hj : ReadOfKind x h call log i a v j) :
73:     k = j := signatures_separate k j a (frame_signature hk.1) (frame_signature hj.1)
74: 
75: /-- Stronger than first-read routing: EVERY source-width leaf-address read
76: is an own structured save, even if it received a cached answer. No claim of
77: identity with the queried target's instance follows from byte equality. -/
78: theorem leaf_read_saved {Seed : Type}
79:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
80:     (good : HonestReadsClassified code) (seed : Seed) (x : Public) (h : History)
81:     (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
82:     (width : SourceLeaf t target)
83:     (read : (eval (complete h.table H) (code seed x h)).1[i]? =
84:       some (target.address,v)) :
85:     ∃ ownTree ownLeaf, SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧
86:       v = ownLeaf.label ∧
87:       Round49.Saved (eval (complete h.table H) (code seed x h)).2.privateRun ownTree ownLeaf := by
88:   obtain ⟨kind,classified,_⟩ := good seed x h H i target.address v read
89:   have eq := signatures_separate kind .leaf target.address
90:     (frame_signature classified.1) (frame_signature (Frame.leaf (x := x) t target width))
91:   subst kind
92:   exact classified.2
93: 
94: /-- The first-read bridge to the actual returned call's complete structured
95: tree, including its instance, statement, history, received labels and marker.
96: The target width is the brief's source-leaf domain, not a five-byte generic
97: leaf frame. The stronger preceding theorem makes the firstness premise moot. -/
98: theorem first_leaf_own_tree {Seed : Type}
99:     (code : Seed → Public → History → Program Bytes State (JointCall SRun))
100:     (good : HonestRunsClassified code) (seed : Seed) (x : Public) (h : History)
101:     (H : Bytes → State) (i : Nat) (t : Tree) (target : Leaf) (v : State)
102:     (width : SourceLeaf t target)
103:     (read : (eval (complete h.table H) (code seed x h)).1[i]? =
104:       some (target.address,v))
105:     (_first : ∀ q ∈ (eval (complete h.table H) (code seed x h)).1.take i,
106:       q.1 ≠ target.address) :
107:     let r := (eval (complete h.table H) (code seed x h)).2.privateRun
108:     ∃ (ownTree : Tree) (ownLeaf : Leaf) (n : Nat) (b : TreeBuild n) (done : Nat),
109:       SourceLeaf ownTree ownLeaf ∧ target.address = ownLeaf.address ∧ v = ownLeaf.label ∧
110:       Round49.Saved r ownTree ownLeaf ∧ b.root = ownLeaf.root ∧
111:       b.valid x h r ownLeaf.instanceId ownTree ownLeaf.root 0 ∧ b.event < done ∧
112:       r.eventAt done = some (.treeBuilt ownLeaf.instanceId ownTree n b.event ownLeaf.root) ∧
113:       ∃ j, (j,ownLeaf) ∈ b.leaves := by
114:   obtain ⟨u,l,source,addr,label,saved⟩ := leaf_read_saved code good.2 seed x h H i t target v width read
115:   obtain ⟨n,b,done,root,valid,prior,marker,mem⟩ :=
116:     saved_build x h _ (good.1.1.1.1 seed x h H).2 u l saved
117:   exact ⟨u,l,n,b,done,source,addr,label,saved,root,valid,prior,marker,mem⟩
118: 
119: /-- Round81's exact code, instantiated at any source-shaped leaf, remains
120: H4 but fails the new read clause. No acceptance or adversarial claim. -/
121: theorem opening_violator (x : Public) (t : Tree) (l : Leaf) (width : SourceLeaf t l) :
122:     Round77.HonestCodeWellFormed4 (Round81.openingCode l) ∧
123:       ¬ HonestRunsClassified (Round81.openingCode l) := by
124:   refine ⟨Round81.opening_honest l,?_⟩
125:   intro good
126:   obtain ⟨u,q,_,_,_,saved⟩ := leaf_read_saved (Round81.openingCode l) good.2 () x
127:     Provenance.empty.history (fun _ => l.label) 0 t l l.label width rfl
128:   simp [Round81.openingCode,eval,Round47.replay,Round81.openingRun,Round49.Saved] at saved
129: 
130: /-- A real nonempty read: the fixed mask-expansion tag, seed32 and counter8.
131: There is no fake tree marker. This guards satisfiability for every x/history. -/
132: def satisfierAddress : Bytes := privateTag 4 ++ List.replicate 40 0
133: 
134: def satisfierCode : Unit → Public → History → Program Bytes State (JointCall SRun) :=
135:   fun _ x h => .ask satisfierAddress fun _ => .done (Round47.replay x h ⟨[],[],none⟩)
136: 
137: theorem nonempty_satisfier : HonestRunsClassified satisfierCode := by
138:   constructor
139:   · constructor
140:     · refine ⟨⟨?_,?_⟩,?_⟩
141:       · intro seed x h H
142:         simpa [satisfierCode,Round49.emptyCode,eval] using Round54.honest_satisfier.1 seed x h H
143:       · intro seed x h H
144:         simpa [satisfierCode,Round49.emptyCode,eval] using Round54.honest_satisfier.2 seed x h H
145:       · intro seed x h H
146:         simpa [satisfierCode,Round49.emptyCode,eval] using Round68.honest_satisfier.2 seed x h H
147:     · intro seed x h H i s v hit
148:       cases i with
149:       | zero =>
150:         have len := congrArg List.length (congrArg Prod.fst (Option.some.inj hit))
151:         simp [satisfierCode,eval,satisfierAddress,privateTag,Fixed.challengeInput,bytes_length] at len
152:       | succ i => simp [satisfierCode,eval] at hit
153:   · intro seed x h H i a v
154:     dsimp only
155:     intro hit
156:     cases i with
157:     | zero =>
158:       have eq := Option.some.inj hit
159:       have addr : satisfierAddress = a := congrArg Prod.fst eq
160:       subst a
161:       refine ⟨.tagged,⟨Frame.tagged 4 (List.replicate 40 0) (by rfl),True.intro⟩,?_⟩
162:       intro k hk
163:       exact read_kind_unique x h _ _ 0 satisfierAddress v k .tagged hk
164:         ⟨Frame.tagged 4 (List.replicate 40 0) (by rfl),True.intro⟩
165:     | succ i => simp [satisfierCode,eval] at hit
166: 
167: theorem satisfier_nonempty (H : Bytes → State) (x : Public) (h : History) :
168:     (eval H (satisfierCode () x h)).1.length = 1 := rfl
169: 
170: #print axioms retained_h4
171: #print axioms read_kind_unique
172: #print axioms leaf_read_saved
173: #print axioms first_leaf_own_tree
174: #print axioms opening_violator
175: #print axioms nonempty_satisfier
176: #print axioms satisfier_nonempty
177: end AspisRR.Round84
178: end
```

## AspisRR84SourceWidths.lean

SHA256 f8c7e138fae62eaabc69f2aa11124c35b07a921bb7137a7fcc462aa52bd7c899

```lean
1: import AspisRR83FrameOverlap
2: 
3: /-! Source-width byte grammar at client aee17fea8c4. This is an authored model
4: interface, not a proof that the client emits its classified Program. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round84
8: open FS FS2 AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
11: open AspisRR.Repaired AspisRR.Operational
12: open PVSim.Round23 PVSim.Round23.Provenance
13: open AspisRR.VisitTrace Round50
14: attribute [local instance] Classical.propDecidable
15: 
16: def treeTag : Tree → Fin 256
17:   | .C1 => 0x71 | .C2 => 0xf1 | .folded => 0x72
18: 
19: def valueWidth : Tree → Nat
20:   | .C1 => 480 | .C2 => 128 | .folded => 128
21: 
22: def SourceLeaf (t : Tree) (l : Leaf) : Prop :=
23:   l.tag = treeTag t ∧ l.payload.length = valueWidth t
24: 
25: /-- Four one-byte discriminants; every other public field is a multiple of
26: four bytes (including each optional field). No canonicality is inferred. -/
27: def SourcePublic (x : Public) : Prop :=
28:   x.pubBytes.length % 4 = 0 ∧
29:   ((x.pubBytes.head?.getD 0).val = 0 ∨ (x.pubBytes.head?.getD 0).val = 1)
30: 
31: /-- r1_wire.rs:38-48. Widths are payload widths, excluding record framing. -/
32: def semanticShape (row : Nat) : Option (Fin 256 × Nat) :=
33:   if row = 0 ∨ row = 1 ∨ (3 ≤ row ∧ row ≤ 13) then some (0,0)
34:   else if row = 2 then some (1,32)
35:   else if row = 14 then some (3,32)
36:   else if 15 ≤ row ∧ row ≤ 24 then some (2,896)
37:   else if row = 25 then some (4,3712)
38:   else if row = 26 then some (5,928) else none
39: 
40: /-- prover.rs:446-465, round:82-88, encoded_slice:561-565. -/
41: def openingWidth (row : Nat) : Option Nat :=
42:   match row with
43:   | 27 => some 928 | 28 => some 32 | 29 => some 224
44:   | 30 => some 256 | 31 => some 2048 | 32 => some 0 | _ => none
45: 
46: def privateTag : Fin 8 → Bytes
47:   | 0 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,115,101,101,100,58,118,49]
48:   | 1 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,115,111,117,114,99,101,45,115,101,101,100,58,118,49]
49:   | 2 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,112,114,105,118,97,116,101,45,97,116,116,101,109,112,116,45,98,105,110,100,105,110,103,58,118,49]
50:   | 3 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,111,111,108,45,118,49,58,122,101,114,111,45,102,97,99,116,111,114,45,100,45,115,101,101,100,58,118,49]
51:   | 4 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,109,97,115,107,45,101,120,112,97,110,100,58,118,49]
52:   | 5 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,111,102,105,108,101,50,49,58,115,111,117,114,99,101,45,101,120,112,97,110,100,58,118,49]
53:   | 6 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,112,114,105,118,97,116,101,45,108,101,97,102,45,115,97,108,116,58,118,49]
54:   | 7 => [97,115,112,105,115,58,115,116,97,116,101,45,111,110,108,121,58,97,116,116,101,109,112,116,45,114,101,115,101,114,118,97,116,105,111,110,58,118,49]
55: 
56: def privateTotal : Fin 8 → Nat
57:   | 0 => 182 | 1 => 184 | 2 => 280 | 3 => 110
58:   | 4 => 79 | 5 => 83 | 6 => 138 | 7 => 71
59: 
60: inductive Kind where
61:   | leaf | node | initial | reseed | semantic | opening
62:   | squeeze | advance | tagged | publicDigest | binding
63:   deriving DecidableEq
64: 
65: /-- Exact framing, with deliberate overapproximation of payload contents.
66: The reservation constructor records the SHA boundary census; inclusion in
67: an actual shared log remains source conformance. -/
68: inductive Frame (x : Public) : Kind → Bytes → Prop
69:   | leaf (t : Tree) (l : Leaf) (width : SourceLeaf t l) : Frame x .leaf l.address
70:   | node (a b : State) : Frame x .node (Fixed.nodeAddress a b)
71:   | initial (root : State) (pub : SourcePublic x) :
72:       Frame x .initial (Fixed.semanticStartAddress x root)
73:   | reseed (s : State) : Frame x .reseed (RawTranscriptFrameBytes.reseed x.tag s)
74:   | semantic (s : State) (row n : Nat) (tag : Fin 256) (payload : Bytes)
75:       (shape : semanticShape row = some (tag,n)) (width : payload.length = n) :
76:       Frame x .semantic (Fixed.semanticAbsorbAddress s row tag payload)
77:   | opening (s : State) (row n : Nat) (payload : Bytes)
78:       (shape : openingWidth row = some n) (width : payload.length = n) :
79:       Frame x .opening (Fixed.openingAbsorbAddress s row payload)
80:   | squeeze (s : State) : Frame x .squeeze (Fixed.challengeInput s)
81:   | advance (s : State) : Frame x .advance (Fixed.advanceInput s)
82:   | tagged (tag : Fin 8) (tail : Bytes)
83:       (width : (privateTag tag).length + tail.length = privateTotal tag) :
84:       Frame x .tagged (privateTag tag ++ tail)
85:   | publicDigest (pub : SourcePublic x) : Frame x .publicDigest x.pubBytes
86:   | binding (variant : Fin 256) (digest nonce : State) (pub : SourcePublic x) :
87:       Frame x .binding (Fixed.precommitAddress x variant digest nonce)
88: 
89: def octet (a : Bytes) (n : Nat) : Nat := ((a.drop n).head?.getD 0).val
90: 
91: /-- A finite discriminant used only to PROVE separation; it is not a
92: classification premise and contains no address-disjointness assumption. -/
93: def Signature (k : Kind) (a : Bytes) : Prop :=
94:   match k with
95:   | .leaf => octet a 0 = 16 ∧ a.length % 32 = 2
96:   | .node => octet a 0 = 18 ∧ a.length = 65
97:   | .initial => octet a 0 = 85 ∧ octet a 13 = 82 ∧ octet a 32 = 84 ∧ 75 ≤ a.length
98:   | .reseed => octet a 0 = 85 ∧ a.length = 62
99:   | .semantic => octet a 32 = 0 ∧ a.length % 32 = 7
100:   | .opening => octet a 32 = 0 ∧ a.length % 32 = 6
101:   | .squeeze => octet a 32 = 1 ∧ a.length = 33
102:   | .advance => octet a 32 = 2 ∧ a.length = 33
103:   | .tagged => octet a 0 = 97 ∧ 2 < octet a 32 ∧ 33 < a.length
104:   | .publicDigest => (octet a 0 = 0 ∨ octet a 0 = 1) ∧ a.length % 4 = 0
105:   | .binding => octet a 0 = 85 ∧ octet a 13 = 51 ∧ a.length % 4 = 0
106: 
107: theorem semantic_multiple (row n : Nat) (tag : Fin 256)
108:     (shape : semanticShape row = some (tag,n)) : n % 32 = 0 := by
109:   unfold semanticShape at shape
110:   repeat' first | split at shape
111:   all_goals simp_all
112: 
113: theorem opening_multiple (row n : Nat) (shape : openingWidth row = some n) :
114:     n % 32 = 0 := by
115:   unfold openingWidth at shape
116:   split at shape <;> simp_all
117: 
118: theorem frame_signature {x : Public} {k : Kind} {a : Bytes}
119:     (frame : Frame x k a) : Signature k a := by
120:   cases frame with
121:   | leaf t l width =>
122:     rcases width with ⟨tag,len⟩
123:     cases t <;> simp_all [Signature,octet,Leaf.address,Fixed.saltedLeafAddress,
124:       BinMerkle32Leaf.leafInput,valueWidth,bytes_length]
125:   | node a b => simp [Signature,octet,Fixed.nodeAddress,bytes_length]
126:   | initial root pub =>
127:     simp [Signature,octet,Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
128:       RawTranscriptFrameBytes.semanticDomain,RawTranscriptFrameBytes.lengthBytes,bytes_length]
129:   | reseed s =>
130:     simp [Signature,octet,RawTranscriptFrameBytes.reseed,
131:       RawTranscriptFrameBytes.openingDomain,bytes_length]
132:   | semantic s row n tag payload shape width =>
133:     have multiple := semantic_multiple row n tag shape
134:     simp [Signature,octet,Fixed.semanticAbsorbAddress,RawTranscriptFrameBytes.absorb,
135:       RawTranscriptFrameBytes.lengthBytes,bytes_length,List.drop_append,width]
136:     omega
137:   | opening s row n payload shape width =>
138:     have multiple := opening_multiple row n shape
139:     simp [Signature,octet,Fixed.openingAbsorbAddress,RawTranscriptFrameBytes.absorb,
140:       RawTranscriptFrameBytes.lengthBytes,bytes_length,List.drop_append,width]
141:     omega
142:   | squeeze s => simp [Signature,octet,Fixed.challengeInput,bytes_length,List.drop_append]
143:   | advance s => simp [Signature,octet,Fixed.advanceInput,bytes_length,List.drop_append]
144:   | tagged tag tail width =>
145:     fin_cases tag <;> simp_all [Signature,octet,privateTag,privateTotal]
146:   | publicDigest pub => exact ⟨pub.2,pub.1⟩
147:   | binding variant digest nonce pub =>
148:     have len := pub.1
149:     simp [Signature,octet,Fixed.precommitAddress,Fixed.contextBytes,bytes_length]
150:     omega
151: 
152: /-- All 55 unordered pairs of distinct read-frame kinds. Same-kind repeats,
153: including identical private expansion inputs, are intentionally allowed. -/
154: theorem signatures_separate (k j : Kind) (a : Bytes)
155:     (hk : Signature k a) (hj : Signature j a) : k = j := by
156:   cases k <;> cases j <;> simp_all [Signature] <;> omega
157: 
158: theorem frames_separate {x : Public} {k j : Kind} {a b : Bytes}
159:     (ha : Frame x k a) (hb : Frame x j b) (different : k ≠ j) : a ≠ b := by
160:   intro eq
161:   subst b
162:   exact different (signatures_separate k j a (frame_signature ha) (frame_signature hb))
163: 
164: /-- Round83's five-byte diagnostic is outside ALL production leaf widths. -/
165: theorem round83_inapplicable (t : Tree) (l : Leaf) (five : l.payload.length = 5) :
166:     ¬ SourceLeaf t l := by
167:   cases t <;> simp_all [SourceLeaf,valueWidth]
168: 
169: /-- Distinct source trees cannot share their leaf address, even though C2
170: and folded have the same value width. The tree tag is not the instance id. -/
171: theorem tree_tags_separate (t u : Tree) (l q : Leaf)
172:     (hl : SourceLeaf t l) (hq : SourceLeaf u q) (different : t ≠ u) :
173:     l.address ≠ q.address := by
174:   intro eq
175:   have tag := congrArg (fun a : Bytes => (a.drop 1).head?) eq
176:   simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput] at tag
177:   rw [hl.1,hq.1] at tag
178:   cases t <;> cases u <;> simp_all [treeTag]
179: 
180: /-- The eight enumerated private domains also separate from EACH OTHER.
181: Only the first 37 literal bytes are compared, never the large payload. -/
182: theorem private_tags_separate (t u : Fin 8) (a b : Bytes) (different : t ≠ u) :
183:     privateTag t ++ a ≠ privateTag u ++ b := by
184:   intro eq
185:   have firstBytes := congrArg (fun bytes : Bytes => bytes.take 37) eq
186:   fin_cases t <;> fin_cases u <;> simp_all [privateTag]
187: 
188: theorem leaf_source_layout (t : Tree) (l : Leaf) (width : SourceLeaf t l) :
189:     l.address = [0x10,treeTag t] ++ l.payload ++ bytes l.salt ∧
190:     l.payload.length = valueWidth t ∧
191:     l.address.length = 34 + valueWidth t := by
192:   simp [Leaf.address,Fixed.saltedLeafAddress,BinMerkle32Leaf.leafInput,
193:     width.1,width.2,bytes_length,Nat.add_comm]
194:   omega
195: 
196: theorem source_leaf_exists (base : Leaf) (t : Tree) : ∃ l, SourceLeaf t l := by
197:   exact ⟨{ base with tag := treeTag t, payload := List.replicate (valueWidth t) 0 },
198:     rfl, List.length_replicate⟩
199: 
200: #print axioms tree_tags_separate
201: #print axioms private_tags_separate
202: #print axioms leaf_source_layout
203: #print axioms source_leaf_exists
204: #print axioms semantic_multiple
205: #print axioms opening_multiple
206: #print axioms frame_signature
207: #print axioms signatures_separate
208: #print axioms frames_separate
209: #print axioms round83_inapplicable
210: end AspisRR.Round84
211: end
```
