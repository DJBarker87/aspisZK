# Round 126 exact statements

All results are authored-model or local mathematical/oracle helpers. Every definition and hypothesis is reproduced below; no client refinement or endpoint is claimed.

## AspisRR126PrefixAudit

File `lean/refine/AspisRR126PrefixAudit.lean`; SHA256 `1a450b42b59f73344a73252fd5ffb72d9ba6ea6c333376755d603a2117183240`.

```lean
1: import AspisRR125WindowAccounting
2: import AspisRR104TracePrefixLaw
3: 
4: /-! Round126: audit of the proposed submission-prefix transfer. The full
5: Round104 cache is not the adversary's information set. Fresh-cell domination
6: is proved below, but is not asserted for a historical, already-read label.
7: No semantic event or existing experiment is changed. -/
8: set_option autoImplicit false
9: noncomputable section
10: namespace AspisRR.Round126
11: open FS FS2 AspisV8PairedCommitment
12: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
13: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
14: open AspisV8R19.OracleResampling
15: open AspisRR.VisitTrace PVSim.Round23.Provenance
16: attribute [local instance] Classical.propDecidable
17: 
18: /-- A received answer at one fixed address, with an arbitrary answer test.
19: The continuation can be adaptive and can abort or repeat queries. -/
20: def AnswerTest {O : Type} (address : Bytes) (P : State → Prop)
21:     (r : View Bytes State O) : Prop :=
22:   ∃ label, (address,label) ∈ r.1 ∧ P label
23: 
24: /-- Single-cell version of Round102 domination. No independence premise.
25: Fresh means absent from the WHOLE current memoized table. -/
26: theorem fresh_answer_domination {O : Type} (p : Program Bytes State O)
27:     (t : Table Bytes State) (address : Bytes) (fresh : t address = none)
28:     (P : State → Prop) :
29:     lazyMean p t (fun r => if AnswerTest address P r then 1 else 0) ≤
30:       mean (fun label => if P label then (1:ℚ) else 0) := by
31:   rw [Round102.presample_cell p t address fresh]
32:   apply FS.mean_mono
33:   intro label
34:   apply Round102.lazyMean_bound
35:   intro H
36:   by_cases hit : AnswerTest address P (eval (complete (put t address label) H) p)
37:   · obtain ⟨value,mem,ok⟩ := hit
38:     have eq : value = label := (Round102.eval_entry _ p (address,value) mem).trans
39:       (complete_cached _ H address label (by simp [put]))
40:     rw [eq] at ok
41:     simp only [if_pos (show AnswerTest address P
42:       (eval (complete (put t address label) H) p) from ⟨value,mem,by simpa [eq] using ok⟩),
43:       if_pos ok,le_refl]
44:   · simp only [if_neg hit]
45:     split <;> norm_num
46: 
47: /-- Valid per-cell window bound at a prefix where the cell really is fresh.
48: The proof bytes are fixed at this prefix, not at the start of the game. -/
49: theorem fresh_window_bound {O : Type} (p : Program Bytes State O)
50:     (t : Table Bytes State) (address : Bytes) (fresh : t address = none)
51:     (stored : Bytes) (parsed : ∃ decoded, AspisOneTx.parseSummed stored = some decoded) :
52:     lazyMean p t (fun r => if AnswerTest address (Round56.SuppliedLabel stored) r
53:       then 1 else 0) ≤ 55815/(2:ℚ)^256 := by
54:   apply le_trans (fresh_answer_domination p t address fresh _)
55:   obtain ⟨decoded,parsed⟩ := parsed
56:   have bound := Round125.fixed_submissions 1 1 [stored] (by simp)
57:     (by intro s mem; have eq := List.mem_singleton.mp mem; subst s; exact ⟨decoded,parsed⟩)
58:   have same : mean (fun labels : Fin 1 → State =>
59:       if ∃ i s, s ∈ [stored] ∧ Round56.SuppliedLabel s (labels i) then (1:ℚ) else 0) =
60:       mean (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0) := by
61:     have point : ∀ labels : Fin 1 → State,
62:         (∃ i s, s ∈ [stored] ∧ Round56.SuppliedLabel s (labels i)) ↔
63:           Round56.SuppliedLabel stored (labels 0) := by
64:       intro labels
65:       constructor
66:       · rintro ⟨i,s,mem,hit⟩
67:         have si := List.mem_singleton.mp mem
68:         have ii : i = 0 := Subsingleton.elim _ _
69:         simpa only [si,ii] using hit
70:       · intro hit; exact ⟨0,stored,by simp,hit⟩
71:     simp_rw [point]
72:     exact Round124.coordinate (A := State) (0 : Fin 1)
73:       (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0)
74:   rw [same] at bound
75:   simpa using bound
76: 
77: private theorem lazy_mono {O : Type} (p : Program Bytes State O)
78:     (t : Table Bytes State) (f g : View Bytes State O → ℚ)
79:     (point : ∀ r, f r ≤ g r) : lazyMean p t f ≤ lazyMean p t g := by
80:   induction p generalizing t f g with
81:   | done o => exact point ([],o)
82:   | ask a next ih =>
83:     simp only [lazyMean]
84:     cases hit : t a with
85:     | some value => exact ih value t _ _ (fun r => point ((a,value)::r.1,r.2))
86:     | none => exact FS.mean_mono (fun value => ih value (put t a value) _ _
87:         (fun r => point ((a,value)::r.1,r.2)))
88: 
89: private theorem lazy_sum {O I : Type} [Fintype I] (p : Program Bytes State O)
90:     (t : Table Bytes State) (f : I → View Bytes State O → ℚ) :
91:     lazyMean p t (fun r => ∑ i, f i r) = ∑ i, lazyMean p t (f i) := by
92:   induction p generalizing t f with
93:   | done o => rfl
94:   | ask a next ih =>
95:     simp only [lazyMean]
96:     cases hit : t a with
97:     | some value => exact ih value t (fun i r => f i ((a,value)::r.1,r.2))
98:     | none =>
99:       simp only [ih]
100:       unfold mean
101:       rw [Finset.sum_comm,Finset.sum_div]
102: 
103: /-- Union at ONE fixed prefix. Addresses need not be distinct, and the
104: continuation remains arbitrary. The crucial precondition is full-cache
105: freshness, rather than absence of non-honest reads. -/
106: theorem fresh_family {O : Type} (B : Nat) (p : Program Bytes State O)
107:     (t : Table Bytes State) (address : Fin B → Bytes)
108:     (fresh : ∀ i, t (address i) = none) (P : State → Prop) :
109:     lazyMean p t (fun r => if ∃ i, AnswerTest (address i) P r then 1 else 0) ≤
110:       (B:ℚ)*mean (fun label => if P label then (1:ℚ) else 0) := by
111:   calc
112:     _ ≤ lazyMean p t (fun r => ∑ i : Fin B,
113:         if AnswerTest (address i) P r then (1:ℚ) else 0) := by
114:       apply lazy_mono
115:       intro r
116:       by_cases hit : ∃ i, AnswerTest (address i) P r
117:       · obtain ⟨i,hi⟩ := hit
118:         have one := Finset.single_le_sum
119:           (f := fun j : Fin B => if AnswerTest (address j) P r then (1:ℚ) else 0)
120:           (fun _ _ => by split <;> norm_num) (Finset.mem_univ i)
121:         simpa only [if_pos hi,if_pos (show ∃ i, AnswerTest (address i) P r
122:           from ⟨i,hi⟩)] using one
123:       · simp only [if_neg hit]
124:         exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
125:     _ = ∑ i : Fin B, lazyMean p t
126:         (fun r => if AnswerTest (address i) P r then 1 else 0) := lazy_sum p t _
127:     _ ≤ ∑ _i : Fin B, mean (fun label => if P label then (1:ℚ) else 0) :=
128:       Finset.sum_le_sum (fun i _ => fresh_answer_domination p t (address i) (fresh i) P)
129:     _ = _ := by simp
130: 
131: def SuffixMatch (q : Bytes) (label : State) : Prop :=
132:   bytes label = Round123.seedSuffix q
133: 
134: /-- The per-read numerical kernel, valid when these targets are full-cache
135: fresh. q is fixed at this read's prefix. No independence among targets. -/
136: theorem fresh_read_bound {O : Type} (B : Nat) (p : Program Bytes State O)
137:     (t : Table Bytes State) (address : Fin B → Bytes)
138:     (fresh : ∀ i, t (address i) = none) (q : Bytes) :
139:     lazyMean p t (fun r => if ∃ i,
140:       AnswerTest (address i) (SuffixMatch q) r then 1 else 0) ≤ (B:ℚ)/(2:ℚ)^256 := by
141:   apply le_trans (fresh_family B p t address fresh (SuffixMatch q))
142:   have kernel : mean (fun label : State => if SuffixMatch q label then (1:ℚ) else 0) ≤
143:       1/(2:ℚ)^256 := by
144:     have same : mean (fun label : State => if SuffixMatch q label then (1:ℚ) else 0) =
145:         mean (fun label : State => if bytes label = Round123.seedSuffix q then (1:ℚ) else 0) := by
146:       apply mean_congr
147:       intro label
148:       by_cases h : SuffixMatch q label
149:       · simp only [if_pos h,if_pos (show bytes label = Round123.seedSuffix q from h)]
150:       · simp only [if_neg h,if_neg (show bytes label ≠ Round123.seedSuffix q from h)]
151:     rw [same]
152:     exact Round123.uniform_seed_guess (Round123.seedSuffix q)
153:   calc
154:     _ ≤ (B:ℚ)*(1/(2:ℚ)^256) := mul_le_mul_of_nonneg_left kernel (by positivity)
155:     _ = _ := by ring
156: 
157: /-- The per-submission numerical kernel at one actual-fresh prefix. The
158: parse-success condition is the existing Round125 parser precondition. -/
159: theorem fresh_submission_bound {O : Type} (B : Nat) (p : Program Bytes State O)
160:     (t : Table Bytes State) (address : Fin B → Bytes)
161:     (fresh : ∀ i, t (address i) = none) (stored : Bytes)
162:     (parsed : ∃ decoded, AspisOneTx.parseSummed stored = some decoded) :
163:     lazyMean p t (fun r => if ∃ i,
164:       AnswerTest (address i) (Round56.SuppliedLabel stored) r then 1 else 0) ≤
165:         55815*(B:ℚ)/(2:ℚ)^256 := by
166:   apply le_trans (fresh_family B p t address fresh _)
167:   have kernel := fresh_window_bound
168:     (.ask ([] : Bytes) (fun value => .done value)) emptyTable [] rfl stored parsed
169:   have identify : lazyMean (.ask ([] : Bytes) (fun value => .done value)) emptyTable
170:       (fun r => if AnswerTest [] (Round56.SuppliedLabel stored) r then (1:ℚ) else 0) =
171:       mean (fun label => if Round56.SuppliedLabel stored label then (1:ℚ) else 0) := by
172:     simp [lazyMean,emptyTable,AnswerTest]
173:   rw [identify] at kernel
174:   calc
175:     _ ≤ (B:ℚ)*(55815/(2:ℚ)^256) := mul_le_mul_of_nonneg_left kernel (by positivity)
176:     _ = _ := by ring
177: 
178: /-- Cached answers have point mass one, for arbitrary adaptive continuations
179: that actually read the cell. In particular they are not fresh uniform cells. -/
180: theorem cached_answer (t : Table Bytes State) (address : Bytes) (label : State)
181:     (cached : t address = some label) :
182:     lazyMean (.ask address (fun value => .done value)) t
183:       (fun r => if r.2 = label then (1:ℚ) else 0) = 1 := by
184:   simp [lazyMean,cached]
185: 
186: /-- A minimal chronological trace using precisely the constructors consumed
187: by Round104. Only the simulator reads the target. The next query is the cut.
188: This is a prefix-law diagnostic, not an accepted-forgery construction. -/
189: def honestThenCut (address probe : Bytes) : Trace SRun State :=
190:   .ask .simulator address (fun label => .ask .verifier probe (fun _ => .done label))
191: 
192: theorem honest_only_before_cut (H : Bytes → State) (address probe : Bytes) :
193:     ((Round72.cuts H (honestThenCut address probe) [] [])[1]?).map
194:       (fun f => f.beforeLog) = some [(address,H address)] ∧
195:     ((run H (honestThenCut address probe)).2.2.1.take 1) = [.simulator] := by
196:   constructor <;> rfl
197: 
198: /-- The ACTUAL Round104 stopped interpreter has already installed the honest
199: answer. Never-non-honestly-queried does not imply fresh in this cache. -/
200: theorem stopped_honest_cached (H : Bytes → State) (address probe : Bytes) :
201:     match (eval H (Round104.stopAt 1
202:       (Round104.materialize (honestThenCut address probe)) emptyTable)).2 with
203:     | .inl _ => False
204:     | .inr (t,_) => t address = some (H address) := by
205:   simp [honestThenCut,Round104.materialize,AspisV8R19.OracleProgramOps.bind,Round104.stopAt,eval,put]
206: 
207: /-- In the residual of that SAME stopped interpreter the remembered hidden
208: answer has point mass one. This uses no changed law or independence premise. -/
209: theorem stopped_honest_point_mass (H : Bytes → State) (address probe : Bytes) :
210:     match (eval H (Round104.stopAt 1
211:       (Round104.materialize (honestThenCut address probe)) emptyTable)).2 with
212:     | .inl _ => False
213:     | .inr (t,p) => lazyMean p t
214:         (fun r => if r.2.2.1 = H address then (1:ℚ) else 0) = 1 := by
215:   simp [honestThenCut,Round104.materialize,AspisV8R19.OracleProgramOps.bind,Round104.stopAt,eval]
216:   cases hit : put emptyTable address (H address) probe <;> simp [lazyMean,hit,mean_const]
217: 
218: theorem proposed_uniform_bound_fails (t : Table Bytes State) (address : Bytes)
219:     (label : State) (cached : t address = some label) :
220:     ¬ lazyMean (.ask address (fun value => .done value)) t
221:       (fun r => if r.2 = label then (1:ℚ) else 0) ≤ 55815/(2:ℚ)^256 := by
222:   rw [cached_answer t address label cached]
223:   norm_num
224: 
225: #print axioms fresh_answer_domination
226: #print axioms fresh_window_bound
227: #print axioms fresh_family
228: #print axioms fresh_read_bound
229: #print axioms fresh_submission_bound
230: #print axioms cached_answer
231: #print axioms honest_only_before_cut
232: #print axioms stopped_honest_cached
233: #print axioms stopped_honest_point_mass
234: #print axioms proposed_uniform_bound_fails
235: end AspisRR.Round126
236: end
```
