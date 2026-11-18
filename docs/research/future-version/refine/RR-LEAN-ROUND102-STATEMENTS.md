# Round 102 exact statements and symbolic source

All results are authored oracle-interpreter/model theorems. No source refinement, paid-family attachment, campaign union or endpoint is claimed.

## AspisRR102ReservedSampling.lean

SHA256 `3f375ad0d8c14088b141d1bda4b243a2acc14f926009e1b61cecb9c7fb661f25`. Every binder and hypothesis is below.

```text
1: import AspisRR101RepeatedCoordinates
2: 
3: /-! Symbolic pre-sampling of distinct reserved addresses. -/
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round102
7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
8: open AspisV8PairedCommitment
9: attribute [local instance] Classical.propDecidable
10: variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
11: 
12: private theorem put_comm (t : Table I A) (i j : I) (a b : A) (ne : i ≠ j) :
13:     put (put t i a) j b = put (put t j b) i a := by
14:   funext k
15:   by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [put]
16: 
17: /-- Pre-sampling a fresh cell preserves every complete-view test, including
18: abort paths, cached reads and arbitrary adaptive query order. -/
19: theorem presample_cell (p : Program I A O) (t : Table I A) (i : I)
20:     (fresh : t i = none) (score : View I A O → ℚ) :
21:     lazyMean p t score = mean (fun a => lazyMean p (put t i a) score) := by
22:   induction p generalizing t score with
23:   | done o => exact (mean_const _).symm
24:   | ask j next ih =>
25:       by_cases ji : j = i
26:       · subst j
27:         simp only [lazyMean,fresh]
28:         apply mean_congr
29:         intro a
30:         simp [lazyMean,put]
31:       · cases cached : t j with
32:         | some b =>
33:           simp only [lazyMean,cached]
34:           have other : ∀ a : A, put t i a j = some b := by
35:             intro a; simp [put,ji,cached]
36:           simp only [other]
37:           exact ih b t fresh _
38:         | none =>
39:           simp only [lazyMean,cached]
40:           have other : ∀ a : A, put t i a j = none := by
41:             intro a; simp [put,ji,cached]
42:           simp only [other]
43:           calc
44:             _ = mean (fun b => mean (fun a =>
45:                 lazyMean (next b) (put (put t j b) i a)
46:                   (fun r => score ((j,b)::r.1,r.2)))) := by
47:               apply mean_congr; intro b
48:               exact ih b _ (by simp [put,Ne.symm ji,fresh]) _
49:             _ = _ := by
50:               rw [mean_comm]
51:               apply mean_congr; intro a
52:               apply mean_congr; intro b
53:               rw [put_comm t j i b a ji]
54: 
55: def install : {n : Nat} → (Fin n → I) → (Fin n → A) → Table I A → Table I A
56:   | 0, _, _, t => t
57:   | _+1, address, values, t =>
58:       install (fun j => address j.succ) (fun j => values j.succ)
59:         (put t (address 0) (values 0))
60: 
61: theorem mean_fin_succ {n : Nat} (f : (Fin (n+1) → A) → ℚ) :
62:     mean f = mean (fun a : A => mean (fun v : Fin n → A => f (Fin.cons a v))) := by
63:   let e : (A × (Fin n → A)) ≃ (Fin (n+1) → A) :=
64:     { toFun := fun v => Fin.cons v.1 v.2
65:       invFun := fun v => (v 0,fun j => v j.succ)
66:       left_inv := fun _ => rfl
67:       right_inv := fun v => by funext j; exact Fin.cases rfl (fun _ => rfl) j }
68:   have h := mean_equiv e f
69:   change mean (fun v : A × (Fin n → A) => f (Fin.cons v.1 v.2)) = mean f at h
70:   exact h.symm.trans (mean_prod (fun a v => f (Fin.cons a v)))
71: 
72: /-- Product pre-sampling needs pairwise distinct addresses. This is a
73: structural hypothesis, independent of any protocol premise. -/
74: theorem presample_distinct {n : Nat} (address : Fin n → I)
75:     (distinct : Function.Injective address) (p : Program I A O)
76:     (t : Table I A) (fresh : ∀ b, t (address b) = none)
77:     (score : View I A O → ℚ) :
78:     lazyMean p t score = mean (fun values => lazyMean p (install address values t) score) := by
79:   induction n generalizing t with
80:   | zero =>
81:     simp only [install]
82:     exact (mean_const _).symm
83:   | succ n ih =>
84:     rw [presample_cell p t (address 0) (fresh 0) score,mean_fin_succ]
85:     apply mean_congr; intro a
86:     have tailDistinct : Function.Injective (fun j : Fin n => address j.succ) :=
87:       fun _ _ eq => Fin.succ_injective _ (distinct eq)
88:     have tailFresh : ∀ b : Fin n, put t (address 0) a (address b.succ) = none := by
89:       intro b
90:       have ne : address b.succ ≠ address 0 := by
91:         intro eq
92:         have := congrArg Fin.val (distinct eq)
93:         simp only [Fin.val_succ,Fin.val_zero] at this
94:         omega
95:       simp [put,ne,fresh]
96:     exact ih _ tailDistinct _ tailFresh
97: 
98: theorem install_at {n : Nat} (address : Fin n → I)
99:     (distinct : Function.Injective address) (values : Fin n → A)
100:     (t : Table I A) (b : Fin n) : install address values t (address b) = some (values b) := by
101:   induction n generalizing t with
102:   | zero => exact Fin.elim0 b
103:   | succ n ih =>
104:     refine Fin.cases ?_ (fun k => ?_) b
105:     · simp only [install]
106:       have absent : ∀ (v : Fin n → A) (u : Table I A),
107:           install (fun j => address j.succ) v u (address 0) = u (address 0) := by
108:         intro v u
109:         have general : ∀ {m : Nat} (f : Fin m → I) (v : Fin m → A)
110:             (u : Table I A), (∀ j, f j ≠ address 0) →
111:             install f v u (address 0) = u (address 0) := by
112:           intro m
113:           induction m with
114:           | zero => intros; rfl
115:           | succ m hm =>
116:             intro f v u ne
117:             rw [install,hm _ _ _ (fun j => ne j.succ)]
118:             simp [put,Ne.symm (ne 0)]
119:         apply general
120:         intro j eq
121:         have := congrArg Fin.val (distinct eq)
122:         simp only [Fin.val_succ,Fin.val_zero] at this
123:         omega
124:       rw [absent]
125:       simp [put]
126:     · exact ih _ (fun _ _ eq => Fin.succ_injective _ (distinct eq)) _ _ k
127: 
128: theorem install_outside {n : Nat} (address : Fin n → I) (values : Fin n → A)
129:     (t : Table I A) (i : I) (outside : ∀ b, address b ≠ i) :
130:     install address values t i = t i := by
131:   induction n generalizing t with
132:   | zero => rfl
133:   | succ n ih =>
134:     rw [install,ih (fun b => address b.succ) (fun b => values b.succ)
135:       (put t (address 0) (values 0)) (fun b => outside b.succ)]
136:     simp [put,Ne.symm (outside 0)]
137: 
138: /-- Every supported complete-oracle evaluation bounds the actual lazy mean.
139: The background oracle is arbitrary; this is not an independence assumption. -/
140: theorem lazyMean_bound (p : Program I A O) (t : Table I A)
141:     (score : View I A O → ℚ) (c : ℚ)
142:     (bound : ∀ H, score (eval (complete t H) p) ≤ c) : lazyMean p t score ≤ c := by
143:   induction p generalizing t score with
144:   | done o => exact bound (fun _ => Classical.choice inferInstance)
145:   | ask i next ih =>
146:     cases hit : t i with
147:     | some a =>
148:       simp only [lazyMean,hit]
149:       apply ih a
150:       intro H
151:       simpa only [eval,complete_cached t H i a hit] using bound H
152:     | none =>
153:       simp only [lazyMean,hit]
154:       apply le_trans (FS.mean_mono (fun a => ?_)) (le_of_eq (mean_const c))
155:       apply ih a
156:       intro H
157:       have h := bound (Function.update H i a)
158:       rw [complete_resample t H i a hit] at h
159:       simpa only [eval,complete_put_at] using h
160: 
161: theorem eval_entry (H : I → A) (p : Program I A O)
162:     (av : I × A) (mem : av ∈ (eval H p).1) : av.2 = H av.1 := by
163:   induction p with
164:   | done o => cases mem
165:   | ask i next ih =>
166:     simp only [eval,List.mem_cons] at mem
167:     rcases mem with eq | mem
168:     · cases eq; rfl
169:     · exact ih _ mem
170: 
171: /-- Extensionality on evaluations supported by the current memoized table. -/
172: theorem lazyMean_eval_congr (p : Program I A O) (t : Table I A)
173:     (f g : View I A O → ℚ)
174:     (same : ∀ H, f (eval (complete t H) p) = g (eval (complete t H) p)) :
175:     lazyMean p t f = lazyMean p t g := by
176:   induction p generalizing t f g with
177:   | done o => exact same (fun _ => Classical.choice inferInstance)
178:   | ask i next ih =>
179:     cases hit : t i with
180:     | some a =>
181:       simp only [lazyMean,hit]
182:       apply ih a
183:       intro H
184:       simpa only [eval,complete_cached t H i a hit] using same H
185:     | none =>
186:       simp only [lazyMean,hit]
187:       apply mean_congr
188:       intro a
189:       apply ih a
190:       intro H
191:       have h := same (Function.update H i a)
192:       rw [complete_resample t H i a hit] at h
193:       simpa only [eval,complete_put_at] using h
194: 
195: #print axioms lazyMean_eval_congr
196: /-- A scanner succeeds only if every reserved coordinate was actually read
197: and the predicate holds on its received answers. Failed/aborted branches
198: have zero mass; no success or no-collision event is normalized away. -/
199: def ScannerEvent {n : Nat} (address : Fin n → I) (P : (Fin n → A) → Prop)
200:     (r : View I A O) : Prop :=
201:   ∃ values, (∀ b, (address b,values b) ∈ r.1) ∧ P values
202: 
203: theorem lazy_sampling_domination (address : Fin 8 → I)
204:     (distinct : Round101.DistinctReservedCoordinates address)
205:     (p : Program I A O) (t : Table I A)
206:     (fresh : ∀ b, t (address b) = none) (P : (Fin 8 → A) → Prop) :
207:     lazyMean p t (fun r => if ScannerEvent address P r then 1 else 0) ≤
208:       mean (fun values => if P values then (1 : ℚ) else 0) := by
209:   rw [presample_distinct address distinct p t fresh]
210:   apply FS.mean_mono
211:   intro values
212:   apply lazyMean_bound
213:   intro H
214:   by_cases h : ScannerEvent address P (eval (complete (install address values t) H) p)
215:   · obtain ⟨v,reads,ok⟩ := h
216:     have veq : v = values := by
217:       funext b
218:       have entry := eval_entry _ p (address b,v b) (reads b)
219:       simpa only [complete_cached _ H _ _ (install_at address distinct values t b)] using entry
220:     subst v
221:     simp only [if_pos ok]
222:     split <;> norm_num
223:   · simp only [if_neg h]
224:     split <;> norm_num
225: 
226: /-- Deterministic linkage to the pre-sampled vector suffices for any
227: subevent, without conditioning on that subevent. -/
228: theorem domination_from_linkage (address : Fin 8 → I)
229:     (distinct : Round101.DistinctReservedCoordinates address)
230:     (p : Program I A O) (t : Table I A)
231:     (fresh : ∀ b, t (address b) = none) (P : (Fin 8 → A) → Prop)
232:     (event : View I A O → Prop)
233:     (link : ∀ values H,
234:       event (eval (complete (install address values t) H) p) → P values) :
235:     lazyMean p t (fun r => if event r then 1 else 0) ≤
236:       mean (fun values => if P values then (1 : ℚ) else 0) := by
237:   rw [presample_distinct address distinct p t fresh]
238:   apply FS.mean_mono
239:   intro values
240:   apply lazyMean_bound
241:   intro H
242:   by_cases h : event (eval (complete (install address values t) H) p)
243:   · simp only [if_pos h,if_pos (link values H h),le_refl]
244:   · simp only [if_neg h]
245:     split <;> norm_num
246: 
247: #print axioms lazyMean_eval_congr
248: #print axioms mean_fin_succ
249: #print axioms install_at
250: #print axioms install_outside
251: #print axioms eval_entry
252: #print axioms domination_from_linkage
253: #print axioms presample_cell
254: #print axioms presample_distinct
255: #print axioms lazyMean_bound
256: #print axioms lazy_sampling_domination
257: end AspisRR.Round102
258: end
```

## AspisRR102Q22Distinct.lean

SHA256 `343938246510efc85ae094814e0abab3badfaf8e1ab1d3af4eea6ac34acb53a9`. Every binder and hypothesis is below.

```text
1: import AspisRR102ReservedSampling
2: import AspisRR84SourceWidths
3: 
4: /-! Derive distinct squeeze inputs from logged chain linkage outside the
5: existing collision event. No distinctness premise is added to the protocol. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round102
9: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw
12: attribute [local instance] Classical.propDecidable
13: 
14: def chainState (H : Bytes → State) (absorb : Bytes) : Nat → State
15:   | 0 => H absorb
16:   | n+1 => H (Fixed.advanceInput (chainState H absorb n))
17: 
18: theorem squeeze_eq_iff (s t : State) :
19:     Fixed.challengeInput s = Fixed.challengeInput t ↔ s = t := by
20:   constructor
21:   · intro eq; exact List.ofFn_injective (squeeze_injective eq)
22:   · exact congrArg Fixed.challengeInput
23: 
24: private theorem advance_eq_iff (s t : State) :
25:     Fixed.advanceInput s = Fixed.advanceInput t ↔ s = t := by
26:   constructor
27:   · intro eq
28:     have h := congrArg (fun xs : Bytes => xs.take 32) eq
29:     have byteEq : bytes s = bytes t := by simpa [Fixed.advanceInput,bytes_length] using h
30:     exact List.ofFn_injective byteEq
31:   · exact congrArg Fixed.advanceInput
32: 
33: /-- Equal states descend through equal advance inputs. At state zero the
34: absorb/advance frame separation forces the existing Coll alternative. -/
35: theorem chain_states_distinct {O : Type} (H : Bytes → State)
36:     (iv : State) (Q : Nat) (v : View Bytes State O)
37:     (consistent : ∀ av ∈ v.1, av.2 = H av.1)
38:     (budget : firstReads emptyTable v.1 ≤ Q)
39:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
40:     (x : AspisRR.Public) (absorb : Bytes) (kind : Round84.Kind)
41:     (frame : Round84.Frame x kind absorb) (notAdvance : kind ≠ .advance)
42:     (absorbRead : Read v.1 absorb)
43:     (advanceRead : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H absorb n))) :
44:     ∀ i j, i < j → j < 8 → chainState H absorb i ≠ chainState H absorb j := by
45:   have injective := AllAddressCollisionTrace.outputs_injective iv
46:     BinRawByteCollisionTargets.pred H v.1 Q consistent budget noColl
47:   intro i
48:   induction i with
49:   | zero =>
50:     intro j lt bound eq
51:     obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
52:     have ne := Round84.frames_separate frame (Round84.Frame.advance (chainState H absorb k)) notAdvance
53:     exact injective absorb _ absorbRead (advanceRead k (by omega)) ne eq
54:   | succ i ih =>
55:     intro j lt bound eq
56:     obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
57:     have inputs : Fixed.advanceInput (chainState H absorb i) =
58:         Fixed.advanceInput (chainState H absorb k) := by
59:       by_contra ne
60:       exact injective _ _ (advanceRead i (by omega)) (advanceRead k (by omega)) ne eq
61:     exact ih k (by omega) (by omega) ((advance_eq_iff _ _).mp inputs)
62: 
63: theorem q22_distinct_off_Coll {O : Type} (H : Bytes → State)
64:     (iv : State) (Q : Nat) (v : View Bytes State O)
65:     (consistent : ∀ av ∈ v.1, av.2 = H av.1)
66:     (budget : firstReads emptyTable v.1 ≤ Q)
67:     (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
68:     (x : AspisRR.Public) (absorb : Bytes) (kind : Round84.Kind)
69:     (frame : Round84.Frame x kind absorb) (notAdvance : kind ≠ .advance)
70:     (absorbRead : Read v.1 absorb)
71:     (advanceRead : ∀ n, n < 7 → Read v.1 (Fixed.advanceInput (chainState H absorb n))) :
72:     Round101.DistinctReservedCoordinates
73:       (fun b : Fin 8 => Fixed.challengeInput (chainState H absorb b.val)) := by
74:   intro i j eq
75:   have states := (squeeze_eq_iff _ _).mp eq
76:   apply Fin.ext
77:   by_contra ne
78:   rcases lt_or_gt_of_ne ne with lt | gt
79:   · exact chain_states_distinct H iv Q v consistent budget noColl x absorb kind frame
80:       notAdvance absorbRead advanceRead i j lt j.isLt states
81:   · exact chain_states_distinct H iv Q v consistent budget noColl x absorb kind frame
82:       notAdvance absorbRead advanceRead j i gt i.isLt states.symm
83: 
84: #print axioms squeeze_eq_iff
85: #print axioms chain_states_distinct
86: #print axioms q22_distinct_off_Coll
87: end AspisRR.Round102
88: end
```

## AspisRR102BackgroundSampling.lean

SHA256 `2d8f3e6f8ddb7b536beacb2f6443b7f20008fc532f487d96f35962d1358eb4e1`. Every binder and hypothesis is below.

```text
1: import AspisRR102ReservedSampling
2: 
3: /-! Finite background pre-sampling without changing the memoized law. -/
4: set_option autoImplicit false
5: noncomputable section
6: namespace AspisRR.Round102
7: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
8: open AspisV8PairedCommitment
9: attribute [local instance] Classical.propDecidable
10: variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]
11: 
12: def prefill : List I → Table I A → Program I A (Table I A)
13:   | [], t => .done t
14:   | i::is, t => .ask i (fun a => prefill is (put t i a))
15: 
16: private theorem put_cached (t : Table I A) (i : I) (a : A) (hit : t i = some a) :
17:     put t i a = t := by
18:   funext j
19:   by_cases h : j = i <;> simp_all [put]
20: 
21: /-- Integrating a background prefill leaves every original continuation
22: view test unchanged. The prefill log is analysis-only. -/
23: theorem prefill_law (is : List I) (p : Program I A O) (t : Table I A)
24:     (score : View I A O → ℚ) :
25:     lazyMean p t score = lazyMean (prefill is t) t
26:       (fun r => lazyMean p r.2 score) := by
27:   induction is generalizing t with
28:   | nil => rfl
29:   | cons i is ih =>
30:     simp only [prefill,lazyMean]
31:     cases hit : t i with
32:     | some a =>
33:       simp only [hit,put_cached t i a hit]
34:       exact ih t
35:     | none =>
36:       simp only [hit]
37:       rw [presample_cell p t i hit score]
38:       exact mean_congr (fun a => ih (put t i a))
39: 
40: /-- Every prefill result agrees with its original completed oracle. -/
41: theorem prefill_agrees (is : List I) (t : Table I A) (H : I → A) :
42:     let out := (eval (complete t H) (prefill is t)).2
43:     ∀ i a, out i = some a → a = complete t H i := by
44:   intro out
45:   induction is generalizing t with
46:   | nil =>
47:     intro i a hit
48:     exact (complete_cached t H i a hit).symm
49:   | cons j is ih =>
50:     simp only [prefill,eval] at *
51:     have same : complete (put t j (complete t H j)) H = complete t H := by
52:       funext i
53:       by_cases eq : i = j
54:       · subst i; simp [complete,put]
55:       · simp [complete,put,eq]
56:     have h := ih (put t j (complete t H j))
57:     rw [same] at h
58:     exact h
59: 
60: theorem prefill_present (is : List I) (t : Table I A) (H : I → A) :
61:     ∀ i ∈ is, (eval H (prefill is t)).2 i = some (H i) := by
62:   induction is generalizing t with
63:   | nil => simp
64:   | cons j is ih =>
65:     intro i mem
66:     simp only [prefill,eval]
67:     rcases List.mem_cons.mp mem with eq | mem
68:     · subst i
69:       have keep : ∀ (js : List I) (u : Table I A), u j = some (H j) →
70:           (eval H (prefill js u)).2 j = some (H j) := by
71:         intro js
72:         induction js with
73:         | nil => intros u hit; exact hit
74:         | cons k ks hk =>
75:           intro u hit
76:           apply hk
77:           by_cases eq : j = k <;> simp_all [put]
78:       exact keep is _ (by simp [put])
79:     · exact ih _ i mem
80: 
81: theorem prefill_outside (is : List I) (t : Table I A) (H : I → A)
82:     (i : I) (outside : i ∉ is) : (eval H (prefill is t)).2 i = t i := by
83:   induction is generalizing t with
84:   | nil => rfl
85:   | cons j is ih =>
86:     simp only [List.mem_cons,not_or] at outside
87:     simp only [prefill,eval]
88:     rw [ih _ outside.2]
89:     simp [put,outside.1]
90: 
91: theorem prefill_extension (is : List I) (t : Table I A) (H : I → A)
92:     (i : I) (a : A) (hit : t i = some a) :
93:     (eval (complete t H) (prefill is t)).2 i = some a := by
94:   by_cases mem : i ∈ is
95:   · rw [prefill_present is t (complete t H) i mem,complete_cached t H i a hit]
96:   · rw [prefill_outside is t (complete t H) i mem,hit]
97: 
98: #print axioms prefill_extension
99: #print axioms prefill_law
100: #print axioms prefill_agrees
101: #print axioms prefill_present
102: #print axioms prefill_outside
103: end AspisRR.Round102
104: end
```

## AspisRR102ScannerDomination.lean

SHA256 `2496a092b7f0163b926521b8228f07a5731dc81d8b3551addea1db927bb09b76`. Every binder and hypothesis is below.

```text
1: import AspisRR102Q22Distinct
2: import AspisRR102BackgroundSampling
3: 
4: /-! Unnormalised scanner domination under the actual lazy continuation.
5: The finite advance-address background is integrated out symbolically. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round102
9: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
10: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
12: attribute [local instance] Classical.propDecidable
13: 
14: /-- Full logged chain linkage, including squeeze answers. -/
15: def ChainReceipt {O : Type} (absorb : Bytes) (states blocks : Fin 8 → State)
16:     (r : View Bytes State O) : Prop :=
17:   (absorb,states 0) ∈ r.1 ∧
18:   (∀ i : Fin 7, (Fixed.advanceInput (states i.castSucc),states i.succ) ∈ r.1) ∧
19:   (∀ i, (Fixed.challengeInput (states i),blocks i) ∈ r.1)
20: 
21: def ChainScannerEvent {O : Type} (iv : State) (Q : Nat)
22:     (before : List (Bytes × State)) (t : Table Bytes State)
23:     (absorb : Bytes) (P : (Fin 8 → State) → Prop) (r : View Bytes State O) : Prop :=
24:   let full : View Bytes State O := (before ++ r.1,r.2)
25:   ∃ states blocks, ChainReceipt absorb states blocks full ∧
26:     (∀ i, t (Fixed.challengeInput (states i)) = none) ∧
27:     firstReads emptyTable full.1 ≤ Q ∧
28:     ¬ BinCombinedMerkleCollision.Coll iv Q full ∧ P blocks
29: 
30: private theorem receipt_states {O : Type} (H : Bytes → State)
31:     (absorb : Bytes) (states blocks : Fin 8 → State) (r : View Bytes State O)
32:     (consistent : ∀ av ∈ r.1, av.2 = H av.1)
33:     (receipt : ChainReceipt absorb states blocks r) :
34:     ∀ i, states i = chainState H absorb i.val := by
35:   have step : ∀ n (h : n < 8), states ⟨n,h⟩ = chainState H absorb n := by
36:     intro n
37:     induction n with
38:     | zero => intro h; exact consistent _ receipt.1
39:     | succ n ih =>
40:       intro h
41:       have e := consistent _ (receipt.2.1 ⟨n,by omega⟩)
42:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (chainState H absorb n))
43:       change states ⟨n+1,h⟩ = H (Fixed.advanceInput (states ⟨n,by omega⟩)) at e
44:       rw [e,ih (by omega)]
45:   intro i
46:   exact step i.val i.isLt
47: 
48: private theorem receipt_distinct {O : Type} (H : Bytes → State)
49:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
50:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
51:     (different : kind ≠ .advance) (states blocks : Fin 8 → State)
52:     (r : View Bytes State O) (consistent : ∀ av ∈ r.1, av.2 = H av.1)
53:     (receipt : ChainReceipt absorb states blocks r)
54:     (budget : firstReads emptyTable r.1 ≤ Q)
55:     (clean : ¬ BinCombinedMerkleCollision.Coll iv Q r) :
56:     Round101.DistinctReservedCoordinates (fun i => Fixed.challengeInput (states i)) := by
57:   have eq := receipt_states H absorb states blocks r consistent receipt
58:   have derived := q22_distinct_off_Coll H iv Q r consistent budget clean
59:     x absorb kind frame different
60:     (List.mem_map.mpr ⟨_,receipt.1,rfl⟩)
61:     (fun n hn => List.mem_map.mpr ⟨_,receipt.2.1 ⟨n,hn⟩,by rw [eq]; rfl⟩)
62:   intro i j same
63:   apply derived
64:   simpa only [eq] using same
65: 
66: private theorem complete_same (u : Table Bytes State) (H K : Bytes → State)
67:     (a : Bytes) (present : ∃ value, u a = some value) :
68:     complete u H a = complete u K a := by
69:   obtain ⟨value,hit⟩ := present
70:   rw [complete_cached u H a value hit,complete_cached u K a value hit]
71: 
72: private theorem states_fixed (u : Table Bytes State) (H K : Bytes → State)
73:     (absorb : Bytes) (base : ∃ value, u absorb = some value)
74:     (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value) :
75:     ∀ n, chainState (complete u H) absorb n = chainState (complete u K) absorb n := by
76:   intro n
77:   induction n with
78:   | zero => exact complete_same u H K absorb base
79:   | succ n ih =>
80:     simp only [chainState,ih]
81:     exact complete_same u H K _ (background _)
82: 
83: private theorem full_consistent {O : Type} (before : List (Bytes × State))
84:     (u : Table Bytes State) (H : Bytes → State) (p : Program Bytes State O)
85:     (cached : ∀ av ∈ before, u av.1 = some av.2) :
86:     ∀ av ∈ before ++ (eval (complete u H) p).1, av.2 = complete u H av.1 := by
87:   intro av mem
88:   rcases List.mem_append.mp mem with earlier | later
89:   · exact (complete_cached u H av.1 av.2 (cached av earlier)).symm
90:   · exact eval_entry _ p av later
91: 
92: /-- The background is cached only for the internal presampling proof. It
93: will be integrated out, not imposed as a protocol premise. -/
94: private theorem cached_background_domination {O : Type}
95:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
96:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
97:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
98:     (before : List (Bytes × State)) (original u : Table Bytes State)
99:     (cached : ∀ av ∈ before, u av.1 = some av.2)
100:     (base : ∃ value, u absorb = some value)
101:     (background : ∀ s, ∃ value, u (Fixed.advanceInput s) = some value)
102:     (unchanged : ∀ s, u (Fixed.challengeInput s) = original (Fixed.challengeInput s))
103:     (p : Program Bytes State O) (P : (Fin 8 → State) → Prop) :
104:     lazyMean p u (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤
105:       mean (fun blocks => if P blocks then (1 : ℚ) else 0) := by
106:   let K : Bytes → State := fun _ => Classical.choice inferInstance
107:   let states : Fin 8 → State := fun i => chainState (complete u K) absorb i.val
108:   let address : Fin 8 → Bytes := fun i => Fixed.challengeInput (states i)
109:   have matchStates : ∀ H ss bs,
110:       ChainReceipt absorb ss bs (before ++ (eval (complete u H) p).1,(eval (complete u H) p).2) →
111:       ss = states := by
112:     intro H ss bs receipt
113:     funext i
114:     exact (receipt_states _ _ ss bs _ (full_consistent before u H p cached) receipt i).trans
115:       (states_fixed u H K absorb base background i.val)
116:   by_cases possible : ∃ H, ChainScannerEvent iv Q before original absorb P (eval (complete u H) p)
117:   · obtain ⟨H,ss,bs,receipt,fresh,budget,clean,ok⟩ := possible
118:     have eq := matchStates H ss bs receipt
119:     subst ss
120:     have distinct : Round101.DistinctReservedCoordinates address :=
121:       receipt_distinct _ iv Q x absorb kind frame notAdvance states bs _
122:         (full_consistent before u H p cached) receipt budget clean
123:     have freshU : ∀ i, u (address i) = none := by
124:       intro i; exact (unchanged _).trans (fresh i)
125:     apply domination_from_linkage address distinct p u freshU P
126:     intro values J event
127:     have retained : ∀ a value, u a = some value → install address values u a = some value := by
128:       intro a value hit
129:       rw [install_outside address values u a]
130:       · exact hit
131:       · intro i eq
132:         have impossible := freshU i
133:         rw [eq,hit] at impossible
134:         cases impossible
135:     have newCached : ∀ av ∈ before, install address values u av.1 = some av.2 := by
136:       intro av mem; exact retained _ _ (cached av mem)
137:     obtain ⟨ss,bs,rcpt,_,_,_,ok⟩ := event
138:     have newCons := full_consistent before (install address values u) J p newCached
139:     have seq : ss = states := by
140:       funext i
141:       rw [receipt_states _ _ ss bs _ newCons rcpt i]
142:       have hbg : ∀ a, (∃ value, u a = some value) →
143:           complete (install address values u) J a = complete u K a := by
144:         intro a present
145:         obtain ⟨value,hit⟩ := present
146:         rw [complete_cached _ J a value (retained a value hit),complete_cached u K a value hit]
147:       have same : ∀ n, chainState (complete (install address values u) J) absorb n =
148:           chainState (complete u K) absorb n := by
149:         intro n
150:         induction n with
151:         | zero => exact hbg absorb base
152:         | succ n ih => simp only [chainState,ih]; exact hbg _ (background _)
153:       exact same i.val
154:     subst ss
155:     have beq : bs = values := by
156:       funext i
157:       have entry := newCons _ (rcpt.2.2 i)
158:       exact entry.trans (complete_cached _ J (address i) (values i)
159:         (install_at address distinct values u i))
160:     simpa only [beq] using ok
161:   · have zero : lazyMean p u
162:         (fun r => if ChainScannerEvent iv Q before original absorb P r then 1 else 0) ≤ 0 := by
163:       apply lazyMean_bound
164:       intro H
165:       have absent : ¬ ChainScannerEvent iv Q before original absorb P (eval (complete u H) p) :=
166:         fun hit => possible ⟨H,hit⟩
167:       simp only [if_neg absent,le_refl]
168:     apply le_trans zero
169:     apply FS.mean_nonneg
170:     intro blocks
171:     split <;> norm_num
172: 
173: /-- Symbolic finite list of background addresses; its enormous cardinality
174: is never evaluated. Squeeze addresses are disjoint from every member. -/
175: def backgroundAddresses (absorb : Bytes) : List Bytes :=
176:   absorb :: (Finset.univ.toList.map Fixed.advanceInput)
177: 
178: /-- Every adaptive continuation is dominated by the independent scanner
179: mass, retaining the no-Coll and linkage event as a subevent. The absorb,
180: set/scanner and strict prefix are fixed before continuation answers. -/
181: theorem EarliestQ22ScannerDomination {O : Type}
182:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
183:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
184:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
185:     (before : List (Bytes × State)) (t : Table Bytes State)
186:     (cached : ∀ av ∈ before, t av.1 = some av.2)
187:     (p : Program Bytes State O) (P : (Fin 8 → State) → Prop) :
188:     lazyMean p t (fun r => if ChainScannerEvent iv Q before t absorb P r then 1 else 0) ≤
189:       mean (fun blocks => if P blocks then (1 : ℚ) else 0) := by
190:   rw [prefill_law (backgroundAddresses absorb) p t]
191:   apply lazyMean_bound
192:   intro H
193:   let u := (eval (complete t H) (prefill (backgroundAddresses absorb) t)).2
194:   apply cached_background_domination iv Q x absorb kind frame notAdvance notSqueeze before t u
195:   · intro av mem
196:     exact prefill_extension _ t H _ _ (cached av mem)
197:   · exact ⟨complete t H absorb,prefill_present _ t (complete t H) absorb (by simp [backgroundAddresses])⟩
198:   · intro s
199:     exact ⟨complete t H (Fixed.advanceInput s),prefill_present _ t (complete t H) _
200:       (by simp [backgroundAddresses])⟩
201:   · intro s
202:     apply prefill_outside
203:     simp only [backgroundAddresses,List.mem_cons,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,not_or,not_exists]
204:     constructor
205:     · exact (Round84.frames_separate frame (Round84.Frame.squeeze s) notSqueeze).symm
206:     · intro y
207:       exact (Round84.frames_separate (x := x) (Round84.Frame.advance y) (Round84.Frame.squeeze s)
208:         (by intro eq; cases eq))
209: 
210: #print axioms EarliestQ22ScannerDomination
211: end AspisRR.Round102
212: end
```

## AspisRR102Q22Kernel.lean

SHA256 `061e910051506e6850f8805769a5a3b86f4846e430a3e2fee8011e60281eff43`. Every binder and hypothesis is below.

```text
1: import AspisRR102ScannerDomination
2: import R0C.V3.Q22Law
3: 
4: /-! Apply the actual bounded Q22 scanner's independent coverage kernel to
5: round 102's unnormalised lazy-chain event. -/
6: set_option autoImplicit false
7: noncomputable section
8: namespace AspisRR.Round102
9: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
10: open AspisV8R19 AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
11: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
12: open AspisV8R19.Q22WordScan
13: attribute [local instance] Classical.propDecidable
14: 
15: /-- The first coordinate of scanOut; advance values affect only its final
16: state coordinate. Early stop, duplicate handling and exhaustion are retained. -/
17: def scanOnly : Nat → ScanState → List State → Except Nat (List Nat)
18:   | 0, q, _ => finish q
19:   | n+1, q, [] => finish q
20:   | n+1, q, b::bs =>
21:     if q.draws < 64 then
22:       if (scan q (SamplerWords.words 18 b)).2 then finish (scan q (SamplerWords.words 18 b)).1
23:       else scanOnly n (scan q (SamplerWords.words 18 b)).1 bs
24:     else finish q
25: 
26: theorem scanOut_first (n : Nat) (q : ScanState) (bs xs : List State)
27:     (s : State) (long : n ≤ xs.length) :
28:     (R0C.V3.Q22.scanOut n q bs xs s).1 = scanOnly n q bs := by
29:   induction n generalizing q bs xs s with
30:   | zero => rfl
31:   | succ n ih =>
32:     cases bs with
33:     | nil => rfl
34:     | cons b bs =>
35:       cases xs with
36:       | nil => simp at long
37:       | cons x xs =>
38:         simp only [R0C.V3.Q22.scanOut,scanOnly]
39:         split
40:         · split
41:           · rfl
42:           · exact ih _ _ _ _ (by simpa using Nat.le_of_succ_le_succ long)
43:         · rfl
44: 
45: private theorem chainE_congr_lengths (n : Nat) (F G : List State → List State → ℚ)
46:     (same : ∀ bs xs, bs.length = n → xs.length = n → F bs xs = G bs xs) :
47:     R0C.V3.Q22.chainE F n = R0C.V3.Q22.chainE G n := by
48:   induction n generalizing F G with
49:   | zero => exact same [] [] rfl rfl
50:   | succ n ih =>
51:     simp only [R0C.V3.Q22.chainE]
52:     apply mean_congr; intro b
53:     apply mean_congr; intro x
54:     apply ih
55:     intro bs xs hb hx
56:     exact same _ _ (by simp [hb]) (by simp [hx])
57: 
58: theorem vector_chainE (n : Nat) (F : List State → ℚ) :
59:     mean (fun v : Fin n → State => F (List.ofFn v)) =
60:       R0C.V3.Q22.chainE (fun bs _ => F bs) n := by
61:   induction n generalizing F with
62:   | zero =>
63:     change mean (fun _ : Fin 0 → State => F []) = F []
64:     exact mean_const _
65:   | succ n ih =>
66:     rw [mean_fin_succ]
67:     simp only [R0C.V3.Q22.chainE,List.ofFn_cons]
68:     apply mean_congr; intro b
69:     rw [ih (fun bs => F (b :: bs))]
70:     exact (mean_const (X := State) _).symm
71: 
72: def RawScannerInside (M : Finset (Fin (2^18))) (blocks : Fin 8 → State) : Prop :=
73:   ∃ xs, scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks) = .ok xs ∧
74:     ∀ x ∈ xs, (⟨x % (2^18),Nat.mod_lt _ (by positivity)⟩ : Fin (2^18)) ∈ M
75: 
76: theorem rawScanner_indicator (M : Finset (Fin (2^18))) (blocks : Fin 8 → State) :
77:     (if RawScannerInside M blocks then (1 : ℚ) else 0) =
78:       R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks)) := by
79:   unfold RawScannerInside
80:   cases scanOnly 8 R0C.V3.Q22.q0 (List.ofFn blocks) with
81:   | error e => simp [R0C.QuerySource.containsOnly]
82:   | ok xs => simp [R0C.QuerySource.containsOnly,CausalFirstHitUnionBound.indicator]
83: 
84: theorem rawScanner_kernel (M : Finset (Fin (2^18))) :
85:     mean (fun blocks => if RawScannerInside M blocks then (1 : ℚ) else 0) ≤
86:       (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
87:   simp only [rawScanner_indicator]
88:   rw [vector_chainE 8 (fun bs => R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 bs))]
89:   have same : R0C.V3.Q22.chainE
90:       (fun bs _ => R0C.QuerySource.containsOnly M (scanOnly 8 R0C.V3.Q22.q0 bs)) 8 =
91:       R0C.V3.Q22.chainE (fun bs xs => R0C.QuerySource.containsOnly M
92:         (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs (fun _ => 0)).1) 8 := by
93:     apply chainE_congr_lengths
94:     intro bs xs _ hx
95:     rw [scanOut_first _ _ _ _ _ (by omega)]
96:   rw [same,R0C.V3.Q22.chainE_scanOut 8 (fun _ => 0) R0C.V3.Q22.q0
97:     (fun r => R0C.QuerySource.containsOnly M r.1)]
98:   exact R0C.QuerySource.successful_subset_le (fun _ => 0) M
99: 
100: /-- At a strict prefix before every squeeze's first definition, the actual
101: continuation's successful containment/linkage/no-Coll mass has the kernel
102: bound. Initial freshness stays inside the event; it is not conditioned on. -/
103: theorem earliestQ22_coverage {O : Type}
104:     (iv : State) (Q : Nat) (x : AspisRR.Public) (absorb : Bytes)
105:     (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
106:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
107:     (before : List (Bytes × State)) (t : Table Bytes State)
108:     (cached : ∀ av ∈ before, t av.1 = some av.2)
109:     (p : Program Bytes State O) (M : Finset (Fin (2^18))) :
110:     lazyMean p t (fun r => if ChainScannerEvent iv Q before t absorb (RawScannerInside M) r then 1 else 0) ≤
111:       (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) :=
112:   le_trans (EarliestQ22ScannerDomination iv Q x absorb kind frame notAdvance notSqueeze
113:     before t cached p (RawScannerInside M)) (rawScanner_kernel M)
114: 
115: #print axioms scanOut_first
116: #print axioms vector_chainE
117: #print axioms rawScanner_indicator
118: #print axioms rawScanner_kernel
119: #print axioms earliestQ22_coverage
120: end AspisRR.Round102
121: end
```

## AspisRR102JointScannerLaw.lean

SHA256 `36047b55d5ce64627a41bb30d06022bc45d8ad0d631a67642e3b09378f1f095c`. Every binder and hypothesis is below.

```text
1: import AspisRR102Q22Kernel
2: 
3: /-! Transport through the existing complete honest-call joint law. No new
4: probabilistic contract, independence premise or distinctness premise. -/
5: set_option autoImplicit false
6: noncomputable section
7: namespace AspisRR.Round102
8: open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
9: open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
10: open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
11: open AspisRR.Repaired AspisRR.ReadScope
12: attribute [local instance] Classical.propDecidable
13: 
14: /-- Exact joint-record law plus the existing chronological log provider
15: transports the interpreter theorem. The history table stores its prior log.
16: All tape values, rejected paths and private execution are retained. -/
17: theorem conditionalTable_earliestQ22 {Tape : Type}
18:     (S : AspisRR.Repaired.Simulator Tape) (n c : Nat)
19:     (code : Fin n → AspisRR.Public → AspisRR.History → Program Bytes State (JointCall Tape))
20:     (law : ConditionalTableLawFixed S n code)
21:     (provider : ChronologicalProviderFixed n c code)
22:     (iv : State) (Q : Nat) (x : AspisRR.Public) (h : AspisRR.History)
23:     (cached : ∀ av ∈ h.log, h.table av.1 = some av.2)
24:     (absorb : Bytes) (kind : Round84.Kind) (frame : Round84.Frame x kind absorb)
25:     (notAdvance : kind ≠ .advance) (notSqueeze : kind ≠ .squeeze)
26:     (M : Finset (Fin (2^18))) :
27:     ((S x h).map (fun ow => ow.2 *
28:       (if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) (ow.1.log,ow.1)
29:        then (1 : ℚ) else 0))).sum ≤
30:       (M.card.choose 22 : ℚ) / (Nat.choose 262144 22 : ℚ) := by
31:   letI : Nonempty (Fin n) := ⟨⟨0,law.1⟩⟩
32:   rw [law.2.2 x h (fun r =>
33:     if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) (r.log,r)
34:     then (1 : ℚ) else 0)]
35:   calc
36:     _ = mean (fun seed => lazyMean (code seed x h) h.table
37:         (fun r => if ChainScannerEvent iv Q h.log h.table absorb (RawScannerInside M) r then (1 : ℚ) else 0)) := by
38:       apply mean_congr
39:       intro seed
40:       apply lazyMean_eval_congr
41:       intro H
42:       rw [(provider.2 seed x h H).1]
43:     _ ≤ _ := le_trans (FS.mean_mono (fun seed =>
44:       earliestQ22_coverage iv Q x absorb kind frame notAdvance notSqueeze h.log h.table cached
45:         (code seed x h) M)) (le_of_eq (mean_const _))
46: 
47: #print axioms conditionalTable_earliestQ22
48: end AspisRR.Round102
49: end
```
