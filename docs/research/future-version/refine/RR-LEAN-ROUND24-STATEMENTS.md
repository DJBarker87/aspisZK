# Round 24 — complete new source statements and checks

All declarations below are MODEL/interpreter results. No emitted-code refinement,
mixed fresh-root KS endpoint, reuse composition or RR_honest endpoint is asserted.
The annotated source gives the full statement, hypotheses and file:line for every
new public theorem; all successful #checks and axioms follow each source.

## AspisRR24NonLeak.lean

SHA256 `e9182cca1efda77ea60292d19c8a65ca4878e75ca67bbfa2fce2b63c1d312686`; final attempt `RR24-nonleak-2`.

```lean
  1 import AspisRR23Execution
  2 import AspisRRHonestIdeal
  3 
  4 /-! Analysis-only private execution. The public projection here is the existing
  5 CallRecord (including its chronological log), not a claim that every record
  6 coordinate is sent over the wire. The adversary receives only reply; KS receives
  7 the ordinary combined log and final forgery. No claim of private-run independence
  8 of the record's distribution is made. -/
  9 set_option autoImplicit false
 10 noncomputable section
 11 namespace AspisRR.Repaired.NonLeak
 12 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 13 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 14 open AspisR1 OraclePortStoredExperimentC4
 15 variable {Tape : Type}
 16 
 17 /-- Erase only the independent instrumented private execution. -/
 18 def publicProjection (r : JointCall Tape) : AspisRR.CallRecord := r.toCallRecord
 19 
 20 def adversaryView (r : JointCall Tape) : Reply := (publicProjection r).reply
 21 
 22 /-- The remaining run contains all subsequent A, S and verifier reads. -/
 23 def recordRun (before : List (Bytes × State)) (r : AspisRR.CallRecord)
 24     (after : Run) : Run := (before ++ r.log ++ after.1, after.2)
 25 
 26 def extractorInput (before : List (Bytes × State)) (r : JointCall Tape)
 27     (after : Run) : RawCutProverCompiler.RunView :=
 28   extractorView (recordRun before (publicProjection r) after)
 29 
 30 theorem adversary_factors :
 31     (adversaryView : JointCall Tape → Reply) =
 32       (fun r : AspisRR.CallRecord => r.reply) ∘ publicProjection := rfl
 33 
 34 theorem extractor_factors (before : List (Bytes × State)) (after : Run) :
 35     (fun r : JointCall Tape => extractorInput before r after) =
 36       (fun r : AspisRR.CallRecord => extractorView (recordRun before r after)) ∘
 37         publicProjection := rfl
 38 
 39 theorem same_projection (r s : JointCall Tape)
 40     (same : publicProjection r = publicProjection s)
 41     (before : List (Bytes × State)) (after : Run) :
 42     adversaryView r = adversaryView s ∧
 43       extractorInput before r after = extractorInput before s after := by
 44   constructor
 45   · exact congrArg AspisRR.CallRecord.reply same
 46   · exact congrArg (fun p => extractorView (recordRun before p after)) same
 47 
 48 /-- This is the actual operational publication, not a freely supplied observer.
 49 Program equality preserves every read before any adaptive continuation runs. -/
 50 theorem operational_continuation {O : Type} (n : Nat)
 51     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 52     (sim : Fin n → Public → History → Program Bytes State Reply)
 53     (realization : OperationalRealizationFixed n code sim)
 54     (t : Fin n) (x : Public) (h : History)
 55     (next : Reply → Program Bytes State O) :
 56     bind (sim t x h) next =
 57       bind (code t x h) (fun r => next ((publicProjection r).reply)) := by
 58   rw [realization.2 t x h, AspisR33.program_bind_assoc]
 59   rfl
 60 
 61 /-- Provider identifies the KS prefix with the SAME code's ordinary query
 62 trace, including rejected and cached work. No private execution is read. -/
 63 theorem operational_extractor_input (n c : Nat)
 64     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 65     (provider : ChronologicalProviderFixed n c code)
 66     (t : Fin n) (x : Public) (h : History) (H : Bytes → State) (after : Run) :
 67     extractorInput h.log (eval (complete h.table H) (code t x h)).2 after =
 68       extractorView (h.log ++ (eval (complete h.table H) (code t x h)).1 ++ after.1,
 69         after.2) := by
 70   unfold extractorInput recordRun publicProjection
 71   rw [(provider.2 t x h H).1]
 72 
 73 /-- The actual adversary continuation and verifier run on a projected-record
 74 Program. Equality is before interpretation, so KS's complete input, including
 75 all prefix/suffix reads, is equal for every oracle and extractor coin. -/
 76 theorem operational_KS_continuation (n : Nat)
 77     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 78     (sim : Fin n → Public → History → Program Bytes State Reply)
 79     (realization : OperationalRealizationFixed n code sim)
 80     (t : Fin n) (x : Public) (h : History)
 81     (next : Reply → Program Bytes State Outcome)
 82     (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
 83     extractorView (eval H (experiment D d (bind (sim t x h) next))) =
 84       extractorView (eval H (experiment D d
 85         (bind (bind (code t x h) (fun r => .done (publicProjection r)))
 86           (fun r => next r.reply)))) := by
 87   rw [operational_continuation n code sim realization t x h next,
 88     AspisR33.program_bind_assoc]
 89   rfl
 90 
 91 #check @operational_KS_continuation
 92 #print axioms operational_KS_continuation
 93 #check @adversary_factors
 94 #print axioms adversary_factors
 95 #check @extractor_factors
 96 #print axioms extractor_factors
 97 #check @same_projection
 98 #print axioms same_projection
 99 #check @operational_continuation
100 #print axioms operational_continuation
101 #check @operational_extractor_input
102 #print axioms operational_extractor_input
103 end AspisRR.Repaired.NonLeak
104 end
```

```text
@operational_KS_continuation : ∀ {Tape : Type} (n : ℕ)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  (sim : Fin n → Public → History → Program Bytes State Reply),
  OperationalRealizationFixed n code sim →
    ∀ (t : Fin n) (x : Public) (h : History) (next : Reply → Program Bytes State Outcome)
      (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State),
      extractorView (eval H (experiment D d (AspisV8R19.OracleProgramOps.bind (sim t x h) next))) =
        extractorView
          (eval H
            (experiment D d
              (AspisV8R19.OracleProgramOps.bind
                (AspisV8R19.OracleProgramOps.bind (code t x h) fun r => Program.done (publicProjection r)) fun r =>
                next r.reply)))
'AspisRR.Repaired.NonLeak.operational_KS_continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
@adversary_factors : ∀ {Tape : Type}, adversaryView = (fun r => r.reply) ∘ publicProjection
'AspisRR.Repaired.NonLeak.adversary_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
@extractor_factors : ∀ {Tape : Type} (before : List (Bytes × State)) (after : Run),
  (fun r => extractorInput before r after) = (fun r => extractorView (recordRun before r after)) ∘ publicProjection
'AspisRR.Repaired.NonLeak.extractor_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
@same_projection : ∀ {Tape : Type} (r s : JointCall Tape),
  publicProjection r = publicProjection s →
    ∀ (before : List (Bytes × State)) (after : Run),
      adversaryView r = adversaryView s ∧ extractorInput before r after = extractorInput before s after
'AspisRR.Repaired.NonLeak.same_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_continuation : ∀ {Tape O : Type} (n : ℕ)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
  (sim : Fin n → Public → History → Program Bytes State Reply),
  OperationalRealizationFixed n code sim →
    ∀ (t : Fin n) (x : Public) (h : History) (next : Reply → Program Bytes State O),
      AspisV8R19.OracleProgramOps.bind (sim t x h) next =
        AspisV8R19.OracleProgramOps.bind (code t x h) fun r => next (publicProjection r).reply
'AspisRR.Repaired.NonLeak.operational_continuation' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_extractor_input : ∀ {Tape : Type} (n c : ℕ)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (t : Fin n) (x : Public) (h : History) (H : Bytes → State) (after : Run),
      extractorInput h.log (eval (complete h.table H) (code t x h)).2 after =
        extractorView (h.log ++ (eval (complete h.table H) (code t x h)).1 ++ after.1, after.2)
'AspisRR.Repaired.NonLeak.operational_extractor_input' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR24MarkedMass.lean

SHA256 `82e01529e4d3aa3741acb7fa66777e2ebd1b8d52ca741de7ad9a3a38ba29f41e`; final attempt `RR24-marked-10`.

```lean
  1 import AspisRRKSSelectedScan
  2 
  3 /-! Predictable origin marks for first-hit accounting. A mark is fixed at the
  4 ask constructor BEFORE its answer. Future-event restrictions are not used as
  5 budgets. This generic lemma does not itself attach marks to an RR execution. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.MarkedMass
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
 12 open AspisV8R19.CausalFirstHitUnionBound
 13 attribute [local instance] Classical.propDecidable
 14 
 15 /-- DATA only: paid marks are attached to actual query nodes, not recovered
 16 from the final proof or a post-answer event. -/
 17 inductive Marked (I A O : Type) where
 18   | done (o : O)
 19   | ask (paid : Bool) (i : I) (next : A → Marked I A O)
 20 
 21 variable {X M C I A Y O : Type} [DecidableEq I]
 22 
 23 def erase : Marked I A O → Program I A O
 24   | .done o => .done o
 25   | .ask _ i next => .ask i (fun a => erase (next a))
 26 
 27 def Start [Inhabited A] (dec : Dec X M C I A Y)
 28     (bad : Prefix X M C → M → Table I A → C → Prop)
 29     (t : Table I A) (i : I) (log : List (I × A)) : Prop :=
 30   t i = none ∧ ∃ own pend g P m c, dec i t = some (own,pend,g) ∧
 31     bfollow g log own pend t = some (P,m,c) ∧ bad P m t c
 32 
 33 /-- The canonical decoder and its actual completion test, gated only by the
 34 origin mark. Completion may occur much later, including in another call. -/
 35 def Hit [Inhabited A] (dec : Dec X M C I A Y)
 36     (bad : Prefix X M C → M → Table I A → C → Prop) :
 37     Marked I A O → Table I A → List (I × A) → Prop
 38   | .done _, _, _ => False
 39   | .ask paid i next, t, log => match log with
 40     | [] => False
 41     | (_,a)::rest =>
 42       (paid = true ∧ Start dec bad t i ((i,a)::rest)) ∨
 43         Hit dec bad (next a) (put t i a) rest
 44 
 45 /-- Pure query budget: every paid query consumes epsilon, even if cached or
 46 undecodable. Unpaid calls consume no scan budget. This is a structural domain
 47 condition, not an assumption bounding the event's probability. -/
 48 def Budget (epsilon : ℚ) : Marked I A O → ℚ → Prop
 49   | .done _, W => 0 ≤ W
 50   | .ask paid _ next, W => ∀ a, Budget epsilon (next a)
 51       (W - if paid then epsilon else 0)
 52 
 53 attribute [local irreducible] Start Hit bfollow
 54 
 55 private theorem start_mass [Inhabited A] [Fintype A] [Nonempty A]
 56     (dec : Dec X M C I A Y)
 57     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
 58     (nonneg : 0 ≤ epsilon)
 59     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
 60       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
 61     (i : I) (next : A → Program I A O) (t : Table I A) (fresh : t i = none) :
 62     mean (fun a => lazyMean (next a) (put t i a)
 63       (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon := by
 64   by_cases absent : dec i t = none
 65   · simpa [Start, absent, lazyMean_const, mean_const, indicator_false] using nonneg
 66   · obtain ⟨⟨own,pend,g⟩,decoded⟩ := Option.ne_none_iff_exists'.mp absent
 67     have equiv : ∀ log, Start dec bad t i log ↔
 68         ∃ out, bfollow g log own pend t = some out ∧ bad out.1 out.2.1 t out.2.2 := by
 69       intro log
 70       unfold Start
 71       constructor
 72       · rintro ⟨_,own',pend',g',P,m,c,hd,hf,hb⟩
 73         rw [decoded] at hd
 74         cases hd
 75         exact ⟨(P,m,c),hf,hb⟩
 76       · rintro ⟨⟨P,m,c⟩,hf,hb⟩
 77         exact ⟨fresh,own,pend,g,P,m,c,decoded,hf,hb⟩
 78     have bound := chainB g (fun out => bad out.1 out.2.1 t out.2.2)
 79       (.ask i next) t own pend
 80     simp only [lazyMean, fresh] at bound
 81     calc
 82       _ = mean (fun a => lazyMean (next a) (put t i a)
 83           (fun r => indicator (∃ out, bfollow g ((i,a)::r.1) own pend t = some out ∧
 84             bad out.1 out.2.1 t out.2.2))) :=
 85         mean_congr (fun a => lazyMean_congr _ _ (fun r => indicator_iff (equiv _)))
 86       _ ≤ _ := bound
 87       _ ≤ epsilon := hbad i t own pend g decoded
 88 
 89 private theorem mean_add_constant [Fintype A] [Nonempty A] (f : A → ℚ) (c : ℚ) :
 90     mean (fun a => f a + c) = mean f + c := by
 91   rw [mean_add, mean_const]
 92 
 93 attribute [local irreducible] erase lazyMean mean indicator
 94 
 95 private theorem paid_step [Inhabited A] [Fintype A] [Nonempty A]
 96     (dec : Dec X M C I A Y)
 97     (bad : Prefix X M C → M → Table I A → C → Prop)
 98     (epsilon W : ℚ) (i : I) (next : A → Marked I A O) (t : Table I A)
 99     (head : mean (fun a => lazyMean (erase (next a)) (put t i a)
100       (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) ≤ epsilon)
101     (tail : ∀ a, lazyMean (erase (next a)) (put t i a)
102       (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon) :
103     mean (fun a => lazyMean (erase (next a)) (put t i a)
104       (fun r => indicator (Hit dec bad (.ask true i next) t ((i,a)::r.1)))) ≤ W := by
105   calc
106     _ ≤ mean (fun a => lazyMean (erase (next a)) (put t i a)
107         (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon)) := by
108       apply mean_mono
109       intro a
110       calc
111         _ ≤ lazyMean (erase (next a)) (put t i a)
112             (fun r => indicator (Start dec bad t i ((i,a)::r.1)) +
113               indicator (Hit dec bad (next a) (put t i a) r.1)) := by
114           apply lazyMean_mono
115           intro r
116           simpa only [Hit, true_and] using indicator_or_le
117             (Start dec bad t i ((i,a)::r.1)) (Hit dec bad (next a) (put t i a) r.1)
118         _ = lazyMean (erase (next a)) (put t i a)
119             (fun r => indicator (Start dec bad t i ((i,a)::r.1))) +
120             lazyMean (erase (next a)) (put t i a)
121               (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) :=
122           lazyMean_add _ _ _ _
123         _ ≤ lazyMean (erase (next a)) (put t i a)
124             (fun r => indicator (Start dec bad t i ((i,a)::r.1))) + (W-epsilon) :=
125           add_le_add (le_refl (lazyMean (erase (next a)) (put t i a)
126             (fun r => indicator (Start dec bad t i ((i,a)::r.1))))) (tail a)
127     _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
128         (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) + (W-epsilon) :=
129       mean_add_constant (fun a => lazyMean (erase (next a)) (put t i a)
130         (fun r => indicator (Start dec bad t i ((i,a)::r.1)))) (W-epsilon)
131     _ ≤ epsilon + (W-epsilon) := add_le_add head (le_refl (W-epsilon))
132     _ = W := by ring
133 
134 
135 /-- A true subevent union bound: only predictable paid starts are charged.
136 No conditioning on future root freshness, and no resetting the shared table. -/
137 theorem paid_hit_mass [Inhabited A] [Fintype A] [Nonempty A]
138     (dec : Dec X M C I A Y)
139     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
140     (nonneg : 0 ≤ epsilon)
141     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
142       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
143     (q : Marked I A O) (t : Table I A) (W : ℚ) (budget : Budget epsilon q W) :
144     lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ W := by
145   induction q generalizing t W with
146   | done o => simpa [erase, lazyMean, Hit, indicator, Budget] using budget
147   | ask paid i next ih =>
148     cases ht : t i with
149     | some a =>
150       have tail := ih a t (W - if paid then epsilon else 0) (budget a)
151       have bound : W - (if paid then epsilon else 0) ≤ W := by
152         cases paid <;> simp_all
153       apply le_trans _ (tail.trans bound)
154       apply le_of_eq
155       simp only [erase, lazyMean, ht]
156       apply lazyMean_congr
157       intro r
158       simp only [Hit, Start, ht, reduceCtorEq, false_and, and_false, false_or,
159         put_self t i a ht]
160     | none =>
161       cases paid with
162       | false =>
163         simp only [erase, lazyMean, ht]
164         calc
165           _ = mean (fun a => lazyMean (erase (next a)) (put t i a)
166               (fun r => indicator (Hit dec bad (next a) (put t i a) r.1))) := by
167             apply mean_congr
168             intro a
169             apply lazyMean_congr
170             intro r
171             simp [Hit]
172           _ ≤ mean (fun _ : A => W) := mean_mono (fun a =>
173             ih a (put t i a) W (by simpa [Budget] using budget a))
174           _ = W := mean_const _
175       | true =>
176         have head := start_mass dec bad epsilon nonneg hbad i (fun a => erase (next a)) t ht
177         have tail : ∀ a, lazyMean (erase (next a)) (put t i a)
178             (fun r => indicator (Hit dec bad (next a) (put t i a) r.1)) ≤ W-epsilon :=
179           fun a => ih a (put t i a) (W-epsilon) (by simpa [Budget] using budget a)
180         simp only [erase, lazyMean, ht]
181         exact paid_step dec bad epsilon W i next t head tail
182 
183 /-- Complementary origin marks on exactly the same query tree. -/
184 def flip : Marked I A O → Marked I A O
185   | .done o => .done o
186   | .ask paid i next => .ask (!paid) i (fun a => flip (next a))
187 
188 omit [DecidableEq I] in
189 theorem erase_flip (q : Marked I A O) : erase (flip q) = erase q := by
190   induction q with
191   | done o => rfl
192   | ask paid i next ih =>
193     simp only [flip, erase]
194     congr 1
195     funext a
196     exact ih a
197 
198 /-- Exact partition of the LIBRARY first-hit test. A later final-transcript
199 filter is free to select a subevent, but cannot retrospectively set the marks. -/
200 theorem hit_partition [Inhabited A] (dec : Dec X M C I A Y)
201     (bad : Prefix X M C → M → Table I A → C → Prop)
202     (q : Marked I A O) (t : Table I A) (H : I → A) :
203     hitsChain3 dec bad t (eval H (erase q)).1 ↔
204       Hit dec bad q t (eval H (erase q)).1 ∨
205       Hit dec bad (flip q) t (eval H (erase q)).1 := by
206   induction q generalizing t with
207   | done o => simp only [erase, eval, hitsChain3, Hit, flip, or_self]
208   | ask paid i next ih =>
209     simp only [erase, eval, hitsChain3, Hit, flip]
210     rw [ih (H i) (put t i (H i))]
211     cases paid <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
212       true_and, false_and, false_or, Start, or_assoc, or_left_comm]
213 
214 theorem scan_partition [Inhabited A] (dec : Dec X M C I A Y)
215     (bad : Prefix X M C → M → Table I A → C → Prop)
216     (q : Marked I A O) (t : Table I A) (H : I → A) :
217     (∃ s ∈ AspisRR.KSSelectedScan.scan dec 0 t (eval H (erase q)).1,
218       AspisRR.KSSelectedScan.siteHit dec bad s) ↔
219       Hit dec bad q t (eval H (erase q)).1 ∨
220       Hit dec bad (flip q) t (eval H (erase q)).1 :=
221   (AspisRR.KSSelectedScan.hit_iff dec bad 0 t _).symm.trans (hit_partition dec bad q t H)
222 
223 /-- Structural budget on paid queries, covering every adaptive answer branch. -/
224 def CountBound : Marked I A O → Nat → Prop
225   | .done _, _ => True
226   | .ask paid _ next, n => if paid then
227       0 < n ∧ ∀ a, CountBound (next a) (n-1)
228     else ∀ a, CountBound (next a) n
229 
230 theorem count_budget (q : Marked I A O) (epsilon : ℚ) (nonneg : 0 ≤ epsilon)
231     (n : Nat) (bound : CountBound q n) : Budget epsilon q ((n : ℚ)*epsilon) := by
232   induction q generalizing n with
233   | done o => exact mul_nonneg (Nat.cast_nonneg n) nonneg
234   | ask paid i next ih =>
235     cases paid with
236     | false =>
237       intro a
238       simpa only [Bool.false_eq_true, if_false, sub_zero] using ih a n (bound a)
239     | true =>
240       rcases bound with ⟨positive,tail⟩
241       intro a
242       have smaller := ih a (n-1) (tail a)
243       have cast : ((n-1 : Nat) : ℚ) = (n : ℚ)-1 := by
244         rw [Nat.cast_sub (by omega)]
245         simp
246       simpa only [if_true, cast, sub_mul, one_mul] using smaller
247 
248 theorem paid_hit_count_mass [Inhabited A] [Fintype A] [Nonempty A]
249     (dec : Dec X M C I A Y)
250     (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ)
251     (nonneg : 0 ≤ epsilon)
252     (hbad : ∀ (a : I) (T : Table I A) own pend g, dec a T = some (own,pend,g) →
253       blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon)
254     (q : Marked I A O) (t : Table I A) (n : Nat) (bound : CountBound q n) :
255     lazyMean (erase q) t (fun r => indicator (Hit dec bad q t r.1)) ≤ (n : ℚ)*epsilon :=
256   paid_hit_mass dec bad epsilon nonneg hbad q t _ (count_budget q epsilon nonneg n bound)
257 
258 #check @scan_partition
259 #print axioms scan_partition
260 #check @erase_flip
261 #print axioms erase_flip
262 #check @hit_partition
263 #print axioms hit_partition
264 #check @count_budget
265 #print axioms count_budget
266 #check @paid_hit_count_mass
267 #print axioms paid_hit_count_mass
268 #check @paid_hit_mass
269 #print axioms paid_hit_mass
270 end AspisRR.MarkedMass
271 end
```

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR24MarkedMass.lean:238:38: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR24MarkedMass.lean:246:18: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR24MarkedMass.lean:230:0: warning: automatically included section variable(s) unused in theorem `AspisRR.MarkedMass.count_budget`:
  [DecidableEq I]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq I] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
@scan_partition : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] (dec : Dec X M C I A Y)
  (bad : Prefix X M C → M → Table I A → C → Prop) (q : Marked I A O) (t : Table I A) (H : I → A),
  (∃ s ∈ KSSelectedScan.scan dec 0 t (eval H (erase q)).1, KSSelectedScan.siteHit dec bad s) ↔
    Hit dec bad q t (eval H (erase q)).1 ∨ Hit dec bad (flip q) t (eval H (erase q)).1
'AspisRR.MarkedMass.scan_partition' depends on axioms: [propext, Quot.sound]
@erase_flip : ∀ {I A O : Type} (q : Marked I A O), erase (flip q) = erase q
'AspisRR.MarkedMass.erase_flip' depends on axioms: [Quot.sound]
@hit_partition : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] (dec : Dec X M C I A Y)
  (bad : Prefix X M C → M → Table I A → C → Prop) (q : Marked I A O) (t : Table I A) (H : I → A),
  hitsChain3 dec bad t (eval H (erase q)).1 ↔
    Hit dec bad q t (eval H (erase q)).1 ∨ Hit dec bad (flip q) t (eval H (erase q)).1
'AspisRR.MarkedMass.hit_partition' depends on axioms: [propext, Quot.sound]
@count_budget : ∀ {I A O : Type} [DecidableEq I] (q : Marked I A O) (epsilon : ℚ),
  0 ≤ epsilon → ∀ (n : ℕ), CountBound q n → Budget epsilon q (↑n * epsilon)
'AspisRR.MarkedMass.count_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_hit_count_mass : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] [inst_2 : Fintype A]
  [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ),
  0 ≤ epsilon →
    (∀ (a : I) (T : Table I A) (own : BS I A Y) (pend : List (I × Option A)) (g : Y → List A → Prefix X M C × M × C),
        dec a T = some (own, pend, g) →
          blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon) →
      ∀ (q : Marked I A O) (t : Table I A) (n : ℕ),
        CountBound q n → (lazyMean (erase q) t fun r => indicator (Hit dec bad q t r.1)) ≤ ↑n * epsilon
'AspisRR.MarkedMass.paid_hit_count_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_hit_mass : ∀ {X M C I A Y O : Type} [inst : DecidableEq I] [inst_1 : Inhabited A] [inst_2 : Fintype A]
  [Nonempty A] (dec : Dec X M C I A Y) (bad : Prefix X M C → M → Table I A → C → Prop) (epsilon : ℚ),
  0 ≤ epsilon →
    (∀ (a : I) (T : Table I A) (own : BS I A Y) (pend : List (I × Option A)) (g : Y → List A → Prefix X M C × M × C),
        dec a T = some (own, pend, g) →
          blaw g (fun out => indicator (bad out.1 out.2.1 T out.2.2)) own pend ≤ epsilon) →
      ∀ (q : Marked I A O) (t : Table I A) (W : ℚ),
        Budget epsilon q W → (lazyMean (erase q) t fun r => indicator (Hit dec bad q t r.1)) ≤ W
'AspisRR.MarkedMass.paid_hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR24SimulatorHitMass.lean

SHA256 `874ae1833f34f2f0a48c8153e2d56afd8dac2eb97bc906d0a048e44acf5120c0`; final attempt `RR24-simmass-2`.

```lean
  1 import AspisRR23ParsedSeparation
  2 
  3 /-! The repaired S-site subevent, under the full interpreter law. This is
  4 one arm of the mixed first-hit argument, not a bound on plain KSFail. The
  5 visit list is analysis DATA; its operational assembly remains to be attached. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.Repaired.SimulatorHitMass
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.CausalFirstHitUnionBound
 13 open AspisR1 OraclePortStoredExperimentC4
 14 open AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
 15 variable {Tape : Type}
 16 attribute [local instance] Classical.propDecidable
 17 
 18 /-- Invocation/suffix DATA. Attaching after to all later operational reads
 19 is an execution-assembly obligation, not a property of this carrier. -/
 20 structure Visit (Tape : Type) where
 21   publicInput : Public
 22   history : History
 23   call : JointCall Tape
 24   weight : ℚ
 25   after : List (Bytes × State)
 26 
 27 structure Observation (Tape : Type) where
 28   visits : List (Visit Tape)
 29   input : Input
 30   whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge)
 31 
 32 /-- Existential choice of call/site can depend on the final adaptive result.
 33 No union over the calls is paid: every such hit implies the SAME Coll event. -/
 34 def FreshSimulatorHit (drawn : DrawsObserver Tape)
 35     (r : View Bytes State (Observation Tape)) : Prop :=
 36   ∃ v ∈ r.2.visits,
 37     (∀ root ∈ ParsedAttachment.parsedRoots r.2.input.stored,
 38       root ∉ (drawn v.publicInput v.history v.call).roots) ∧
 39     ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 v.history.table (v.call.log ++ v.after),
 40       s.index < v.call.log.length ∧
 41       siteHit AspisRows40.FinalStarts.decFinal
 42         (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
 43           r.2.input.statement r.2.whole) s
 44 
 45 /-- Restricted S-site mass, using the REPAIRED path Props and the existing
 46 chronological full-log assembly domain. The execution hypotheses are explicit:
 47 this does not assume a mixed KS estimate or a coverage-count bound. -/
 48 theorem fresh_simulator_hit_mass (iv : State) (Q : Nat)
 49     (S : Simulator Tape) (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
 50     (source : SourcePathsFixed S drawn path)
 51     (P : Program Bytes State (Observation Tape))
 52     (budget : ∀ H : Bytes → State, firstReads emptyTable (eval H P).1 ≤ Q)
 53     (support : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
 54       (v.call,v.weight) ∈ S v.publicInput v.history ∧ 0 < v.weight)
 55     (complete : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
 56       (v.history.log ++ v.call.log).Sublist (eval H P).1)
 57     (decoder : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
 58       DecoderPathsFixed H (eval H P).1 v.history v.call
 59         (path v.publicInput v.history v.call)
 60         (ParsedAttachment.finalObserver (eval H P).2.input (eval H P).2.whole
 61           v.history v.after)) :
 62     lazyMean P emptyTable (fun r => indicator (FreshSimulatorHit drawn r)) ≤
 63       BinCombinedMerkleCollision.kappa Q := by
 64   apply le_trans _ (BinCombinedMerkleCollision.mass iv Q P budget)
 65   apply AllAddressFiatShamir.lazyMean_mono_of_eval
 66   intro H
 67   apply indicator_mono
 68   rintro ⟨v,member,fresh,s,site,within,hit⟩
 69   exact ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
 70     v.publicInput v.history (v.call,v.weight) (support H v member).1
 71     (support H v member).2 H (eval H P) (FS.eval_consistent H P)
 72     (budget H) (complete H v member) v.after (eval H P).2.input (eval H P).2.whole
 73     (decoder H v member) fresh s site within hit
 74 
 75 #check @fresh_simulator_hit_mass
 76 #print axioms fresh_simulator_hit_mass
 77 end AspisRR.Repaired.SimulatorHitMass
 78 end
```

```text
@fresh_simulator_hit_mass : ∀ {Tape : Type} (iv : State) (Q : ℕ) (S : Simulator Tape) (drawn : DrawsObserver Tape)
  (path : PathsObserver Tape),
  SourcePathsFixed S drawn path →
    ∀ (P : Program Bytes State (Observation Tape)),
      (∀ (H : Bytes → State), firstReads emptyTable (eval H P).1 ≤ Q) →
        (∀ (H : Bytes → State),
            ∀ v ∈ (eval H P).2.visits, (v.call, v.weight) ∈ S v.publicInput v.history ∧ 0 < v.weight) →
          (∀ (H : Bytes → State), ∀ v ∈ (eval H P).2.visits, (v.history.log ++ v.call.log).Sublist (eval H P).1) →
            (∀ (H : Bytes → State),
                ∀ v ∈ (eval H P).2.visits,
                  DecoderPathsFixed H (eval H P).1 v.history v.call (path v.publicInput v.history v.call)
                    (ParsedAttachment.finalObserver (eval H P).2.input (eval H P).2.whole v.history v.after)) →
              (lazyMean P emptyTable fun r => indicator (FreshSimulatorHit drawn r)) ≤
                BinCombinedMerkleCollision.kappa Q
'AspisRR.Repaired.SimulatorHitMass.fresh_simulator_hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

