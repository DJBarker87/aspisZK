# Round 21 — canonical KS scan and conditional call-law connection (partial)

Merged origin/future-version first, fast-forward to
`7e6987c20cf6beac2f53506da616829b70de7a94`. Read the complete parent AGENTS.md,
round-20 lead review and host LEAD-NOTES.md, including its round-21 addition.
OLD environment retained: Lean 4.36.0-rc2, rr overlay then corrected bind objects,
then env/x6 and pinned verifier. No Rust, emission, existing Lean module, model
or guard definition was edited. This round does NOT establish tasks 3–4.

## Established claims and limits

All results are MODEL/interpreter or generic trace theorems, not source-to-model
refinements, not a composed security result and not release-artifact closure.

- `KSSelectedScan.ledger_eq` identifies the canonical selected-site ledger
  EXACTLY with `decoderFirstWeight`, not an upper cap with a similar name.
  `count_eq` identifies its count with `decoderFirstReads`. `scan_spec`
  retains the actual index, suffix and pre-answer table, including duplicates.
- `hit_iff` proves exact classifier coverage in BOTH directions for
  `hitsChain3`. `interpreter_hit_iff` specializes to a program's log.
  `ks_prefix_hit_iff` uses the original library `prefixHit` and its SAME
  recovered log. These are pointwise statements under any run law; no uniform
  oracle law is inferred merely from the identities.
- `KSProgrammedLaw.conditional_selected_hit` transports this actual hit test
  through `ConditionalTableLawFixed` at the SAME prior table and the SAME code.
  `provider_selected_hit` uses `ChronologicalProviderFixed` to identify the
  returned call-record log with the ordinary interpreter trace. This closes
  the per-call observable connection, not the full adaptive hybrid/KS join.
- `KSCanonicalCap.simulator_scan_empty` and `simulator_weight_gate` transfer
  round-20 separation to the ACTUAL KS weight, provided `DecoderPathsFixed`
  holds on `canonicalFinal h parsed`. `adversary_weight_cap` is the ordinary
  actual KS ledger bound. The S bound is
  `decoderFirstWeight decFinal charge40 h.table call.log <=
     if Coll iv Q r then length(call.log)*capMax else 0`.
  This is deterministic; it is not a probability bound on fresh-root KSFail.

The selection is now derived from the KS definitions, as required by the host
note. Host source references: `AspisWeightedFirstRead.lean:206` (weight and
fresh/decode gate), `DecodedFirstReadTraceBridge.lean:17` (count),
`R0C/V3/Gen.lean:28` (hitsChain3), `AspisRows40FinalStarts.lean:30` (decFinal),
`AspisRec40HitMass.lean:129` (prefixHit). Exact host locations are in ENV.json.
There is no second RR-specific decode predicate.

## Premise-removal/domain audit — do not substitute selectors silently

Round 20 took `DecoderPathsFixed ... final` with an externally attached
`final.selected`. The new cap theorem takes the SAME fixed Prop but on the
explicit `canonicalFinal`, whose selected indices are the library scan.
Roots and target retain `parsed`'s values. This is an EXPLICIT CHANGE OF
THE PROP'S SELECTED DOMAIN, not a proved consequence of the old instance.
No theorem claims an arbitrary parsed selector equals the canonical selector.
Thus the new cap theorem alone does not complete task 2 for the actual client.
Its decoder instance and its concrete parser attachment must be proved before
using it in that interpretation. In particular no unguarded coverage callback,
ledger equality, mixed KS estimate or failure-event inclusion is assumed.

`empty_selection_decoder` and `empty_selection_misses_KS` isolate the failed
inference precisely. Identity `DecoderAdmissible` plus `DecoderPathsFixed`
on a separately fixed empty selection is satisfiable. At a library site with
`t a = none` and `decFinal a t != none`, the canonical selection on `[(a,v)]`
is `{0}`, while that observer selects the empty set. The two fresh/decode
conditions are exactly the KS library gate, not an assumption of the desired
coverage conclusion. This is a conditional interface diagnostic, not a concrete
Rust/parser counterexample, acceptance proof, or fresh-root KSFail witness.
The actual independently fixed parsed observer still needs its coverage proof.
The guard definitions have not been altered to erase this distinction.

## Tenth-row clarification

The TENTH row of the round-19 ten-row table is `PublicHybridLawFixed`.
`abort_joint_nine_fixed` has no attached operational hybrid family and proves
no instance of this row for the client. Its S1 uses `abortReal`, not actual
Real with a useful client epsilon. Those are the exact reasons it cannot be
used as a satisfier of the client's requested public hybrid law.

It would be false to report that the toy mathematically FAILS this Prop, or
that exactly one of the sixteen guarded Props is absent from that theorem.
The nine-Prop conjunction consists of six old rows and THREE of the ten new
rows. The SEVEN new rows not jointly supplied are DrawsFresh, DrawsCausal,
S2PlusFixed, PoleSetBoundFixed, SourcePathsFixed, DecoderPathsFixed and
PublicHybridLawFixed. No non-satisfaction theorem for the abort toy is known.
`constant_public_hybrid` proves that a constant public family satisfies the
TENTH Prop with zero errors; it supplies NO HybridAdmissible attachment to an
operational family. Hence an absence of attachment must not be renamed an
impossibility result. The client's conformance obligation remains open.

## Every Prop binder against the authoritative guard table

| Theorem(s), binder | Guard row / justification |
|---|---|
| ledger_eq, count_eq, hit_iff, interpreter_hit_iff, ks_prefix_hit_iff, finalTable_eq_applyTrace, adversary_weight_cap, empty_selection_decoder, constant_public_hybrid | No Prop hypotheses. Typeclasses are mathematical carriers, not simulator conformance. |
| scan_spec: member | Membership in the canonical library-gate scan; theorem domain, not a new simulator property. |
| simulator_scan_empty / simulator_weight_gate: source | SourcePathsFixed row, unchanged fixed path definition; source instance privacy-side open. |
| same: supported, positive | Positive support domain of that row. |
| same: consistent | Existing KS/collision library contract; actual program traces get it from eval_consistent, not from arbitrary programmed data. |
| same: budget | Existing full-log firstReads budget, including S and verifier work; never replaced by adversary-only budget. |
| same: outside (scan_empty only) | Event restriction; gate theorem exposes Coll instead. |
| same: complete | Existing chronological full-log assembly contract, as in round 20; concrete H/source join remains open. |
| same: decoder | DecoderPathsFixed row instantiated on canonicalFinal; exact domain change and attachment obligation stated above. |
| same: fresh | Requested final-root freshness EVENT for this call; not a new unconditional simulator Prop. |
| conditional_selected_hit: law | ConditionalTableLawFixed, guarded by wrong_conflict_fails_law / round-18 execution guard table; same code, table and record. |
| provider_selected_hit: provider | ChronologicalProviderFixed, guarded by missing_read_fails_provider; includes all ordinary reads, table and cost. |
| empty_selection_misses_KS: fresh, decoded | Exact existing KS fresh-address / successful-decode gate. No source or security assertion. |

All other binders are explicit DATA, including classifier, parsed target/roots,
source observers, H, code, tape, records, tables and log. Site is a DATA-only
structure; it has no Prop field. No new trust axiom, conclusion-carrying field,
source hypothesis or security premise was introduced. The fixed path Props
are used rather than trying to infer path coverage from scope/freshness/causality.

## Remaining endpoint and coverage count

The mixed bound on `(KSFail AND fresh roots)` is NOT established. The per-call
scan-law equality is not the full H-interpreter event transport. Remaining
RR work is (i) attach the actual final classifier to its relevant canonical KS
sites without conflating all potential starts with paths from the final roots;
(ii) prove the restricted first-hit mass bound in that SAME full programmed
interpreter; (iii) join the extractor failure event/constants and compose the
reuse branch. A future-event-restricted deterministic ledger inequality must
not simply be passed to the unconditional `WeightedReadsBound` premise.
No claim is made that such a substitution is valid.

Retain exactly the conservative count 88 and its upper-bound sentence:
For future assembly retain m=88 ORIGINAL indices throughout: it upper-bounds
the pulled-back opened set. The S2+ at-most-66 leaf points do not replace the
folded pullback's at-most-88 original indices. No tightened count is mixed in,
and exactly 88 distinct points is not asserted. No reuse estimate was newly
composed this round.

There is NO new RR_honest endpoint theorem or its #check to audit. Tasks 3–4
remain open; giving a made-up endpoint #check would violate the statement-audit
rule. The retained total-budget bound/normalisation from rounds 12/20 is
unchanged, with B = Q_H + Q_P*(c_P+c_S), symbolic c_P and named c_S. The
per-adversary-query contract has not been certified without the overhead
condition; no new numerical security row or claim is issued. The required
next deliverable is the actual final-classifier restricted hit-mass theorem,
then the mixed KS/reuse join and a genuine endpoint #check mapped to all guards.

## Validation

Every launch checked HOLD and ran alone in a fresh fv_slot scope with
FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0 and
`lean -j1 -M7000 -DElab.async=false`. Source revision, exact source hash,
command, LEAN_PATH, exit, wall, peak RSS, swaps, admission reservation,
cgroup peak/events and all #check/#print axioms output are retained for EVERY
attempt in RR-LEAN-ROUND21-COMPILES.json. Failed draft diagnostics remain;
only final hash-matched clean entries are accepted. No memory kill occurred.
The final audit sets are subsets of propext, Classical.choice, Quot.sound.
No emitted external appears in these model theorem axiom sets.

Ran pinned environment hash validation and matched 68 RR overlay source files
at collection time (the final law module hash is authoritatively in FINAL.json).
Predecessors reused by reference, no object tree copied. No package-wide build,
unchanged full manifest, Rust/SBF/runtime/privacy or adversarial suite rerun.
Only the three new modules were compiled, smallest scan first, then dependent
cap and call-law bridges. Each rerun followed a source change.

| Final target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---|---:|---:|
| AspisRRKSSelectedScan | RR21-scan-2 | 0 | 0:05.66 | 4384912 | 0 |
| AspisRRKSCanonicalCap | RR21-cap-2 | 0 | 0:04.67 | 4382360 | 0 |
| AspisRRKSProgrammedLaw | RR21-law-4 | 0 | 0:04.20 | 4407252 | 0 |

## Full new declarations and theorem statements

### AspisRRKSSelectedScan.lean

SHA256 `60efa32a05093d3a4a4c14cc34497fdc6adf54f454795d766c30707bcd5136f2`. All declarations are model/interpreter facts with the
limits and hypotheses audited above. Source lines, including the full theorem
statements, definitions and proofs:

```lean
  1 import AspisRRFixedSelectedCap
  2 import AspisChargedHitMass40
  3 
  4 /-! Canonical KS scan sites. The gate is exactly decoderFirstWeight's gate
  5 (AspisWeightedFirstRead:207-213), not the final parsed proof's selection.
  6 All deterministic identities below hold for programmed logs as well. They
  7 assert no uniform law for a programmed interpreter. -/
  8 set_option autoImplicit false
  9 noncomputable section
 10 namespace AspisRR.KSSelectedScan
 11 open FS FS2 R0C.V3 AspisV8PairedCommitment
 12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 13 open AspisV8R19.AdaptiveFirstReadLaw
 14 open AspisR1.DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
 15 attribute [local instance] Classical.propDecidable
 16 
 17 /-- Data at an actual potential first-hit start, before its answer. -/
 18 structure Site (I A : Type) where
 19   index : Nat
 20   before : Table I A
 21   address : I
 22   answer : A
 23   rest : List (I × A)
 24 
 25 variable {X M C I A Y : Type} [DecidableEq I]
 26 
 27 /-- Exactly the successful fresh starts counted by the KS library. -/
 28 def scan (dec : Dec X M C I A Y) :
 29     Nat → Table I A → List (I × A) → List (Site I A)
 30   | _, _, [] => []
 31   | n, t, (a,v)::rest =>
 32     (if t a = none ∧ dec a t ≠ none then [⟨n,t,a,v,rest⟩] else []) ++
 33       scan dec (n+1) (put t a v) rest
 34 
 35 def selected (dec : Dec X M C I A Y) (t : Table I A)
 36     (log : List (I × A)) : Finset Nat :=
 37   ((scan dec 0 t log).map Site.index).toFinset
 38 
 39 /-- The selected ledger IS the KS first-weight, for every chronological log. -/
 40 theorem ledger_eq (dec : Dec X M C I A Y) (wt : I → Table I A → ℚ)
 41     (n : Nat) (t : Table I A) (log : List (I × A)) :
 42     ((scan dec n t log).map (fun s => wt s.address s.before)).sum =
 43       decoderFirstWeight dec wt t log := by
 44   induction log generalizing n t with
 45   | nil => rfl
 46   | cons av rest ih =>
 47     rcases av with ⟨a,v⟩
 48     simp only [scan, List.map_append, List.sum_append, decoderFirstWeight]
 49     rw [ih]
 50     split_ifs <;> simp
 51 
 52 theorem count_eq (dec : Dec X M C I A Y) (n : Nat)
 53     (t : Table I A) (log : List (I × A)) :
 54     (scan dec n t log).length = decoderFirstReads dec t log := by
 55   induction log generalizing n t with
 56   | nil => rfl
 57   | cons av rest ih =>
 58     rcases av with ⟨a,v⟩
 59     simp only [scan, List.length_append, decoderFirstReads]
 60     rw [ih]
 61     split_ifs <;> rfl
 62 
 63 /-- The suffix and before-table are retained, so this is the actual KS
 64 classifier test, including completion by bfollow, not merely a decode test. -/
 65 def siteHit [Inhabited A] (dec : Dec X M C I A Y)
 66     (bad : Prefix X M C → M → Table I A → C → Prop) (s : Site I A) : Prop :=
 67   ∃ own pend g P m c, dec s.address s.before = some (own,pend,g) ∧
 68     bfollow g ((s.address,s.answer)::s.rest) own pend s.before = some (P,m,c) ∧
 69     bad P m s.before c
 70 
 71 /-- Exact classifier coverage: each first hit, and only a first hit, is
 72 witnessed by one of the KS scan's own selected sites. No probability premise. -/
 73 theorem hit_iff [Inhabited A] (dec : Dec X M C I A Y)
 74     (bad : Prefix X M C → M → Table I A → C → Prop)
 75     (n : Nat) (t : Table I A) (log : List (I × A)) :
 76     hitsChain3 dec bad t log ↔ ∃ s ∈ scan dec n t log, siteHit dec bad s := by
 77   induction log generalizing n t with
 78   | nil => simp [hitsChain3, scan]
 79   | cons av rest ih =>
 80     rcases av with ⟨a,v⟩
 81     rw [hitsChain3, scan]
 82     constructor
 83     · rintro (⟨fresh,own,pend,g,P,m,c,decoded,follow,badHit⟩ | tail)
 84       · have gate : t a = none ∧ dec a t ≠ none :=
 85           ⟨fresh, by rw [decoded]; exact Option.some_ne_none _⟩
 86         refine ⟨⟨n,t,a,v,rest⟩, ?_, own,pend,g,P,m,c,decoded,follow,badHit⟩
 87         simp [gate]
 88       · obtain ⟨s,member,hit⟩ := (ih (n+1) (put t a v)).mp tail
 89         exact ⟨s, List.mem_append_right _ member, hit⟩
 90     · rintro ⟨s,member,hit⟩
 91       rcases List.mem_append.mp member with head | tail
 92       · split_ifs at head with gate
 93         · have eq := List.mem_singleton.mp head
 94           subst s
 95           exact Or.inl ⟨gate.1,hit⟩
 96         · simp at head
 97       · exact Or.inr ((ih (n+1) (put t a v)).mpr ⟨s,tail,hit⟩)
 98 
 99 /-- Applies in particular to any reached programmed interpreter log: no
100 consistency, uniformity, or source-attachment hypothesis is smuggled in. -/
101 theorem interpreter_hit_iff [Inhabited A] {O : Type}
102     (dec : Dec X M C I A Y)
103     (bad : Prefix X M C → M → Table I A → C → Prop)
104     (program : Program I A O) (H : I → A) (t : Table I A) :
105     hitsChain3 dec bad t (eval H program).1 ↔
106       ∃ s ∈ scan dec 0 t (eval H program).1, siteHit dec bad s :=
107   hit_iff dec bad 0 t _
108 
109 /-- Exact library prefix-hit observable, with its original recovered log.
110 The statement is pointwise, so it is valid under ANY law on full runs. -/
111 theorem ks_prefix_hit_iff (cls : AspisRec40.HitMass.Classifier)
112     (D : AspisR1.LiteralByteProtocol.Decoder)
113     (P : AspisR1.OraclePortStoredExperimentC4.Prover)
114     (r : AspisR1.RawCutProverCompiler.RunView) :
115     AspisRec40.HitMass.prefixHit cls D P r ↔
116       ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 emptyTable
117         (AspisRec40.HitMass.recovered D P r).1,
118         siteHit AspisRows40.FinalStarts.decFinal cls s :=
119   hit_iff _ _ _ _ _
120 
121 /-- Exact chronological location and before-table of every selected site. -/
122 theorem scan_spec (dec : Dec X M C I A Y) (n : Nat) (t : Table I A)
123     (log : List (I × A)) (s : Site I A) (member : s ∈ scan dec n t log) :
124     ∃ pre, log = pre ++ (s.address,s.answer)::s.rest ∧
125       s.index = n + pre.length ∧ s.before = applyTrace t pre ∧
126       s.before s.address = none ∧ dec s.address s.before ≠ none := by
127   induction log generalizing n t with
128   | nil => simp [scan] at member
129   | cons av rest ih =>
130     rcases av with ⟨a,v⟩
131     rw [scan] at member
132     rcases List.mem_append.mp member with head | tail
133     · split_ifs at head with gate
134       · have eq := List.mem_singleton.mp head
135         subst s
136         exact ⟨[],rfl,by simp,rfl,gate⟩
137       · simp at head
138     · obtain ⟨pre,eq,idx,tab,gate⟩ := ih (n+1) (put t a v) tail
139       refine ⟨(a,v)::pre, ?_, ?_, ?_, gate⟩
140       · simp only [List.cons_append, eq]
141       · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm,
142           Nat.add_left_comm] using idx
143       · exact tab
144 
145 #check @scan_spec
146 #print axioms scan_spec
147 #check @ledger_eq
148 #print axioms ledger_eq
149 #check @count_eq
150 #print axioms count_eq
151 #check @hit_iff
152 #print axioms hit_iff
153 #check @interpreter_hit_iff
154 #print axioms interpreter_hit_iff
155 #check @ks_prefix_hit_iff
156 #print axioms ks_prefix_hit_iff
157 end AspisRR.KSSelectedScan
158 end
```

### AspisRRKSCanonicalCap.lean

SHA256 `42125137beef7ce88bd03664f0eeb88dc796d4b612adce481e28799fe3a09920`. All declarations are model/interpreter facts with the
limits and hypotheses audited above. Source lines, including the full theorem
statements, definitions and proofs:

```lean
  1 import AspisRRKSSelectedScan
  2 
  3 /-! Actual KS ledger gate, using the fixed path Props on the canonical KS
  4 selection. This is a deterministic statement, not a mixed probability bound.
  5 It does not infer a uniform law for programmed entries. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.KSCanonicalCap
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.AdaptiveFirstReadLaw
 13 open AspisR1 AspisR1.DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
 14 open AspisRR.Fixed AspisRR.KSSelectedScan AspisRR.ReadScope
 15 attribute [local instance] Classical.propDecidable
 16 
 17 /-- The final selection is the KS library scan, not an arbitrary observer. -/
 18 def canonicalFinal (h : History) (parsed : FinalObserver) : FinalObserver :=
 19   fun r => { parsed r with selected := selected AspisRows40.FinalStarts.decFinal h.table r.log }
 20 
 21 theorem finalTable_eq_applyTrace {I A : Type} [DecidableEq I]
 22     (t : Table I A) (log : List (I × A)) :
 23     AspisRR.LazyContext.finalTable t log = applyTrace t log := by
 24   induction log generalizing t with
 25   | nil => rfl
 26   | cons av rest ih =>
 27     exact ih (put t av.1 av.2)
 28 
 29 /-- Selected-cap separation now empties the ACTUAL KS scan on the call log.
 30 The fixed DecoderPathsFixed premise is exposed on canonicalFinal. Its source
 31 instance is still owed; replacing its old selected domain silently is invalid. -/
 32 theorem simulator_scan_empty {O : Type} (iv : State) (Q : Nat)
 33     (S : Simulator) (drawn : DrawsObserver) (path : PathsObserver)
 34     (source : SourcePathsFixed S drawn path)
 35     (x : Public) (h : History) (ow : CallRecord × ℚ)
 36     (supported : ow ∈ S x h) (positive : 0 < ow.2)
 37     (H : Bytes → State) (r : View Bytes State O)
 38     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
 39     (budget : firstReads emptyTable r.1 ≤ Q)
 40     (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
 41     (complete : (h.log ++ ow.1.log).Sublist r.1)
 42     (parsed : FinalObserver)
 43     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
 44     (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
 45     scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log = [] := by
 46   have impossible : ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log, False := by
 47     intro s member
 48     obtain ⟨pre,eq,idx,tab,freshAddress,decoded⟩ := scan_spec _ _ _ _ s member
 49     have idx' : s.index = pre.length := by simpa using idx
 50     have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
 51       rw [eq,idx']
 52       simp
 53     have chosen : s.index ∈ (canonicalFinal h parsed ow.1).selected := by
 54       exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,member,rfl⟩)
 55     have absent := SelectedCap.no_selected_decode iv Q S drawn path source x h ow
 56       supported positive H r consistent budget outside complete (canonicalFinal h parsed)
 57       decoder fresh s.index (s.address,s.answer) chosen position
 58     have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
 59       rw [eq,idx', List.take_left,finalTable_eq_applyTrace,← tab]
 60     rw [before] at absent
 61     exact decoded absent
 62   cases hs : scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log with
 63   | nil => rfl
 64   | cons s rest => exact False.elim (impossible s (by rw [hs]; exact List.mem_cons_self))
 65 
 66 /-- The adversary's actual KS weight has its ordinary capMax charge. -/
 67 theorem adversary_weight_cap (t : Table Bytes State) (log : List (Bytes × State)) :
 68     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 t log ≤
 69       (log.length : ℚ) * AspisPerStep.RowStarts.capMax := by
 70   apply (decoderFirstWeight_le_count_mul _ AspisCharge40.charge40 _
 71     AspisRowStarts40.charge40_le_capMax t log).trans
 72   apply mul_le_mul_of_nonneg_right _ AspisPerStep.RowStarts.capMax_nonneg
 73   exact_mod_cast (AspisR1.DecoderQueryAccounting.starts_le_queries
 74     AspisRows40.FinalStarts.decFinal t log)
 75 
 76 /-- Full KS weight of the S call, at the chronological table, is zero outside
 77 Coll and has its ordinary cap inside Coll. No parallel RR cap ledger remains. -/
 78 theorem simulator_weight_gate {O : Type} (iv : State) (Q : Nat)
 79     (S : Simulator) (drawn : DrawsObserver) (path : PathsObserver)
 80     (source : SourcePathsFixed S drawn path)
 81     (x : Public) (h : History) (ow : CallRecord × ℚ)
 82     (supported : ow ∈ S x h) (positive : 0 < ow.2)
 83     (H : Bytes → State) (r : View Bytes State O)
 84     (consistent : ∀ q ∈ r.1, q.2 = H q.1)
 85     (budget : firstReads emptyTable r.1 ≤ Q)
 86     (complete : (h.log ++ ow.1.log).Sublist r.1)
 87     (parsed : FinalObserver)
 88     (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
 89     (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
 90     decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 h.table ow.1.log ≤
 91       if BinCombinedMerkleCollision.Coll iv Q r then
 92         (ow.1.log.length : ℚ) * AspisPerStep.RowStarts.capMax else 0 := by
 93   by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
 94   · rw [if_pos collision]
 95     exact adversary_weight_cap _ _
 96   · rw [if_neg collision, ← ledger_eq _ _ 0 h.table ow.1.log,
 97       simulator_scan_empty iv Q S drawn path source x h ow supported positive
 98         H r consistent budget collision complete parsed decoder fresh]
 99     exact le_refl _
100 
101 #check @simulator_scan_empty
102 #print axioms simulator_scan_empty
103 #check @adversary_weight_cap
104 #print axioms adversary_weight_cap
105 #check @simulator_weight_gate
106 #print axioms simulator_weight_gate
107 #print axioms finalTable_eq_applyTrace
108 end AspisRR.KSCanonicalCap
109 end
```

### AspisRRKSProgrammedLaw.lean

SHA256 `96f5fc5e8f1b065cbd0c98e4525570bb1738c357298b25fb9edc5f65abf4ae19`. All declarations are model/interpreter facts with the
limits and hypotheses audited above. Source lines, including the full theorem
statements, definitions and proofs:

```lean
  1 import AspisRRKSSelectedScan
  2 import AspisRRObligationHybridFixed
  3 
  4 /-! Exact selected-hit test transport through the fixed conditional call law,
  5 and two interface diagnostics. No mixed KS estimate is assumed here. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.KSProgrammedLaw
  9 open FS FS2 R0C.V3 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
 13 open AspisV8R19.CausalFirstHitUnionBound
 14 open AspisR1 AspisRR.Fixed AspisRR.KSSelectedScan AspisRR.ReadScope
 15 open AspisRR.LazyContext AspisRR.HonestIdeal
 16 attribute [local instance] Classical.propDecidable
 17 
 18 /-- SAME complete record and prior table on both sides. The selected hit
 19 observable is the actual KS test by hit_iff, including the completion suffix.
 20 This is an equality of call laws, not a new mass estimate. -/
 21 theorem conditional_selected_hit (S : Simulator) (n : Nat)
 22     (code : Fin n → Public → History → Program Bytes State CallRecord)
 23     (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
 24     (cls : AspisRec40.HitMass.Classifier) :
 25     probability (S x h) (fun r =>
 26       ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table r.log,
 27         siteHit AspisRows40.FinalStarts.decFinal cls s) =
 28     mean (fun tape : Fin n => lazyMean (code tape x h) h.table (fun run =>
 29       AspisV8R19.CausalFirstHitUnionBound.indicator (hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table run.2.log))) := by
 30   have eq := law.2.2 x h (fun r =>
 31     AspisV8R19.CausalFirstHitUnionBound.indicator (hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table r.log))
 32   rw [← eq]
 33   unfold probability
 34   apply congrArg List.sum
 35   apply List.map_congr_left
 36   intro ow member
 37   rw [hit_iff _ _ 0]
 38   by_cases hit : ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log,
 39     siteHit AspisRows40.FinalStarts.decFinal cls s
 40   · simp [hit, AspisV8R19.CausalFirstHitUnionBound.indicator]
 41   · simp [hit, AspisV8R19.CausalFirstHitUnionBound.indicator]
 42 
 43 /-- The SAME provider's retained call log is its ordinary interpreter trace,
 44 including materializations and duplicates; this is the exact first-hit test. -/
 45 theorem provider_selected_hit (n c : Nat)
 46     (code : Fin n → Public → History → Program Bytes State CallRecord)
 47     (provider : ChronologicalProviderFixed n c code)
 48     (tape : Fin n) (x : Public) (h : History) (H : Bytes → State)
 49     (cls : AspisRec40.HitMass.Classifier) :
 50     (∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table
 51         (eval (complete h.table H) (code tape x h)).2.log,
 52         siteHit AspisRows40.FinalStarts.decFinal cls s) ↔
 53       hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table
 54         (eval (complete h.table H) (code tape x h)).1 := by
 55   rw [(provider.2 tape x h H).1]
 56   exact (hit_iff _ _ _ _ _).symm
 57 
 58 /-- Equality attachment alone does not certify coverage by the final parser.
 59 Empty selection makes DecoderPathsFixed true, for ANY log/table/path/roots. -/
 60 def emptyFinal (target : Bytes) (roots : List State) : FinalObserver :=
 61   fun _ => ⟨target,roots,∅⟩
 62 
 63 theorem empty_selection_decoder (H : Bytes → State) (log : List (Bytes × State))
 64     (h : History) (r : CallRecord) (path : PathAnnotation)
 65     (target : Bytes) (roots : List State) :
 66     DecoderAdmissible (emptyFinal target roots) (emptyFinal target roots) ∧
 67     DecoderPathsFixed H log h r path (emptyFinal target roots) := by
 68   refine ⟨rfl, ?_⟩
 69   intro i av chosen
 70   exact False.elim (Finset.notMem_empty i chosen)
 71 
 72 /-- At a successful fresh KS site, that admissible empty selection differs
 73 from the actual KS scan. Preconditions are the library's fresh/decode gate;
 74 this is not a counterexample to fresh-root KS failure or to the Rust parser. -/
 75 theorem empty_selection_misses_KS (t : Table Bytes State) (a : Bytes) (v : State)
 76     (fresh : t a = none) (decoded : AspisRows40.FinalStarts.decFinal a t ≠ none)
 77     (target : Bytes) (roots : List State) (r : CallRecord) :
 78     (emptyFinal target roots r).selected = ∅ ∧
 79       selected AspisRows40.FinalStarts.decFinal t [(a,v)] = {0} := by
 80   constructor
 81   · rfl
 82   · simp [selected, scan, fresh, decoded]
 83 
 84 /-- The tenth row is NOT universally impossible for a toy. A constant public
 85 family satisfies it with zero errors. This supplies no HybridAdmissible
 86 attachment to the actual operational family (or the real client). -/
 87 theorem constant_public_hybrid (cap : Nat) (p : PublicRecord) :
 88     PublicHybridLawFixed cap (fun _ f => f p) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
 89   refine ⟨by intros; exact ⟨le_refl _, le_refl _, le_refl _⟩, ?_⟩
 90   intro j within f bounded
 91   have factor : 1 ≤ poleFactor deltaBar := by
 92     have positive : 0 < 1 - deltaBar := by linarith [deltaBar_range.2]
 93     have inverse := mul_inv_cancel₀ (ne_of_gt positive)
 94     have nonnegative : 0 ≤ (1 - deltaBar)⁻¹ := le_of_lt (inv_pos.mpr positive)
 95     unfold poleFactor
 96     nlinarith [deltaBar_range.1]
 97   have power : 1 ≤ poleFactor deltaBar ^ 8 := one_le_pow₀ factor
 98   simpa using mul_le_mul_of_nonneg_right power (bounded p).1
 99 
100 #check @provider_selected_hit
101 #print axioms provider_selected_hit
102 #check @conditional_selected_hit
103 #print axioms conditional_selected_hit
104 #check @empty_selection_decoder
105 #print axioms empty_selection_decoder
106 #check @empty_selection_misses_KS
107 #print axioms empty_selection_misses_KS
108 #check @constant_public_hybrid
109 #print axioms constant_public_hybrid
110 end AspisRR.KSProgrammedLaw
111 end
```

Status: target not yet established.

Landing review at `1683bf65cbae22a5fd6447ef873de97db5e19327`: 3/3 clean hash-matched bind-first compiles; no unsound constructs, raised limits, outside-path edits or co-author lines. Historical failed draft receipts do not count as final compiles. Exact output: RR-LEAN-ROUND21-LANDING.json. This metadata-only addition changes no Lean source.

## Lead review of round 21 (zk-11, 17 November 2026)

Accepted as partial. Proved:
- canonical KS scan/ledger equality: the "selected" starts are defined from the KS scan's own definition, as the other lead required, so the two cannot drift;
- exact classifier-hit coverage;
- conditional provider-law transport;
- the actual KS weight gate under the canonical DecoderPathsFixed instance.
review_landing.py at cc80e435305: 3/3 clean.
Tenth table row, named: PublicHybridLawFixed. The abort toy lacks its operational-family attachment, so the satisfier is privacy-side conformance. The record is right not to claim that the toy fails it mathematically: unsupported is not refuted.
Remaining: the actual parser/classifier attachment, the mixed fresh-root KS bound, reuse composition, and the RR_honest per-query endpoint, whose #check is to be mapped to the guard table.
Status: target not yet established. Redirect resistance of observed proofs: not established.
