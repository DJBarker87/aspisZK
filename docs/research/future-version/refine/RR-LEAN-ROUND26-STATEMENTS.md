# Round 26 — complete source and statement packet

All declarations below are MODEL/interpreter results. None is a source-to-model refinement, composed security theorem, emitted-source helper or release-artifact closure. All prior model/guard definitions are unchanged. The full statements and proofs are reproduced, including every local structural invariant hypothesis. Final public theorems derive those invariants rather than assuming them.

| Theorem | File:line | Established claim (all are MODEL) |
|---|---|---|
| `indicator_bounds` | `AspisRR26JointSupport.lean:16` | Indicator arithmetic. No actual-client instance or full RR endpoint is established. |
| `mean_positive_at` | `AspisRR26JointSupport.lean:19` | A positive summand has positive finite uniform mean. No actual-client instance or full RR endpoint is established. |
| `eval_output_positive` | `AspisRR26JointSupport.lean:29` | An actually reached finite-query leaf has positive lazy mass; no independent-record law is assumed. No actual-client instance or full RR endpoint is established. |
| `joint_eval_supported` | `AspisRR26JointSupport.lean:51` | Derives positive S support for the SAME code output from ConditionalTableLawFixed. No actual-client instance or full RR endpoint is established. |
| `eval_observe` | `AspisRR26OperationalSimulatorMass.lean:36` | Analysis observation runs each ordinary query once, with exact log, output, origins and visits. No actual-client instance or full RR endpoint is established. |
| `observe_erase` | `AspisRR26OperationalSimulatorMass.lean:48` | Arbitrary public adaptive continuation receives only the SAME output after the SAME Program. No actual-client instance or full RR endpoint is established. |
| `operational_fresh_visit_mass` | `AspisRR26OperationalSimulatorMass.lean:78` | Actual restricted visit-hit mass <= ONE full-log kappa Q, deriving support/completeness; not mixed KSFail or plain KSFail. No actual-client instance or full RR endpoint is established. |
| `track_reply` | `AspisRR26OperationalVisits.lean:17` | Reply projection commutes with ordinary history tracking. No actual-client instance or full RR endpoint is established. |
| `erase_invoke` | `AspisRR26OperationalVisits.lean:34` | Call event erasure preserves code reads and reply continuation. No actual-client instance or full RR endpoint is established. |
| `erase_game` | `AspisRR26OperationalVisits.lean:64` | Actual instrumented game erases to witnessFreeGame with the same code reply projection. No actual-client instance or full RR endpoint is established. |
| `erase_experiment` | `AspisRR26OperationalVisits.lean:95` | Erasure retains the same verifier and table. No actual-client instance or full RR endpoint is established. |
| `operational_endpoint` | `AspisRR26OperationalVisits.lean:102` | Connects instrumentation to allSimGame under ValidSample and existing OperationalRealizationFixed; not an RR security endpoint. No actual-client instance or full RR endpoint is established. |
| `hit_four_way` | `AspisRR26OriginPartition.lean:20` | Exact canonical KS first-hit partition into adversary, sampler, simulator and verifier origins. No actual-client instance or full RR endpoint is established. |
| `operational_scan_four_way` | `AspisRR26OriginPartition.lean:40` | Same four-way partition on the actual allSimGame log under valid sampling and operational realization. No actual-client instance or full RR endpoint is established. |
| `marked_track_reply` | `AspisRR26PaidAttachment.lean:18` | Reply projection commutes with tracking under the unpaid Boolean mark. No actual-client instance or full RR endpoint is established. |
| `paid_invoke` | `AspisRR26PaidAttachment.lean:32` | Simulator call has exactly round-25 unpaid marks and same reply/history continuation. No actual-client instance or full RR endpoint is established. |
| `paid_game` | `AspisRR26PaidAttachment.lean:43` | Adversary projection of four-origin execution is exactly the round-25 paid game. No actual-client instance or full RR endpoint is established. |
| `paid_experiment` | `AspisRR26PaidAttachment.lean:70` | Adversary projection retains round-25 unpaid verifier. No actual-client instance or full RR endpoint is established. |
| `paid_count` | `AspisRR26PaidAttachment.lean:79` | Paid count of this SAME tree is bounded by Q_H under the existing structural HashLimit. No actual-client instance or full RR endpoint is established. |
| `valid_sample_prefix` | `AspisRR26SamplerDomain.lean:18` | Existing ValidSample permits any ordinary query prefix before a valid pair. No actual-client instance or full RR endpoint is established. |
| `public_sample_prefix` | `AspisRR26SamplerDomain.lean:26` | publicOnly retains all those prefix queries. No actual-client instance or full RR endpoint is established. |
| `valid_sampler_start` | `AspisRR26SamplerDomain.lean:38` | A valid one-read sampler can conditionally carry a Start witness while S has no reads; interface diagnostic only, not an actual KSFail counterexample. No actual-client instance or full RR endpoint is established. |
| `agrees_put` | `AspisRR26VisitAssembly.lean:19` | A consistent answer preserves table agreement with the interpreted oracle. No actual-client instance or full RR endpoint is established. |
| `complete_agrees` | `AspisRR26VisitAssembly.lean:26` | A reachable agreeing table completed by H is exactly H. No actual-client instance or full RR endpoint is established. |
| `track_agrees` | `AspisRR26VisitAssembly.lean:33` | Every tracked table remains consistent with H. No actual-client instance or full RR endpoint is established. |
| `aligned_lift` | `AspisRR26VisitAssembly.lean:47` | Prefix-position invariant passes through ordinary query code. No actual-client instance or full RR endpoint is established. |
| `aligned_seq` | `AspisRR26VisitAssembly.lean:57` | Prefix-position invariant composes over actual interpreter outcome. No actual-client instance or full RR endpoint is established. |
| `aligned_invoke` | `AspisRR26VisitAssembly.lean:69` | Existing provider row aligns one recorded invocation with its true log prefix. No actual-client instance or full RR endpoint is established. |
| `aligned_game` | `AspisRR26VisitAssembly.lean:87` | Derives event alignment for the operational game from provider and agreeing initial table. No actual-client instance or full RR endpoint is established. |
| `aligned_experiment` | `AspisRR26VisitAssembly.lean:117` | Verifier suffix preserves event alignment. No actual-client instance or full RR endpoint is established. |
| `invocation_decomposition` | `AspisRR26VisitAssembly.lean:125` | Exact before + full run = visit history + call log + after. No actual-client instance or full RR endpoint is established. |
| `operational_visit_complete` | `AspisRR26VisitAssembly.lean:142` | Discharges full-log completeness for all actual game-plus-verifier visits. No actual-client instance or full RR endpoint is established. |
| `supported_lift` | `AspisRR26VisitSupport.lean:22` | Support invariant passes through ordinary query code. No actual-client instance or full RR endpoint is established. |
| `supported_seq` | `AspisRR26VisitSupport.lean:30` | Support invariant composes over actual interpreter outcome. No actual-client instance or full RR endpoint is established. |
| `supported_invoke` | `AspisRR26VisitSupport.lean:39` | Joint law derives support at an actual call completion. No actual-client instance or full RR endpoint is established. |
| `supported_game` | `AspisRR26VisitSupport.lean:52` | Derives support invariant on the operational game. No actual-client instance or full RR endpoint is established. |
| `supported_experiment` | `AspisRR26VisitSupport.lean:83` | Verifier adds no simulator visits. No actual-client instance or full RR endpoint is established. |
| `supported_member` | `AspisRR26VisitSupport.lean:90` | Derived support invariant supplies a positive weight for each actual visit. No actual-client instance or full RR endpoint is established. |
| `operational_visit_support` | `AspisRR26VisitSupport.lean:104` | Discharges positive joint support for all actual game-plus-verifier visits. No actual-client instance or full RR endpoint is established. |
| `erase_lift` | `AspisRR26VisitTrace.lean:59` | Uniform origin assignment preserves the ordinary Program. No actual-client instance or full RR endpoint is established. |
| `erase_seq` | `AspisRR26VisitTrace.lean:65` | Sequencing commutes with erasure. No actual-client instance or full RR endpoint is established. |
| `run_projection` | `AspisRR26VisitTrace.lean:74` | Annotated interpreter retains the exact log and outcome. No actual-client instance or full RR endpoint is established. |
| `origins_length` | `AspisRR26VisitTrace.lean:82` | One causal origin per actual query, including duplicates. No actual-client instance or full RR endpoint is established. |
| `invocation_suffix` | `AspisRR26VisitTrace.lean:91` | Every invocation after-field is an actual later trace suffix; does not alone identify the call prefix. No actual-client instance or full RR endpoint is established. |
| `erase_mark` | `AspisRR26VisitTrace.lean:110` | Every origin projection erases to the same Program. No actual-client instance or full RR endpoint is established. |
| `mark_lift` | `AspisRR26VisitTrace.lean:119` | Constant-origin lifting agrees with round-25 Boolean marks. No actual-client instance or full RR endpoint is established. |
| `mark_seq` | `AspisRR26VisitTrace.lean:129` | Marking commutes with sequencing. No actual-client instance or full RR endpoint is established. |

## AspisRR26JointSupport.lean

SHA256 `c00a4802c0a53103200ecdc4887653fce5dca06ba51f8c4d5709ab2cbf9e5b30`; successful attempt `RR26-support-4`.

```lean
  1 import AspisRR26VisitAssembly
  2
  3 /-! Derive support of an actual finite-code execution from the SAME joint
  4 law. No support or visit-list conformance callback is assumed. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS FS2 AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
 12 open AspisRR.Repaired AspisRR.Operational
 13 variable {Tape O : Type}
 14 attribute [local instance] Classical.propDecidable
 15
 16 theorem indicator_bounds (p : Prop) : 0 ≤ indicator p ∧ indicator p ≤ 1 := by
 17   by_cases hp : p <;> simp [indicator, hp]
 18
 19 theorem mean_positive_at {A : Type} [Fintype A] [Nonempty A]
 20     (f : A → ℚ) (nonneg : ∀ a, 0 ≤ f a) (a : A) (positive : 0 < f a) :
 21     0 < mean f := by
 22   unfold mean
 23   apply div_pos
 24   · exact Finset.sum_pos' (fun x _ => nonneg x) ⟨a,Finset.mem_univ a,positive⟩
 25   · exact_mod_cast Fintype.card_pos
 26
 27 /-- A reachable finite query-tree leaf has positive lazy mass. This is purely
 28 support, not a uniformity claim about arbitrary externally chosen records. -/
 29 theorem eval_output_positive (H : Bytes → State) (P : Program Bytes State O)
 30     (t : Table Bytes State) (agree : TableAgrees H t) :
 31     0 < lazyMean P t (fun r => indicator (r.2 = (eval H P).2)) := by
 32   induction P generalizing t with
 33   | done o => simp only [eval, lazyMean, indicator, ite_true]; exact zero_lt_one
 34   | ask a next ih =>
 35       cases ht : t a with
 36       | some v =>
 37           have eq := agree a v ht
 38           subst v
 39           simpa only [lazyMean, ht, eval] using ih (H a) t agree
 40       | none =>
 41           simp only [lazyMean, ht, eval]
 42           refine mean_positive_at _ (fun v => ?_) (H a) ?_
 43           ·
 44             exact (AspisRR.LazyContext.bounds (next v) (put t a v)
 45               (fun r => indicator (r.2 = (eval H (next (H a))).2))
 46               (fun r => indicator_bounds _)).1
 47           · exact ih (H a) _ (agrees_put H t agree a)
 48
 49 /-- Every actual joint record has a positive weight in S, as a consequence of
 50 ConditionalTableLawFixed, even when the code adaptively queries the oracle. -/
 51 theorem joint_eval_supported (H : Bytes → State) (n : Nat)
 52     (S : AspisRR.Repaired.Simulator Tape)
 53     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 54     (law : ConditionalTableLawFixed S n code)
 55     (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table) :
 56     ∃ weight, ((eval H (code t x h)).2,weight) ∈ S x h ∧ 0 < weight := by
 57   let target := (eval H (code t x h)).2
 58   let score := fun r : JointCall Tape => indicator (r = target)
 59   have nonempty : Nonempty (Fin n) := ⟨t⟩
 60   letI : Nonempty (Fin n) := nonempty
 61   have positive : 0 < mean (fun s : Fin n => lazyMean (code s x h) h.table
 62       (fun r => score r.2)) := by
 63     refine mean_positive_at _ (fun s => ?_) t ?_
 64     ·
 65       exact (AspisRR.LazyContext.bounds (code s x h) h.table
 66         (fun r => score r.2) (fun r => indicator_bounds _)).1
 67     · exact eval_output_positive H (code t x h) h.table agree
 68   have eq := law.2.2 x h score
 69   by_contra absent
 70   have zero : ((S x h).map (fun ow => ow.2 * score ow.1)).sum = 0 := by
 71     apply List.sum_eq_zero
 72     intro value member
 73     obtain ⟨ow,hm,heq⟩ := List.mem_map.mp member
 74     rw [← heq]
 75     by_cases same : ow.1 = target
 76     · have hn : ¬ 0 < ow.2 := by
 77         intro hp
 78         apply absent
 79         refine ⟨ow.2,?_,hp⟩
 80         change (target,ow.2) ∈ S x h
 81         rw [show (target,ow.2) = ow from Prod.ext same.symm rfl]
 82         exact hm
 83       have hw : 0 ≤ ow.2 := (law.2.1 x h).1 ow hm
 84       have hw0 : ow.2 = 0 := le_antisymm (le_of_not_gt hn) hw
 85       rw [hw0, zero_mul]
 86     · simp only [score, indicator, if_neg same, mul_zero]
 87   rw [zero] at eq
 88   linarith
 89
 90 #check @indicator_bounds
 91 #print axioms indicator_bounds
 92 #check @mean_positive_at
 93 #print axioms mean_positive_at
 94 #check @eval_output_positive
 95 #print axioms eval_output_positive
 96 #check @joint_eval_supported
 97 #print axioms joint_eval_supported
 98 end AspisRR.VisitTrace
 99 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26JointSupport.lean:60:2: warning: Try this:
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26JointSupport.lean:86:35: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
indicator_bounds : ∀ (p : Prop), 0 ≤ indicator p ∧ indicator p ≤ 1
'AspisRR.VisitTrace.indicator_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
@mean_positive_at : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (f : A → ℚ),
  (∀ (a : A), 0 ≤ f a) → ∀ (a : A), 0 < f a → 0 < mean f
'AspisRR.VisitTrace.mean_positive_at' depends on axioms: [propext, Classical.choice, Quot.sound]
@eval_output_positive : ∀ {O : Type} (H : Bytes → State) (P : Program Bytes State O) (t : Table Bytes State),
  TableAgrees H t → 0 < lazyMean P t fun r => indicator (r.2 = (eval H P).2)
'AspisRR.VisitTrace.eval_output_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
@joint_eval_supported : ∀ {Tape : Type} (H : Bytes → State) (n : ℕ) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ConditionalTableLawFixed S n code →
    ∀ (t : Fin n) (x : Public) (h : History),
      TableAgrees H h.table → ∃ weight, ((eval H (code t x h)).2, weight) ∈ S x h ∧ 0 < weight
'AspisRR.VisitTrace.joint_eval_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26OperationalSimulatorMass.lean

SHA256 `905818af4614c886be381b68a6062e9884d57fb4b11f13a0f632b81153920bec`; successful attempt `RR26-simmass-1`.

```lean
  1 import AspisRR26VisitSupport
  2 import AspisRR24SimulatorHitMass
  3
  4 /-! Operational restricted simulator-visit mass. Support and full-log assembly
  5 are derived, rather than supplied as new hypotheses. This is not plain KSFail. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.VisitTrace
  9 open FS FS2 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisV8R19.CausalFirstHitUnionBound
 13 open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
 14 open AspisR1 OraclePortStoredExperimentC4
 15 variable {Tape O R : Type}
 16 attribute [local instance] Classical.propDecidable
 17
 18 structure Snapshot (Tape O : Type) where
 19   log : List (Bytes × State)
 20   output : O
 21   origins : List Origin
 22   visits : List (Invocation Tape)
 23
 24 def snapshot (H : Bytes → State) (P : Trace Tape O) : Snapshot Tape O :=
 25   ⟨(run H P).1,(run H P).2.1,(run H P).2.2.1,(run H P).2.2.2⟩
 26
 27 /-- Execute each ordinary query once and return analysis data only at the end. -/
 28 def observe : Trace Tape O → Program Bytes State (Snapshot Tape O)
 29   | .done o => .done ⟨[],o,[],[]⟩
 30   | .ask origin a next => .ask a fun v =>
 31       bind (observe (next v)) fun s =>
 32         .done ⟨(a,v)::s.log,s.output,origin::s.origins,s.visits⟩
 33   | .visit x h call next => bind (observe next) fun s =>
 34       .done ⟨s.log,s.output,s.origins,⟨x,h,call,s.log⟩::s.visits⟩
 35
 36 theorem eval_observe (H : Bytes → State) (P : Trace Tape O) :
 37     eval H (observe P) = ((snapshot H P).log,snapshot H P) := by
 38   induction P with
 39   | done o => rfl
 40   | ask origin a next ih =>
 41       simp only [observe, eval, eval_bind, ih, AspisV8R19.OracleProgramOps.bind,
 42         snapshot, run, List.append_nil]
 43   | visit x h r next ih =>
 44       simp only [observe, eval_bind, ih, eval, snapshot, run, List.append_nil]
 45
 46 /-- Any public adaptive continuation receives the SAME outcome after the
 47 SAME query program. The private visits are analysis-only. -/
 48 theorem observe_erase (P : Trace Tape O) (k : O → Program Bytes State R) :
 49     bind (observe P) (fun s => k s.output) = bind (erase P) k := by
 50   induction P with
 51   | done o => rfl
 52   | ask origin a next ih =>
 53       simp only [observe, erase, AspisV8R19.OracleProgramOps.bind]
 54       congr 1; funext v
 55       rw [AspisR33.program_bind_assoc]
 56       exact ih v
 57   | visit x h r next ih =>
 58       rw [observe, AspisR33.program_bind_assoc]
 59       exact ih
 60
 61 /-- Final roots and final classifier are part of the event, never a causal
 62 mark or an unconditional simulator premise. -/
 63 def FreshVisitHit (drawn : DrawsObserver Tape)
 64     (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge))
 65     (s : Snapshot Tape (Outcome × Bool)) : Prop :=
 66   ∃ v ∈ s.visits,
 67     (∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
 68       root ∉ (drawn v.publicInput v.history v.call).roots) ∧
 69     ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 v.history.table (v.call.log ++ v.after),
 70       site.index < v.call.log.length ∧
 71       siteHit AspisRows40.FinalStarts.decFinal
 72         (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
 73           s.output.1.forgery.statement (whole s.output)) site
 74
 75 /-- One full-log collision charge, independent of the number of visits.
 76 The existing SourcePathsFixed and per-visit DecoderPathsFixed guards are
 77 retained. Neither a mixed KS estimate nor visit support/completeness is assumed. -/
 78 theorem operational_fresh_visit_mass (iv : State) (Q n c : Nat)
 79     (sample : Nat → Fin n → Program Bytes State Public)
 80     (S : AspisRR.Repaired.Simulator Tape)
 81     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 82     (provider : ChronologicalProviderFixed n c code)
 83     (law : ConditionalTableLawFixed S n code)
 84     (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
 85     (source : SourcePathsFixed S drawn path)
 86     (nc pc : Nat → Fin n) (adv : Adversary)
 87     (D : LiteralByteProtocol.Decoder) (d : Decision)
 88     (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
 89     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 90     (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
 91     (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
 92       DecoderPathsFixed H (run H P).1 v.history v.call
 93         (path v.publicInput v.history v.call)
 94         (ParsedAttachment.finalObserver (run H P).2.1.1.forgery
 95           (whole (run H P).2.1) v.history v.after)) →
 96     lazyMean (observe P) emptyTable (fun r => indicator (FreshVisitHit drawn whole r.2)) ≤
 97       BinCombinedMerkleCollision.kappa Q := by
 98   intro P budget decoder
 99   have trace_eq (H : Bytes → State) : (eval H (observe P)).1 = (run H P).1 := by
100     rw [eval_observe]; rfl
101   have counted (H : Bytes → State) : firstReads emptyTable (eval H (observe P)).1 ≤ Q := by
102     rw [trace_eq]
103     have eq := congrArg Prod.fst (run_projection H P)
104     rw [eq]
105     exact budget H
106   apply le_trans _ (BinCombinedMerkleCollision.mass iv Q (observe P) counted)
107   apply AllAddressFiatShamir.lazyMean_mono_of_eval
108   intro H
109   apply indicator_mono
110   intro hit
111   rw [eval_observe] at hit
112   obtain ⟨v,member,fresh,site,selected,within,bad⟩ := hit
113   obtain ⟨weight,support,positive⟩ :=
114     operational_visit_support H n sample S code law nc pc adv D d v member
115   have complete := (operational_visit_complete H n c sample code provider nc pc adv D d v member).2
116   have dec := decoder H v member
117   rw [← trace_eq H] at complete dec
118   have input_eq : (snapshot H P).output = (run H P).2.1 := rfl
119   have collision := ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
120     v.publicInput v.history (v.call,weight) support positive H (eval H (observe P))
121     (FS.eval_consistent H (observe P)) (counted H) complete v.after
122     (run H P).2.1.1.forgery (whole (run H P).2.1) dec fresh site selected within bad
123   exact collision
124
125 #check @eval_observe
126 #print axioms eval_observe
127 #check @observe_erase
128 #print axioms observe_erase
129 #check @operational_fresh_visit_mass
130 #print axioms operational_fresh_visit_mass
131 end AspisRR.VisitTrace
132 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalSimulatorMass.lean:41:47: warning: This simp argument is unused:
  AspisV8R19.OracleProgramOps.bind

Hint: Omit it from the simp argument list.
  [apply] simp only [observe, eval, eval_bind, ih, snapshot, run, List.append_nil]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@eval_observe : ∀ {Tape O : Type} (H : Bytes → State) (P : Trace Tape O),
  eval H (observe P) = ((snapshot H P).log, snapshot H P)
'AspisRR.VisitTrace.eval_observe' depends on axioms: [propext, Classical.choice, Quot.sound]
@observe_erase : ∀ {Tape O R : Type} (P : Trace Tape O) (k : O → Program Bytes State R),
  (AspisV8R19.OracleProgramOps.bind (observe P) fun s => k s.output) = AspisV8R19.OracleProgramOps.bind (erase P) k
'AspisRR.VisitTrace.observe_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_fresh_visit_mass : ∀ {Tape : Type} (iv : State) (Q n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ConditionalTableLawFixed S n code →
      ∀ (drawn : DrawsObserver Tape) (path : PathsObserver Tape),
        SourcePathsFixed S drawn path →
          ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision)
            (whole : Outcome × Bool → List (LiteralTranscript.Message × LiteralTranscript.Challenge)),
            have P :=
              experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
            (∀ (H : Bytes → State), firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
              (∀ (H : Bytes → State),
                  ∀ v ∈ (run H P).2.2.2,
                    DecoderPathsFixed H (run H P).1 v.history v.call (path v.publicInput v.history v.call)
                      (ParsedAttachment.finalObserver (run H P).2.1.1.forgery (whole (run H P).2.1) v.history
                        v.after)) →
                (lazyMean (observe P) emptyTable fun r => indicator (FreshVisitHit drawn whole r.2)) ≤
                  BinCombinedMerkleCollision.kappa Q
'AspisRR.VisitTrace.operational_fresh_visit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26OperationalVisits.lean

SHA256 `47ef25c109519d8b19263548ca3a735dad0f9e2d83b21d5c90ba256b11cfd5c1`; successful attempt `RR26-visits-2`.

```lean
  1 import AspisRR26VisitTrace
  2
  3 /-! Actual operational call-completion instrumentation. An invalid explicit
  4 witness produces no simulator visit; honest sampling retains every query. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisRR.Repaired AspisRR.Operational
 12 open AspisR1 OraclePortStoredExperimentC4
 13 variable {Tape Seed O : Type}
 14 attribute [local instance] Classical.propDecidable
 15
 16 /-- The same history tracker applied to the reply projection of the code. -/
 17 theorem track_reply (P : Program Bytes State (JointCall Tape)) (h : History)
 18     (k : Reply → History → Program Bytes State O) :
 19     bind (track P h) (fun rh => k rh.1.reply rh.2) =
 20       bind (track (bind P (fun r => .done r.reply)) h) (fun rh => k rh.1 rh.2) := by
 21   induction P generalizing h with
 22   | done r => rfl
 23   | ask a next ih =>
 24       simp only [track, AspisV8R19.OracleProgramOps.bind]
 25       congr 1; funext v; exact ih v _
 26
 27 /-- A visit event occurs only after the SAME code has returned. No record is
 28 reconstructed from a fibre of the public projection. -/
 29 def invoke (code : Public → History → Program Bytes State (JointCall Tape))
 30     (x : Public) (h : History) (k : Reply → History → Trace Tape O) : Trace Tape O :=
 31   seq (lift .simulator (track (code x h) h)) fun rh =>
 32     .visit x h rh.1 (k rh.1.reply rh.2)
 33
 34 theorem erase_invoke (code : Public → History → Program Bytes State (JointCall Tape))
 35     (x : Public) (h : History) (k : Reply → History → Trace Tape O) :
 36     erase (invoke code x h k) =
 37       bind (track (bind (code x h) (fun r => .done r.reply)) h)
 38         (fun rh => erase (k rh.1 rh.2)) := by
 39   rw [invoke, erase_seq, erase_lift]
 40   simpa only [erase] using track_reply (code x h) h (fun reply hh => erase (k reply hh))
 41
 42 def game
 43     (sample : Nat → Seed → Program Bytes State Public)
 44     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 45     (nc pc : Nat → Seed) :
 46     Adversary → Nat → List Public → List Public → Nat → History → Trace Tape Outcome
 47   | .output f, j, xs, hs, q, _ => .done ⟨f,xs,hs,q,j⟩
 48   | .hash a k, j, xs, hs, q, h => .ask .adversary a fun v =>
 49       game sample code nc pc (k v) j xs hs (q+1)
 50         ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩
 51   | .prove x w k, j, xs, hs, q, h =>
 52       if LiteralProtocol.relation x w then
 53         invoke (code (pc j)) x h fun reply hh =>
 54           game sample code nc pc (k reply) (j+1) (x::xs) hs q
 55             ⟨hh.table,hh.log,hh.replies ++ [reply]⟩
 56       else game sample code nc pc (k none) (j+1) (x::xs) hs q
 57         ⟨h.table,h.log,h.replies ++ [none]⟩
 58   | .prove_h i k, j, xs, hs, q, h =>
 59       seq (lift .sampler (track (sample i (nc j)) h)) fun xh =>
 60         invoke (code (pc j)) xh.1 xh.2 fun reply hh =>
 61           game sample code nc pc (k reply) (j+1) (xh.1::xs) (xh.1::hs) q
 62             ⟨hh.table,hh.log,hh.replies ++ [reply]⟩
 63
 64 theorem erase_game
 65     (sample : Nat → Seed → Program Bytes State Public)
 66     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 67     (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
 68     (xs hs : List Public) (q : Nat) (h : History) :
 69     erase (game sample code nc pc adv j xs hs q h) =
 70       witnessFreeGame sample (fun s x h => bind (code s x h) (fun r => .done r.reply))
 71         nc pc adv j xs hs q h := by
 72   induction adv generalizing j xs hs q h with
 73   | output f => rfl
 74   | hash a k ih =>
 75       simp only [game, erase, witnessFreeGame]
 76       congr 1; funext v; exact ih v _ _ _ _ _
 77   | prove x w k ih =>
 78       by_cases rel : LiteralProtocol.relation x w
 79       · simp only [game, if_pos rel, erase_invoke, witnessFreeGame, Prove, if_pos rel]
 80         congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 81       · simp only [game, if_neg rel, witnessFreeGame, Prove, if_neg rel, track,
 82           AspisV8R19.OracleProgramOps.bind]
 83         exact ih none _ _ _ _ _
 84   | prove_h i k ih =>
 85       simp only [game, erase_seq, erase_lift, erase_invoke, witnessFreeGame]
 86       congr 1; funext xh
 87       congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 88
 89 /-- The verifier is on the same tree and receives its own causal origin. -/
 90 def experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
 91     (P : Trace Tape Outcome) : Trace Tape (Outcome × Bool) :=
 92   seq P (fun o => seq (lift .verifier (AspisR33.HitMass.verifier D d o.forgery))
 93     (fun ok => .done (o,ok)))
 94
 95 theorem erase_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
 96     (P : Trace Tape Outcome) :
 97     erase (experiment D d P) = AspisRR.experiment D d (erase P) := by
 98   simp only [experiment, erase_seq, erase_lift, erase, AspisRR.experiment]
 99
100 /-- Operational attachment uses the existing guarded realization, not a new
101 conformance assumption about a visit list. -/
102 theorem operational_endpoint (n : Nat)
103     (sample : Nat → Fin n → Program Bytes State (Public × Witness))
104     (valid : ∀ i s, ValidSample (sample i s))
105     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
106     (sim : Fin n → Public → History → Program Bytes State Reply)
107     (realization : OperationalRealizationFixed n code sim)
108     (nc pc : Nat → Fin n) (adv : Adversary)
109     (D : LiteralByteProtocol.Decoder) (d : Decision) :
110     erase (experiment D d (game (fun i s => publicOnly (sample i s)) code nc pc
111       adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)) =
112       AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
113         ⟨emptyTable,[],[]⟩) := by
114   rw [erase_experiment, erase_game, allSim_witness_free sample valid]
115   have eq : (fun s x h => bind (code s x h) (fun r => .done r.reply)) = sim := by
116     funext s x h; exact (realization.2 s x h).symm
117   rw [eq]
118
119 #check @track_reply
120 #print axioms track_reply
121 #check @erase_invoke
122 #print axioms erase_invoke
123 #check @erase_game
124 #print axioms erase_game
125 #check @erase_experiment
126 #print axioms erase_experiment
127 #check @operational_endpoint
128 #print axioms operational_endpoint
129 end AspisRR.VisitTrace
130 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:79:25: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:79:75: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:81:25: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:81:61: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:79:25: warning: This simp argument is unused:
  if_pos rel

Hint: Omit it from the simp argument list.
  [apply] simp only [game, erase_invoke, witnessFreeGame, Prove, if_pos rel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26OperationalVisits.lean:81:25: warning: This simp argument is unused:
  if_neg rel

Hint: Omit it from the simp argument list.
  [apply] simp only [game, witnessFreeGame, Prove, if_neg rel, track, AspisV8R19.OracleProgramOps.bind]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@track_reply : ∀ {Tape O : Type} (P : Program Bytes State (JointCall Tape)) (h : History)
  (k : Reply → History → Program Bytes State O),
  (AspisV8R19.OracleProgramOps.bind (track P h) fun rh => k rh.1.reply rh.2) =
    AspisV8R19.OracleProgramOps.bind (track (AspisV8R19.OracleProgramOps.bind P fun r => Program.done r.reply) h)
      fun rh => k rh.1 rh.2
'AspisRR.VisitTrace.track_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
@erase_invoke : ∀ {Tape O : Type} (code : Public → History → Program Bytes State (JointCall Tape)) (x : Public)
  (h : History) (k : Reply → History → Trace Tape O),
  erase (invoke code x h k) =
    AspisV8R19.OracleProgramOps.bind
      (track (AspisV8R19.OracleProgramOps.bind (code x h) fun r => Program.done r.reply) h) fun rh =>
      erase (k rh.1 rh.2)
'AspisRR.VisitTrace.erase_invoke' depends on axioms: [propext, Classical.choice, Quot.sound]
@erase_game : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary) (j : ℕ)
  (xs hs : List Public) (q : ℕ) (h : History),
  erase (game sample code nc pc adv j xs hs q h) =
    witnessFreeGame sample (fun s x h => AspisV8R19.OracleProgramOps.bind (code s x h) fun r => Program.done r.reply) nc
      pc adv j xs hs q h
'AspisRR.VisitTrace.erase_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@erase_experiment : ∀ {Tape : Type} (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Trace Tape Outcome),
  erase (experiment D d P) = AspisRR.experiment D d (erase P)
'AspisRR.VisitTrace.erase_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_endpoint : ∀ {Tape : Type} (n : ℕ) (sample : ℕ → Fin n → Program Bytes State (Public × Witness)),
  (∀ (i : ℕ) (s : Fin n), ValidSample (sample i s)) →
    ∀ (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
      (sim : Fin n → Public → History → Program Bytes State Reply),
      OperationalRealizationFixed n code sim →
        ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision),
          erase
              (experiment D d
                (game (fun i s => publicOnly (sample i s)) code nc pc adv 0 [] [] 0
                  { table := emptyTable, log := [], replies := [] })) =
            AspisRR.experiment D d
              (allSimGame sample sim nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] })
'AspisRR.VisitTrace.operational_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26OriginPartition.lean

SHA256 `e506541ca570c14d18a1191454f924fc93877aae7edd27a3a865ebb9eb196081`; successful attempt `RR26-partition-2`.

```lean
  1 import AspisRR26OperationalVisits
  2
  3 /-! Exact four-way localization of canonical KS starts. This retains the
  4 sampler and verifier arms and makes no claim that they are simulator reads. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS FS2 R0C.V3 AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisV8R19.CausalFirstHitUnionBound
 12 open AspisR1 OraclePortStoredExperimentC4
 13 variable {Tape O X M C Y : Type}
 14 attribute [local instance] Classical.propDecidable
 15
 16 def choose (origin : Origin) : Origin → Bool := fun actual => decide (actual = origin)
 17
 18 /-- Four origins cover the SAME canonical decoder test, with the table before
 19 each start and the entire retained completion suffix. -/
 20 theorem hit_four_way (dec : Dec X M C Bytes State Y)
 21     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 22     (P : Trace Tape O) (H : Bytes → State) (t : Table Bytes State) :
 23     hitsChain3 dec bad t (eval H (erase P)).1 ↔
 24       AspisRR.MarkedMass.Hit dec bad (mark (choose .adversary) P) t (eval H (erase P)).1 ∨
 25       AspisRR.MarkedMass.Hit dec bad (mark (choose .sampler) P) t (eval H (erase P)).1 ∨
 26       AspisRR.MarkedMass.Hit dec bad (mark (choose .simulator) P) t (eval H (erase P)).1 ∨
 27       AspisRR.MarkedMass.Hit dec bad (mark (choose .verifier) P) t (eval H (erase P)).1 := by
 28   induction P generalizing t with
 29   | done o => simp only [erase, eval, mark, hitsChain3, AspisRR.MarkedMass.Hit, or_self]
 30   | ask origin a next ih =>
 31       simp only [erase, eval, mark, hitsChain3, AspisRR.MarkedMass.Hit]
 32       change (AspisRR.MarkedMass.Start dec bad t a ((a,H a)::(eval H (erase (next (H a)))).1) ∨ _) ↔ _
 33       rw [ih (H a) (put t a (H a))]
 34       cases origin <;> simp only [choose, reduceCtorEq, decide_true, decide_false, Bool.false_eq_true,
 35         true_and, false_and, false_or] <;> tauto
 36   | visit x h r next ih => exact ih t
 37
 38 /-- The actual all-simulated experiment, not an arbitrary RR-side marking.
 39 Sampler and verifier are explicit residual arms awaiting their own bounds. -/
 40 theorem operational_scan_four_way (n : Nat)
 41     (sample : Nat → Fin n → Program Bytes State (Public × Witness))
 42     (valid : ∀ i s, AspisRR.Operational.ValidSample (sample i s))
 43     (code : Fin n → Public → History → Program Bytes State (AspisRR.Repaired.JointCall Tape))
 44     (sim : Fin n → Public → History → Program Bytes State Reply)
 45     (realization : AspisRR.Repaired.OperationalRealizationFixed n code sim)
 46     (nc pc : Nat → Fin n) (adv : Adversary)
 47     (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
 48     let P := experiment D d (game (fun i s => AspisRR.Operational.publicOnly (sample i s))
 49       code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
 50     let log := (eval H (AspisRR.experiment D d (AspisRR.Operational.allSimGame
 51       sample sim nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))).1
 52     (∃ s ∈ AspisRR.KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
 53       AspisRR.KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal
 54         (AspisCharge40.classifier40 AspisOneTx.decodePairS) s) ↔
 55       AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
 56         (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .adversary) P) emptyTable log ∨
 57       AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
 58         (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .sampler) P) emptyTable log ∨
 59       AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
 60         (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .simulator) P) emptyTable log ∨
 61       AspisRR.MarkedMass.Hit AspisRows40.FinalStarts.decFinal
 62         (AspisCharge40.classifier40 AspisOneTx.decodePairS) (mark (choose .verifier) P) emptyTable log := by
 63   dsimp only
 64   rw [← operational_endpoint n sample valid code sim realization nc pc adv D d]
 65   rw [← AspisRR.KSSelectedScan.hit_iff]
 66   exact hit_four_way _ _ _ H emptyTable
 67
 68 #check @hit_four_way
 69 #print axioms hit_four_way
 70 #check @operational_scan_four_way
 71 #print axioms operational_scan_four_way
 72 end AspisRR.VisitTrace
 73 end
```

Full final checks and axioms:

```text
@hit_four_way : ∀ {Tape O X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (P : Trace Tape O) (H : Bytes → State)
  (t : Table Bytes State),
  hitsChain3 dec bad t (eval H (erase P)).1 ↔
    MarkedMass.Hit dec bad (mark (choose Origin.adversary) P) t (eval H (erase P)).1 ∨
      MarkedMass.Hit dec bad (mark (choose Origin.sampler) P) t (eval H (erase P)).1 ∨
        MarkedMass.Hit dec bad (mark (choose Origin.simulator) P) t (eval H (erase P)).1 ∨
          MarkedMass.Hit dec bad (mark (choose Origin.verifier) P) t (eval H (erase P)).1
'AspisRR.VisitTrace.hit_four_way' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_scan_four_way : ∀ {Tape : Type} (n : ℕ) (sample : ℕ → Fin n → Program Bytes State (Public × Witness)),
  (∀ (i : ℕ) (s : Fin n), Operational.ValidSample (sample i s)) →
    ∀ (code : Fin n → Public → History → Program Bytes State (Repaired.JointCall Tape))
      (sim : Fin n → Public → History → Program Bytes State Reply),
      Repaired.OperationalRealizationFixed n code sim →
        ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State),
          have P :=
            experiment D d
              (game (fun i s => Operational.publicOnly (sample i s)) code nc pc adv 0 [] [] 0
                { table := emptyTable, log := [], replies := [] });
          have log :=
            (eval H
                (AspisRR.experiment D d
                  (Operational.allSimGame sample sim nc pc adv 0 [] [] 0
                    { table := emptyTable, log := [], replies := [] }))).1;
          (∃ s ∈ KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
              KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal
                (AspisCharge40.classifier40 AspisOneTx.decodePairS) s) ↔
            MarkedMass.Hit AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
                (mark (choose Origin.adversary) P) emptyTable log ∨
              MarkedMass.Hit AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
                  (mark (choose Origin.sampler) P) emptyTable log ∨
                MarkedMass.Hit AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
                    (mark (choose Origin.simulator) P) emptyTable log ∨
                  MarkedMass.Hit AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
                    (mark (choose Origin.verifier) P) emptyTable log
'AspisRR.VisitTrace.operational_scan_four_way' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26PaidAttachment.lean

SHA256 `50b68a5213d361d7001e5d522dd516430773428319fd8ce11847dbeec7828f1a`; successful attempt `RR26-paidattach-1`.

```lean
  1 import AspisRR26OriginPartition
  2 import AspisRR25OperationalPaidMass
  3
  4 /-! The four-origin execution's paid projection is exactly round 25's paid
  5 tree, including relation gates and honest samples. No new adversary domain. -/
  6 set_option autoImplicit false
  7 noncomputable section
  8 namespace AspisRR.VisitTrace
  9 open FS FS2 AspisV8PairedCommitment
 10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12 open AspisRR.Repaired AspisRR.Operational
 13 open AspisR1 OraclePortStoredExperimentC4
 14 variable {Tape Seed O : Type}
 15 attribute [local instance] Classical.propDecidable
 16
 17 /-- Reply projection commutes with tracking in the unpaid marked program. -/
 18 theorem marked_track_reply (P : Program Bytes State (JointCall Tape)) (h : History)
 19     (k : Reply → History → AspisRR.MarkedMass.Marked Bytes State O) :
 20     AspisRR.OperationalOrigins.seq (AspisRR.OperationalOrigins.lift false (track P h))
 21         (fun rh => k rh.1.reply rh.2) =
 22       AspisRR.OperationalOrigins.seq
 23         (AspisRR.OperationalOrigins.lift false (track (bind P (fun r => .done r.reply)) h))
 24         (fun rh => k rh.1 rh.2) := by
 25   induction P generalizing h with
 26   | done r => rfl
 27   | ask a next ih =>
 28       simp only [track, AspisV8R19.OracleProgramOps.bind,
 29         AspisRR.OperationalOrigins.lift, AspisRR.OperationalOrigins.seq]
 30       congr 1; funext v; exact ih v _
 31
 32 theorem paid_invoke (code : Public → History → Program Bytes State (JointCall Tape))
 33     (x : Public) (h : History) (k : Reply → History → Trace Tape O) :
 34     mark (choose .adversary) (invoke code x h k) =
 35       AspisRR.OperationalOrigins.seq
 36         (AspisRR.OperationalOrigins.lift false
 37           (track (bind (code x h) (fun r => .done r.reply)) h))
 38         (fun rh => mark (choose .adversary) (k rh.1 rh.2)) := by
 39   rw [invoke, mark_seq, mark_lift]
 40   simpa only [mark, choose, reduceCtorEq, decide_false] using
 41     marked_track_reply (code x h) h (fun reply hh => mark (choose .adversary) (k reply hh))
 42
 43 theorem paid_game
 44     (sample : Nat → Seed → Program Bytes State Public)
 45     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 46     (nc pc : Nat → Seed) (adv : Adversary) (j : Nat)
 47     (xs hs : List Public) (q : Nat) (h : History) :
 48     mark (choose .adversary) (game sample code nc pc adv j xs hs q h) =
 49       AspisRR.OperationalOrigins.game sample
 50         (fun s x h => bind (code s x h) (fun r => .done r.reply)) nc pc adv j xs hs q h := by
 51   induction adv generalizing j xs hs q h with
 52   | output f => rfl
 53   | hash a k ih =>
 54       simp only [game, mark, AspisRR.OperationalOrigins.game, choose, decide_true]
 55       congr 1; funext v; exact ih v _ _ _ _ _
 56   | prove x w k ih =>
 57       by_cases rel : LiteralProtocol.relation x w
 58       · simp only [game, if_pos rel, paid_invoke, AspisRR.OperationalOrigins.game,
 59           Prove, if_pos rel]
 60         congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 61       · simp only [game, if_neg rel, AspisRR.OperationalOrigins.game, Prove, if_neg rel,
 62           track, AspisRR.OperationalOrigins.lift, AspisRR.OperationalOrigins.seq]
 63         exact ih none _ _ _ _ _
 64   | prove_h i k ih =>
 65       simp only [game, mark_seq, mark_lift, paid_invoke,
 66         AspisRR.OperationalOrigins.game, choose, reduceCtorEq, decide_false]
 67       congr 1; funext xh
 68       congr 1; funext rh; exact ih rh.1 _ _ _ _ _
 69
 70 theorem paid_experiment (D : LiteralByteProtocol.Decoder) (d : Decision)
 71     (P : Trace Tape Outcome) :
 72     mark (choose .adversary) (experiment D d P) =
 73       AspisRR.OperationalOrigins.experiment D d (mark (choose .adversary) P) := by
 74   simp only [experiment, mark_seq, mark_lift, mark, choose, reduceCtorEq, decide_false,
 75     AspisRR.OperationalOrigins.experiment]
 76
 77 /-- The paid branch of this SAME four-origin tree has the existing Q_H cap.
 78 The budget is still HashLimit, not a silent replacement of outcome Budget. -/
 79 theorem paid_count
 80     (sample : Nat → Seed → Program Bytes State Public)
 81     (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 82     (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat)
 83     (limit : AspisRR.OperationalOrigins.HashLimit adv Q_H)
 84     (D : LiteralByteProtocol.Decoder) (d : Decision) :
 85     AspisRR.MarkedMass.CountBound
 86       (mark (choose .adversary) (experiment D d
 87         (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩))) Q_H := by
 88   rw [paid_experiment, paid_game]
 89   apply AspisRR.OperationalOrigins.experiment_count
 90   exact AspisRR.OperationalOrigins.game_count sample _ nc pc adv Q_H limit
 91     0 [] [] 0 ⟨emptyTable,[],[]⟩
 92
 93 #check @marked_track_reply
 94 #print axioms marked_track_reply
 95 #check @paid_invoke
 96 #print axioms paid_invoke
 97 #check @paid_game
 98 #print axioms paid_game
 99 #check @paid_experiment
100 #print axioms paid_experiment
101 #check @paid_count
102 #print axioms paid_count
103 end AspisRR.VisitTrace
104 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:58:25: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:59:17: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:61:25: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:61:77: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:58:25: warning: This simp argument is unused:
  if_pos rel

Hint: Omit it from the simp argument list.
  [apply] simp only [game, paid_invoke, AspisRR.OperationalOrigins.game, Prove, if_pos rel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26PaidAttachment.lean:61:25: warning: This simp argument is unused:
  if_neg rel

Hint: Omit it from the simp argument list.
  [apply] simp only [game, AspisRR.OperationalOrigins.game, Prove, if_neg rel, track, AspisRR.OperationalOrigins.lift,
    AspisRR.OperationalOrigins.seq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
@marked_track_reply : ∀ {Tape O : Type} (P : Program Bytes State (JointCall Tape)) (h : History)
  (k : Reply → History → MarkedMass.Marked Bytes State O),
  (OperationalOrigins.seq (OperationalOrigins.lift false (track P h)) fun rh => k rh.1.reply rh.2) =
    OperationalOrigins.seq
      (OperationalOrigins.lift false (track (AspisV8R19.OracleProgramOps.bind P fun r => Program.done r.reply) h))
      fun rh => k rh.1 rh.2
'AspisRR.VisitTrace.marked_track_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_invoke : ∀ {Tape O : Type} (code : Public → History → Program Bytes State (JointCall Tape)) (x : Public)
  (h : History) (k : Reply → History → Trace Tape O),
  mark (choose Origin.adversary) (invoke code x h k) =
    OperationalOrigins.seq
      (OperationalOrigins.lift false
        (track (AspisV8R19.OracleProgramOps.bind (code x h) fun r => Program.done r.reply) h))
      fun rh => mark (choose Origin.adversary) (k rh.1 rh.2)
'AspisRR.VisitTrace.paid_invoke' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_game : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary) (j : ℕ)
  (xs hs : List Public) (q : ℕ) (h : History),
  mark (choose Origin.adversary) (game sample code nc pc adv j xs hs q h) =
    OperationalOrigins.game sample
      (fun s x h => AspisV8R19.OracleProgramOps.bind (code s x h) fun r => Program.done r.reply) nc pc adv j xs hs q h
'AspisRR.VisitTrace.paid_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_experiment : ∀ {Tape : Type} (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Trace Tape Outcome),
  mark (choose Origin.adversary) (experiment D d P) =
    OperationalOrigins.experiment D d (mark (choose Origin.adversary) P)
'AspisRR.VisitTrace.paid_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
@paid_count : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (Q_H : ℕ),
  OperationalOrigins.HashLimit adv Q_H →
    ∀ (D : LiteralByteProtocol.Decoder) (d : Decision),
      MarkedMass.CountBound
        (mark (choose Origin.adversary)
          (experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] })))
        Q_H
'AspisRR.VisitTrace.paid_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26SamplerDomain.lean

SHA256 `a98777a7fb095f1d60f7b8ed1dcd8730a9fb3f45b56a06f5add3b98c248b010c`; successful attempt `RR26-sampler-1`.

```lean
  1 import AspisRR26PaidAttachment
  2
  3 /-! Scope of the EXISTING sampler precondition. This is an interface
  4  diagnostic, not a counterexample to the selected client sampler or KSFail. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS FS2 R0C.V3 AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisRR.Operational
 12 open AspisR1 OraclePortStoredExperimentC4
 13 variable {O X M C Y : Type}
 14 attribute [local instance] Classical.propDecidable
 15
 16 /-- ValidSample constrains only returned pairs. It permits ANY ordinary
 17 oracle-query prefix, so it cannot by itself localize sampler addresses. -/
 18 theorem valid_sample_prefix (P : Program Bytes State O) (x : Public) (w : Witness)
 19     (valid : LiteralProtocol.relation x w) :
 20     ValidSample (bind P (fun _ => .done (x,w))) := by
 21   induction P with
 22   | done o => exact valid
 23   | ask a next ih => exact ih
 24
 25 /-- publicOnly retains that prefix exactly, even under valid sampling. -/
 26 theorem public_sample_prefix (P : Program Bytes State O) (x : Public) (w : Witness) :
 27     publicOnly (bind P (fun _ => .done (x,w))) = bind P (fun _ => .done x) := by
 28   induction P with
 29   | done o => rfl
 30   | ask a next ih =>
 31       simp only [AspisV8R19.OracleProgramOps.bind, publicOnly]
 32       congr 1; funext v; exact ih v
 33
 34 /-- A permitted valid sampler read may satisfy the canonical start predicate.
 35 The premise is an explicit Start witness, not a KS failure witness or an
 36 assertion about any real Rust sampler. Both paid and S-only substitutes lose
 37 this arm even when the simulator itself makes no queries. -/
 38 theorem valid_sampler_start
 39     (dec : Dec X M C Bytes State Y)
 40     (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 41     (x : Public) (w : Witness) (valid : LiteralProtocol.relation x w)
 42     (a : Bytes) (f : Input) (H : Bytes → State)
 43     (start : AspisRR.MarkedMass.Start dec bad emptyTable a [(a,H a)]) :
 44     ValidSample (.ask a (fun _ => .done (x,w))) ∧
 45       let P := game (Tape := Unit)
 46         (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
 47         (fun _ _ h => .done (AspisRR.Repaired.abortRecord () h))
 48         (fun _ => ()) (fun _ => ()) (.prove_h 0 (fun _ => .output f))
 49         0 [] [] 0 ⟨emptyTable,[],[]⟩
 50       (eval H (erase P)).1 = [(a,H a)] ∧
 51       AspisRR.MarkedMass.Hit dec bad (mark (choose .sampler) P) emptyTable
 52         (eval H (erase P)).1 := by
 53   refine ⟨fun _ => valid,?_⟩
 54   exact ⟨rfl,Or.inl ⟨rfl,start⟩⟩
 55
 56 #check @valid_sample_prefix
 57 #print axioms valid_sample_prefix
 58 #check @public_sample_prefix
 59 #print axioms public_sample_prefix
 60 #check @valid_sampler_start
 61 #print axioms valid_sampler_start
 62 end AspisRR.VisitTrace
 63 end
```

Full final checks and axioms:

```text
@valid_sample_prefix : ∀ {O : Type} (P : Program Bytes State O) (x : Public) (w : Witness),
  LiteralProtocol.relation x w → ValidSample (AspisV8R19.OracleProgramOps.bind P fun x_1 => Program.done (x, w))
'AspisRR.VisitTrace.valid_sample_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
@public_sample_prefix : ∀ {O : Type} (P : Program Bytes State O) (x : Public) (w : Witness),
  publicOnly (AspisV8R19.OracleProgramOps.bind P fun x_1 => Program.done (x, w)) =
    AspisV8R19.OracleProgramOps.bind P fun x_1 => Program.done x
'AspisRR.VisitTrace.public_sample_prefix' depends on axioms: [propext, Quot.sound]
@valid_sampler_start : ∀ {X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (x : Public) (w : Witness),
  LiteralProtocol.relation x w →
    ∀ (a : Bytes) (f : Input) (H : Bytes → State),
      MarkedMass.Start dec bad emptyTable a [(a, H a)] →
        ValidSample (Program.ask a fun x_1 => Program.done (x, w)) ∧
          have P :=
            game (fun x_1 x_2 => Program.ask a fun x_3 => Program.done x)
              (fun x x_1 h => Program.done (Repaired.abortRecord () h)) (fun x => ()) (fun x => ())
              (Adversary.prove_h 0 fun x => Adversary.output f) 0 [] [] 0
              { table := emptyTable, log := [], replies := [] };
          (eval H (erase P)).1 = [(a, H a)] ∧
            MarkedMass.Hit dec bad (mark (choose Origin.sampler) P) emptyTable (eval H (erase P)).1
'AspisRR.VisitTrace.valid_sampler_start' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26VisitAssembly.lean

SHA256 `fe2c37cd0f49d4da864dbb5537ef791b511f44090c78f6a1e0366b146f871df8`; successful attempt `RR26-assembly-2`.

```lean
  1 import AspisRR26OperationalVisits
  2
  3 /-! Prefix/call/suffix assembly on the same chronological interpreter trace.
  4 The only simulator assumption is the existing chronological-provider row. -/
  5 set_option autoImplicit false
  6 noncomputable section
  7 namespace AspisRR.VisitTrace
  8 open FS AspisV8PairedCommitment
  9 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 10 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 11 open AspisRR.Repaired AspisRR.Operational
 12 open AspisR1 OraclePortStoredExperimentC4
 13 variable {Tape Seed O R : Type}
 14 attribute [local instance] Classical.propDecidable
 15
 16 def TableAgrees (H : Bytes → State) (t : Table Bytes State) : Prop :=
 17   ∀ a v, t a = some v → v = H a
 18
 19 theorem agrees_put (H : Bytes → State) (t : Table Bytes State)
 20     (agree : TableAgrees H t) (a : Bytes) : TableAgrees H (put t a (H a)) := by
 21   intro b v hv
 22   by_cases eq : b = a
 23   · subst b; simpa only [put, ite_true, Option.some.injEq] using hv.symm
 24   · exact agree b v (by simpa only [put, if_neg eq] using hv)
 25
 26 theorem complete_agrees (H : Bytes → State) (t : Table Bytes State)
 27     (agree : TableAgrees H t) : complete t H = H := by
 28   funext a
 29   cases ht : t a with
 30   | none => simp only [complete, ht, Option.getD_none]
 31   | some v => simp only [complete, ht, Option.getD_some]; exact agree a v ht
 32
 33 theorem track_agrees (H : Bytes → State) (P : Program Bytes State O)
 34     (h : History) (agree : TableAgrees H h.table) :
 35     TableAgrees H (eval H (track P h)).2.2.table := by
 36   induction P generalizing h with
 37   | done o => exact agree
 38   | ask a next ih => exact ih (H a) _ (agrees_put H h.table agree a)
 39
 40 /-- Deterministic event-position invariant; proved for the operational tree
 41 below. It is not an extra theorem premise on a simulator or an observer. -/
 42 def Aligned (H : Bytes → State) : List (Bytes × State) → Trace Tape O → Prop
 43   | _, .done _ => True
 44   | before, .ask _ a next => Aligned H (before ++ [(a,H a)]) (next (H a))
 45   | before, .visit _ h r next => before = h.log ++ r.log ∧ Aligned H before next
 46
 47 theorem aligned_lift (H : Bytes → State) (origin : Origin)
 48     (P : Program Bytes State O) (k : O → Trace Tape R) (before : List (Bytes × State))
 49     (tail : Aligned H (before ++ (eval H P).1) (k (eval H P).2)) :
 50     Aligned H before (seq (lift origin P) k) := by
 51   induction P generalizing before with
 52   | done o => simpa only [eval, erase, lift, seq, List.append_nil] using tail
 53   | ask a next ih =>
 54       apply ih (H a) (before ++ [(a,H a)])
 55       simpa only [eval, List.append_assoc, List.singleton_append] using tail
 56
 57 theorem aligned_seq (H : Bytes → State) (P : Trace Tape O)
 58     (k : O → Trace Tape R) (before : List (Bytes × State))
 59     (head : Aligned H before P)
 60     (tail : Aligned H (before ++ (eval H (erase P)).1) (k (eval H (erase P)).2)) :
 61     Aligned H before (seq P k) := by
 62   induction P generalizing before with
 63   | done o => simpa only [eval, erase, lift, seq, List.append_nil] using tail
 64   | ask origin a next ih =>
 65       apply ih (H a) _ head
 66       simpa only [erase, eval, List.append_assoc, List.singleton_append] using tail
 67   | visit x h r next ih => exact ⟨head.1,ih before head.2 tail⟩
 68
 69 theorem aligned_invoke (H : Bytes → State) (n c : Nat)
 70     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 71     (provider : ChronologicalProviderFixed n c code)
 72     (t : Fin n) (x : Public) (h : History) (agree : TableAgrees H h.table)
 73     (k : Reply → History → Trace Tape O)
 74     (tail : ∀ reply hh, TableAgrees H hh.table → Aligned H hh.log (k reply hh)) :
 75     Aligned H h.log (invoke (code t) x h k) := by
 76   unfold invoke
 77   apply aligned_lift
 78   have logged := (provider.2 t x h H).1
 79   rw [complete_agrees H h.table agree] at logged
 80   have tracked := track_agrees H (code t x h) h agree
 81   rw [track_eval] at tracked ⊢
 82   refine ⟨by rw [logged],?_⟩
 83   exact tail _ _ tracked
 84
 85 /-- Every actually reached simulator visit has its real pre-call log. Failed
 86 relation gates create no fictitious calls. Sampler reads advance that history. -/
 87 theorem aligned_game (H : Bytes → State) (n c : Nat)
 88     (sample : Nat → Fin n → Program Bytes State Public)
 89     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 90     (provider : ChronologicalProviderFixed n c code)
 91     (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
 92     (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
 93     Aligned H h.log (game sample code nc pc adv j xs hs q h) := by
 94   induction adv generalizing j xs hs q h with
 95   | output f => trivial
 96   | hash a k ih =>
 97       exact ih (H a) j xs hs (q+1)
 98         ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
 99         (agrees_put H h.table agree a)
100   | prove x w k ih =>
101       by_cases rel : LiteralProtocol.relation x w
102       · rw [game, if_pos rel]
103         apply aligned_invoke H n c code provider (pc j) x h agree
104         intro reply hh good
105         exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
106       · rw [game, if_neg rel]
107         exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
108   | prove_h i k ih =>
109       unfold game
110       apply aligned_lift
111       have good := track_agrees H (sample i (nc j)) h agree
112       rw [track_eval] at good ⊢
113       apply aligned_invoke H n c code provider (pc j) _ _ good
114       intro reply hh good'
115       exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'
116
117 theorem aligned_experiment (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
118     (d : Decision) (P : Trace Tape Outcome) (before : List (Bytes × State))
119     (head : Aligned H before P) : Aligned H before (experiment D d P) := by
120   apply aligned_seq H P _ before head
121   apply aligned_lift
122   trivial
123
124 /-- EXACT whole-trace decomposition, not just a membership/sublist claim. -/
125 theorem invocation_decomposition (H : Bytes → State) (P : Trace Tape O)
126     (before : List (Bytes × State)) (aligned : Aligned H before P)
127     (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
128     before ++ (run H P).1 = v.history.log ++ v.call.log ++ v.after := by
129   induction P generalizing before with
130   | done o => cases member
131   | ask origin a next ih =>
132       have eq := ih (H a) _ aligned member
133       simpa only [run, List.append_assoc, List.singleton_append] using eq
134   | visit x h r next ih =>
135       rcases List.mem_cons.mp member with eq | member
136       · subst v
137         exact congrArg (fun log => log ++ (run H next).1) aligned.1
138       · exact ih before aligned.2 member
139
140 /-- The complete-log premise of the repaired simulator collision theorem is
141 therefore derived for this instrumented operational game plus verifier. -/
142 theorem operational_visit_complete (H : Bytes → State) (n c : Nat)
143     (sample : Nat → Fin n → Program Bytes State Public)
144     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
145     (provider : ChronologicalProviderFixed n c code)
146     (nc pc : Nat → Fin n) (adv : Adversary)
147     (D : LiteralByteProtocol.Decoder) (d : Decision) :
148     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
149     ∀ v ∈ (run H P).2.2.2,
150       (run H P).1 = v.history.log ++ v.call.log ++ v.after ∧
151       (v.history.log ++ v.call.log).Sublist (run H P).1 := by
152   dsimp only
153   intro v member
154   have aligned := aligned_experiment H D d _ []
155     (aligned_game H n c sample code provider nc pc adv 0 [] [] 0
156       ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv))
157   have eq := invocation_decomposition H _ [] aligned v member
158   simp only [List.nil_append] at eq
159   exact ⟨eq,by rw [eq]; exact List.sublist_append_left _ _⟩
160
161 #check @agrees_put
162 #print axioms agrees_put
163 #check @complete_agrees
164 #print axioms complete_agrees
165 #check @track_agrees
166 #print axioms track_agrees
167 #check @aligned_lift
168 #print axioms aligned_lift
169 #check @aligned_seq
170 #print axioms aligned_seq
171 #check @aligned_invoke
172 #print axioms aligned_invoke
173 #check @aligned_game
174 #print axioms aligned_game
175 #check @aligned_experiment
176 #print axioms aligned_experiment
177 #check @invocation_decomposition
178 #print axioms invocation_decomposition
179 #check @operational_visit_complete
180 #print axioms operational_visit_complete
181 end AspisRR.VisitTrace
182 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26VisitAssembly.lean:24:41: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26VisitAssembly.lean:102:18: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26VisitAssembly.lean:106:18: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
agrees_put : ∀ (H : Bytes → State) (t : Table Bytes State),
  TableAgrees H t → ∀ (a : Bytes), TableAgrees H (put t a (H a))
'AspisRR.VisitTrace.agrees_put' depends on axioms: [propext]
complete_agrees : ∀ (H : Bytes → State) (t : Table Bytes State), TableAgrees H t → complete t H = H
'AspisRR.VisitTrace.complete_agrees' depends on axioms: [propext, Quot.sound]
@track_agrees : ∀ {O : Type} (H : Bytes → State) (P : Program Bytes State O) (h : History),
  TableAgrees H h.table → TableAgrees H (eval H (track P h)).2.2.table
'AspisRR.VisitTrace.track_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
@aligned_lift : ∀ {Tape O R : Type} (H : Bytes → State) (origin : Origin) (P : Program Bytes State O)
  (k : O → Trace Tape R) (before : List (Bytes × State)),
  Aligned H (before ++ (eval H P).1) (k (eval H P).2) → Aligned H before (seq (lift origin P) k)
'AspisRR.VisitTrace.aligned_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
@aligned_seq : ∀ {Tape O R : Type} (H : Bytes → State) (P : Trace Tape O) (k : O → Trace Tape R)
  (before : List (Bytes × State)),
  Aligned H before P → Aligned H (before ++ (eval H (erase P)).1) (k (eval H (erase P)).2) → Aligned H before (seq P k)
'AspisRR.VisitTrace.aligned_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@aligned_invoke : ∀ {Tape O : Type} (H : Bytes → State) (n c : ℕ)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (t : Fin n) (x : Public) (h : History),
      TableAgrees H h.table →
        ∀ (k : Reply → History → Trace Tape O),
          (∀ (reply : Reply) (hh : History), TableAgrees H hh.table → Aligned H hh.log (k reply hh)) →
            Aligned H h.log (invoke (code t) x h k)
'AspisRR.VisitTrace.aligned_invoke' depends on axioms: [propext, Classical.choice, Quot.sound]
@aligned_game : ∀ {Tape : Type} (H : Bytes → State) (n c : ℕ) (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History),
      TableAgrees H h.table → Aligned H h.log (game sample code nc pc adv j xs hs q h)
'AspisRR.VisitTrace.aligned_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@aligned_experiment : ∀ {Tape : Type} (H : Bytes → State) (D : LiteralByteProtocol.Decoder) (d : Decision)
  (P : Trace Tape Outcome) (before : List (Bytes × State)), Aligned H before P → Aligned H before (experiment D d P)
'AspisRR.VisitTrace.aligned_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
@invocation_decomposition : ∀ {Tape O : Type} (H : Bytes → State) (P : Trace Tape O) (before : List (Bytes × State)),
  Aligned H before P → ∀ v ∈ (run H P).2.2.2, before ++ (run H P).1 = v.history.log ++ v.call.log ++ v.after
'AspisRR.VisitTrace.invocation_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_visit_complete : ∀ {Tape : Type} (H : Bytes → State) (n c : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ChronologicalProviderFixed n c code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision),
      have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
      ∀ v ∈ (run H P).2.2.2,
        (run H P).1 = v.history.log ++ v.call.log ++ v.after ∧ (v.history.log ++ v.call.log).Sublist (run H P).1
'AspisRR.VisitTrace.operational_visit_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26VisitSupport.lean

SHA256 `48a24998286cead51f35bc4759d5b9ef2469781300b626051d3540d7f0482104`; successful attempt `RR26-visitsupport-1`.

```lean
  1 import AspisRR26JointSupport
  2
  3 set_option autoImplicit false
  4 noncomputable section
  5 namespace AspisRR.VisitTrace
  6 open FS AspisV8PairedCommitment
  7 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  8 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  9 open AspisRR.Repaired AspisRR.Operational
 10 open AspisR1 OraclePortStoredExperimentC4
 11 variable {Tape O R : Type}
 12 attribute [local instance] Classical.propDecidable
 13
 14 /-- Execution invariant used only in this proof. It is derived below from
 15 JointLaw on the actual tree, not exported as a new simulator contract. -/
 16 def Supported (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape) :
 17     Trace Tape O → Prop
 18   | .done _ => True
 19   | .ask _ a next => Supported H S (next (H a))
 20   | .visit x h r next => (∃ weight, (r,weight) ∈ S x h ∧ 0 < weight) ∧ Supported H S next
 21
 22 theorem supported_lift (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
 23     (origin : Origin) (P : Program Bytes State O) (k : O → Trace Tape R)
 24     (tail : Supported H S (k (eval H P).2)) :
 25     Supported H S (seq (lift origin P) k) := by
 26   induction P with
 27   | done o => exact tail
 28   | ask a next ih => exact ih (H a) tail
 29
 30 theorem supported_seq (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
 31     (P : Trace Tape O) (k : O → Trace Tape R) (head : Supported H S P)
 32     (tail : Supported H S (k (eval H (erase P)).2)) :
 33     Supported H S (seq P k) := by
 34   induction P with
 35   | done o => exact tail
 36   | ask origin a next ih => exact ih (H a) head tail
 37   | visit x h r next ih => exact ⟨head.1,ih head.2 tail⟩
 38
 39 theorem supported_invoke (H : Bytes → State) (n : Nat)
 40     (S : AspisRR.Repaired.Simulator Tape)
 41     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 42     (law : ConditionalTableLawFixed S n code) (t : Fin n) (x : Public) (h : History)
 43     (agree : TableAgrees H h.table) (k : Reply → History → Trace Tape O)
 44     (tail : ∀ reply hh, TableAgrees H hh.table → Supported H S (k reply hh)) :
 45     Supported H S (invoke (code t) x h k) := by
 46   unfold invoke
 47   apply supported_lift
 48   have good := track_agrees H (code t x h) h agree
 49   rw [track_eval] at good ⊢
 50   exact ⟨joint_eval_supported H n S code law t x h agree,tail _ _ good⟩
 51
 52 theorem supported_game (H : Bytes → State) (n : Nat)
 53     (sample : Nat → Fin n → Program Bytes State Public)
 54     (S : AspisRR.Repaired.Simulator Tape)
 55     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
 56     (law : ConditionalTableLawFixed S n code)
 57     (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
 58     (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
 59     Supported H S (game sample code nc pc adv j xs hs q h) := by
 60   induction adv generalizing j xs hs q h with
 61   | output f => trivial
 62   | hash a k ih =>
 63       exact ih (H a) j xs hs (q+1)
 64         ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩
 65         (agrees_put H h.table agree a)
 66   | prove x w k ih =>
 67       by_cases rel : LiteralProtocol.relation x w
 68       · rw [game, if_pos rel]
 69         apply supported_invoke H n S code law (pc j) x h agree
 70         intro reply hh good
 71         exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
 72       · rw [game, if_neg rel]
 73         exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
 74   | prove_h i k ih =>
 75       unfold game
 76       apply supported_lift
 77       have good := track_agrees H (sample i (nc j)) h agree
 78       rw [track_eval] at good ⊢
 79       apply supported_invoke H n S code law (pc j) _ _ good
 80       intro reply hh good'
 81       exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good'
 82
 83 theorem supported_experiment (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
 84     (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Trace Tape Outcome)
 85     (head : Supported H S P) : Supported H S (experiment D d P) := by
 86   apply supported_seq H S P _ head
 87   apply supported_lift
 88   trivial
 89
 90 theorem supported_member (H : Bytes → State) (S : AspisRR.Repaired.Simulator Tape)
 91     (P : Trace Tape O) (supported : Supported H S P)
 92     (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
 93     ∃ weight, (v.call,weight) ∈ S v.publicInput v.history ∧ 0 < weight := by
 94   induction P with
 95   | done o => cases member
 96   | ask origin a next ih => exact ih (H a) supported member
 97   | visit x h r next ih =>
 98       rcases List.mem_cons.mp member with eq | member
 99       · subst v; exact supported.1
100       · exact ih supported.2 member
101
102 /-- Positive joint support is derived for every actual visit, with no
103 support callback, no record-only replacement and no union over the calls. -/
104 theorem operational_visit_support (H : Bytes → State) (n : Nat)
105     (sample : Nat → Fin n → Program Bytes State Public)
106     (S : AspisRR.Repaired.Simulator Tape)
107     (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
108     (law : ConditionalTableLawFixed S n code)
109     (nc pc : Nat → Fin n) (adv : Adversary)
110     (D : LiteralByteProtocol.Decoder) (d : Decision) :
111     let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
112     ∀ v ∈ (run H P).2.2.2,
113       ∃ weight, (v.call,weight) ∈ S v.publicInput v.history ∧ 0 < weight := by
114   dsimp only
115   intro v member
116   apply supported_member H S _ _ v member
117   apply supported_experiment
118   exact supported_game H n sample S code law nc pc adv 0 [] [] 0
119     ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)
120
121 #check @supported_lift
122 #print axioms supported_lift
123 #check @supported_seq
124 #print axioms supported_seq
125 #check @supported_invoke
126 #print axioms supported_invoke
127 #check @supported_game
128 #print axioms supported_game
129 #check @supported_experiment
130 #print axioms supported_experiment
131 #check @supported_member
132 #print axioms supported_member
133 #check @operational_visit_support
134 #print axioms operational_visit_support
135 end AspisRR.VisitTrace
136 end
```

Full final checks and axioms:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26VisitSupport.lean:68:18: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR26VisitSupport.lean:72:18: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
@supported_lift : ∀ {Tape O R : Type} (H : Bytes → State) (S : Repaired.Simulator Tape) (origin : Origin)
  (P : Program Bytes State O) (k : O → Trace Tape R),
  Supported H S (k (eval H P).2) → Supported H S (seq (lift origin P) k)
'AspisRR.VisitTrace.supported_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
@supported_seq : ∀ {Tape O R : Type} (H : Bytes → State) (S : Repaired.Simulator Tape) (P : Trace Tape O)
  (k : O → Trace Tape R), Supported H S P → Supported H S (k (eval H (erase P)).2) → Supported H S (seq P k)
'AspisRR.VisitTrace.supported_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@supported_invoke : ∀ {Tape O : Type} (H : Bytes → State) (n : ℕ) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ConditionalTableLawFixed S n code →
    ∀ (t : Fin n) (x : Public) (h : History),
      TableAgrees H h.table →
        ∀ (k : Reply → History → Trace Tape O),
          (∀ (reply : Reply) (hh : History), TableAgrees H hh.table → Supported H S (k reply hh)) →
            Supported H S (invoke (code t) x h k)
'AspisRR.VisitTrace.supported_invoke' depends on axioms: [propext, Classical.choice, Quot.sound]
@supported_game : ∀ {Tape : Type} (H : Bytes → State) (n : ℕ) (sample : ℕ → Fin n → Program Bytes State Public)
  (S : Repaired.Simulator Tape) (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ConditionalTableLawFixed S n code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History),
      TableAgrees H h.table → Supported H S (game sample code nc pc adv j xs hs q h)
'AspisRR.VisitTrace.supported_game' depends on axioms: [propext, Classical.choice, Quot.sound]
@supported_experiment : ∀ {Tape : Type} (H : Bytes → State) (S : Repaired.Simulator Tape)
  (D : LiteralByteProtocol.Decoder) (d : Decision) (P : Trace Tape Outcome),
  Supported H S P → Supported H S (experiment D d P)
'AspisRR.VisitTrace.supported_experiment' depends on axioms: [propext, Classical.choice, Quot.sound]
@supported_member : ∀ {Tape O : Type} (H : Bytes → State) (S : Repaired.Simulator Tape) (P : Trace Tape O),
  Supported H S P → ∀ v ∈ (run H P).2.2.2, ∃ weight, (v.call, weight) ∈ S v.publicInput v.history ∧ 0 < weight
'AspisRR.VisitTrace.supported_member' depends on axioms: [propext, Classical.choice, Quot.sound]
@operational_visit_support : ∀ {Tape : Type} (H : Bytes → State) (n : ℕ)
  (sample : ℕ → Fin n → Program Bytes State Public) (S : Repaired.Simulator Tape)
  (code : Fin n → Public → History → Program Bytes State (JointCall Tape)),
  ConditionalTableLawFixed S n code →
    ∀ (nc pc : ℕ → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision),
      have P := experiment D d (game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] });
      ∀ v ∈ (run H P).2.2.2, ∃ weight, (v.call, weight) ∈ S v.publicInput v.history ∧ 0 < weight
'AspisRR.VisitTrace.operational_visit_support' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR26VisitTrace.lean

SHA256 `ae15207aa391b72bbd7397267c8eb7798ec26df2fc2e5a4ccf534266e6269460`; successful attempt `RR26-trace-2`.

```lean
  1 import AspisRR25OperationalOrigins
  2 import AspisRR23Execution
  3
  4 /-! Analysis-only call-completion events and four causal query origins.
  5 Events execute no oracle query. Their suffix is the complete later trace,
  6 including sampler, rejected/cached simulator and verifier work. -/
  7 set_option autoImplicit false
  8 noncomputable section
  9 namespace AspisRR.VisitTrace
 10 open AspisV8PairedCommitment
 11 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 12 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 13 open AspisRR.Repaired
 14
 15 inductive Origin where
 16   | adversary | sampler | simulator | verifier
 17   deriving DecidableEq
 18
 19 structure Invocation (Tape : Type) where
 20   publicInput : Public
 21   history : History
 22   call : JointCall Tape
 23   after : List (Bytes × State)
 24
 25 /-- All fields are execution data, with no support or security certificates. -/
 26 inductive Trace (Tape O : Type) where
 27   | done (o : O)
 28   | ask (origin : Origin) (a : Bytes) (next : State → Trace Tape O)
 29   | visit (x : Public) (h : History) (r : JointCall Tape) (next : Trace Tape O)
 30
 31 variable {Tape O R : Type}
 32
 33 def erase : Trace Tape O → Program Bytes State O
 34   | .done o => .done o
 35   | .ask _ a next => .ask a (fun v => erase (next v))
 36   | .visit _ _ _ next => erase next
 37
 38 def seq : Trace Tape O → (O → Trace Tape R) → Trace Tape R
 39   | .done o, k => k o
 40   | .ask origin a next, k => .ask origin a (fun v => seq (next v) k)
 41   | .visit x h r next, k => .visit x h r (seq next k)
 42
 43 def lift (origin : Origin) : Program Bytes State O → Trace Tape O
 44   | .done o => .done o
 45   | .ask a next => .ask origin a (fun v => lift origin (next v))
 46
 47 /-- Interpreter log, public outcome, origins, then chronological invocations.
 48 A completed call is recorded even when its reply is bottom. -/
 49 def run (H : Bytes → State) : Trace Tape O →
 50     List (Bytes × State) × O × List Origin × List (Invocation Tape)
 51   | .done o => ([],o,[],[])
 52   | .ask origin a next =>
 53       let r := run H (next (H a))
 54       ((a,H a)::r.1,r.2.1,origin::r.2.2.1,r.2.2.2)
 55   | .visit x h call next =>
 56       let r := run H next
 57       (r.1,r.2.1,r.2.2.1,⟨x,h,call,r.1⟩::r.2.2.2)
 58
 59 theorem erase_lift (origin : Origin) (P : Program Bytes State O) :
 60     erase (lift (Tape := Tape) origin P) = P := by
 61   induction P with
 62   | done o => rfl
 63   | ask a next ih => simp only [lift, erase]; congr 1; funext v; exact ih v
 64
 65 theorem erase_seq (P : Trace Tape O) (k : O → Trace Tape R) :
 66     erase (seq P k) = bind (erase P) (fun o => erase (k o)) := by
 67   induction P with
 68   | done o => rfl
 69   | ask origin a next ih =>
 70       simp only [seq, erase, AspisV8R19.OracleProgramOps.bind]
 71       congr 1; funext v; exact ih v
 72   | visit x h r next ih => exact ih
 73
 74 theorem run_projection (H : Bytes → State) (P : Trace Tape O) :
 75     ((run H P).1,(run H P).2.1) = eval H (erase P) := by
 76   induction P with
 77   | done o => rfl
 78   | ask origin a next ih =>
 79       exact congrArg (fun r : List (Bytes × State) × O => ((a,H a)::r.1,r.2)) (ih (H a))
 80   | visit x h r next ih => exact ih
 81
 82 theorem origins_length (H : Bytes → State) (P : Trace Tape O) :
 83     (run H P).2.2.1.length = (run H P).1.length := by
 84   induction P with
 85   | done o => rfl
 86   | ask origin a next ih => simp only [run, List.length_cons, ih]
 87   | visit x h r next ih => exact ih
 88
 89 /-- An invocation's after field is an ACTUAL suffix of this execution.
 90 This does not yet identify the preceding segment with the call record log. -/
 91 theorem invocation_suffix (H : Bytes → State) (P : Trace Tape O)
 92     (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
 93     ∃ before, (run H P).1 = before ++ v.after := by
 94   induction P with
 95   | done o => cases member
 96   | ask origin a next ih =>
 97       obtain ⟨before,eq⟩ := ih (H a) member
 98       exact ⟨(a,H a)::before,congrArg (List.cons (a,H a)) eq⟩
 99   | visit x h r next ih =>
100       rcases List.mem_cons.mp member with eq | member
101       · subst v; exact ⟨[],rfl⟩
102       · exact ih member
103
104 /-- Forget events and choose any one origin as the paid branch. -/
105 def mark (choose : Origin → Bool) : Trace Tape O → AspisRR.MarkedMass.Marked Bytes State O
106   | .done o => .done o
107   | .ask origin a next => .ask (choose origin) a (fun v => mark choose (next v))
108   | .visit _ _ _ next => mark choose next
109
110 theorem erase_mark (choose : Origin → Bool) (P : Trace Tape O) :
111     AspisRR.MarkedMass.erase (mark choose P) = erase P := by
112   induction P with
113   | done o => rfl
114   | ask origin a next ih =>
115       simp only [mark, AspisRR.MarkedMass.erase, erase]
116       congr 1; funext v; exact ih v
117   | visit x h r next ih => exact ih
118
119 theorem mark_lift (choose : Origin → Bool) (origin : Origin)
120     (P : Program Bytes State O) :
121     mark choose (lift (Tape := Tape) origin P) =
122       AspisRR.OperationalOrigins.lift (choose origin) P := by
123   induction P with
124   | done o => rfl
125   | ask a next ih =>
126       simp only [mark, lift, AspisRR.OperationalOrigins.lift]
127       congr 1; funext v; exact ih v
128
129 theorem mark_seq (choose : Origin → Bool) (P : Trace Tape O) (k : O → Trace Tape R) :
130     mark choose (seq P k) =
131       AspisRR.OperationalOrigins.seq (mark choose P) (fun o => mark choose (k o)) := by
132   induction P with
133   | done o => rfl
134   | ask origin a next ih =>
135       simp only [seq, mark, AspisRR.OperationalOrigins.seq]
136       congr 1; funext v; exact ih v
137   | visit x h r next ih => exact ih
138
139 #check @erase_lift
140 #print axioms erase_lift
141 #check @erase_seq
142 #print axioms erase_seq
143 #check @run_projection
144 #print axioms run_projection
145 #check @origins_length
146 #print axioms origins_length
147 #check @invocation_suffix
148 #print axioms invocation_suffix
149 #check @erase_mark
150 #print axioms erase_mark
151 #check @mark_lift
152 #print axioms mark_lift
153 #check @mark_seq
154 #print axioms mark_seq
155 end AspisRR.VisitTrace
156 end
```

Full final checks and axioms:

```text
@erase_lift : ∀ {Tape O : Type} (origin : Origin) (P : Program Bytes State O), erase (lift origin P) = P
'AspisRR.VisitTrace.erase_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
@erase_seq : ∀ {Tape O R : Type} (P : Trace Tape O) (k : O → Trace Tape R),
  erase (seq P k) = AspisV8R19.OracleProgramOps.bind (erase P) fun o => erase (k o)
'AspisRR.VisitTrace.erase_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@run_projection : ∀ {Tape O : Type} (H : Bytes → State) (P : Trace Tape O),
  ((run H P).1, (run H P).2.1) = eval H (erase P)
'AspisRR.VisitTrace.run_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
@origins_length : ∀ {Tape O : Type} (H : Bytes → State) (P : Trace Tape O), (run H P).2.2.1.length = (run H P).1.length
'AspisRR.VisitTrace.origins_length' depends on axioms: [propext, Classical.choice, Quot.sound]
@invocation_suffix : ∀ {Tape O : Type} (H : Bytes → State) (P : Trace Tape O),
  ∀ v ∈ (run H P).2.2.2, ∃ before, (run H P).1 = before ++ v.after
'AspisRR.VisitTrace.invocation_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
@erase_mark : ∀ {Tape O : Type} (choose : Origin → Bool) (P : Trace Tape O), MarkedMass.erase (mark choose P) = erase P
'AspisRR.VisitTrace.erase_mark' depends on axioms: [propext, Classical.choice, Quot.sound]
@mark_lift : ∀ {Tape O : Type} (choose : Origin → Bool) (origin : Origin) (P : Program Bytes State O),
  mark choose (lift origin P) = OperationalOrigins.lift (choose origin) P
'AspisRR.VisitTrace.mark_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
@mark_seq : ∀ {Tape O R : Type} (choose : Origin → Bool) (P : Trace Tape O) (k : O → Trace Tape R),
  mark choose (seq P k) = OperationalOrigins.seq (mark choose P) fun o => mark choose (k o)
'AspisRR.VisitTrace.mark_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
```
