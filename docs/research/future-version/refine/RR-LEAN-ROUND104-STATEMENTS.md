# Round 104 full statements and proofs

These are interpreter/model results only. Obligation 9 remains OPEN.

## AspisRR104IndexedPrefixLaw.lean

```lean
   1 import AspisRR103PriorKernel
   2 import AspisRR103EarliestAttachment
   3 
   4 /-! Deterministic query-position stopping. `stopAt` executes no answer at
   5 its selected index. The residual program includes the ask at that index.
   6 `IndexedPrefixDisintegration` states an exact interpreter identity, without
   7 assuming normalized weights or a new independence contract. It is a proof
   8 obligation, not an axiom and not a hypothesis of a coverage theorem. -/
   9 set_option autoImplicit false
  10 noncomputable section
  11 namespace AspisRR.Round104
  12 open FS FS2 AspisV8PairedCommitment
  13 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  14 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  15 open AspisV8R19.OracleResampling
  16 
  17 /-- All fields are data. The right branch contains the actual pre-answer
  18 cache and the unexecuted residual program, including the current ask.
  19 The left branch is a run that terminated before the selected index. -/
  20 def stopAt {O : Type} : Nat → Program Bytes State O → Table Bytes State →
  21     Program Bytes State (Sum O (Table Bytes State × Program Bytes State O))
  22   | _, .done o, _ => .done (.inl o)
  23   | 0, p@(.ask _ _), t => .done (.inr (t,p))
  24   | i+1, .ask a next, t => .ask a (fun v => stopAt i (next v) (put t a v))
  25 
  26 /-- Exact stopped-prefix law required before lifting a fixed-prefix scanner
  27 bound to a random index. Both sides use the same lazy interpreter, and the
  28 prefix's mass is retained on the right. In particular this is not a
  29 post-selection conditional-independence assertion. -/
  30 def IndexedPrefixDisintegration : Prop :=
  31   ∀ (O : Type) (i : Nat) (p : Program Bytes State O)
  32     (t : Table Bytes State) (score : View Bytes State O → ℚ),
  33     lazyMean p t score =
  34       lazyMean (stopAt i p t) t (fun r =>
  35         match r.2 with
  36         | .inl o => score (r.1,o)
  37         | .inr (u,q) => lazyMean q u (fun s => score (r.1 ++ s.1,s.2)))
  38 
  39 /-- Deterministic-index disintegration is derived from interpreter recursion;
  40 it requires no additional law premise beyond the existing experiment. -/
  41 theorem indexedPrefixDisintegration : IndexedPrefixDisintegration := by
  42   intro O i
  43   induction i with
  44   | zero =>
  45       intro p t score
  46       cases p <;> simp only [stopAt,lazyMean,List.nil_append]
  47   | succ i ih =>
  48       intro p t score
  49       cases p with
  50       | done o => rfl
  51       | ask a next =>
  52           cases hit : t a with
  53           | none =>
  54               simp only [lazyMean,hit,stopAt]
  55               apply mean_congr
  56               intro v
  57               rw [ih (next v) (put t a v) (fun s => score ((a,v)::s.1,s.2))]
  58               apply AspisRR.Round102.lazyMean_eval_congr
  59               intro H
  60               cases (eval (complete (put t a v) H) (stopAt i (next v) (put t a v))).2 <;> rfl
  61           | some v =>
  62               simp only [lazyMean,hit,stopAt]
  63               rw [ih (next v) t (fun s => score ((a,v)::s.1,s.2))]
  64               have unchanged : put t a v = t := by
  65                 funext b
  66                 by_cases same : b = a
  67                 · subst b; simp [put,hit]
  68                 · simp [put,same]
  69               rw [unchanged]
  70               apply AspisRR.Round102.lazyMean_eval_congr
  71               intro H
  72               cases (eval (complete t H) (stopAt i (next v) t)).2 <;> rfl
  73 
  74 #print axioms indexedPrefixDisintegration
  75 #print axioms stopAt
  76 #print axioms IndexedPrefixDisintegration
  77 end AspisRR.Round104
  78 end
```

## AspisRR104TracePrefixLaw.lean

```lean
   1 import AspisRR104IndexedPrefixLaw
   2 
   3 /-! Exact chronological observation on the same query tree. Completion
   4 records retain their actual suffixes. No selector, acceptance restriction,
   5 or coverage conclusion is included in this interpreter identity. -/
   6 set_option autoImplicit false
   7 noncomputable section
   8 namespace AspisRR.Round104
   9 open FS FS2 AspisV8PairedCommitment
  10 open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
  11 open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
  12 open AspisV8R19.OracleResampling AspisRR.VisitTrace
  13 open PVSim.Round23 PVSim.Round23.Provenance
  14 
  15 abbrev Observation (O : Type) := List (Bytes × State) × O ×
  16   List VisitTrace.Origin × List (Invocation SRun)
  17 
  18 /-- Emit the whole chronological observation as a pure result on precisely
  19 the original query tree. In particular, `after` is computed from the suffix,
  20 not exposed early as a completed-call prefix datum. -/
  21 def materialize {O : Type} : Trace SRun O → Program Bytes State (Observation O)
  22   | .done o => .done ([],o,[],[])
  23   | .ask origin a next => .ask a (fun v =>
  24       bind (materialize (next v)) (fun z =>
  25         .done ((a,v)::z.1,z.2.1,origin::z.2.2.1,z.2.2.2)))
  26   | .visit x h call next => bind (materialize next) (fun z =>
  27       .done (z.1,z.2.1,z.2.2.1,⟨x,h,call,z.1⟩::z.2.2.2))
  28 
  29 /-- Exact full observation and exact query log; all origins, refused work,
  30 cache hits, and private call data are retained. -/
  31 theorem materialize_eval {O : Type} (H : Bytes → State) (T : Trace SRun O) :
  32     eval H (materialize T) = ((run H T).1,run H T) := by
  33   induction T with
  34   | done o => rfl
  35   | ask origin a next ih =>
  36       simp only [materialize,eval,eval_bind,ih,List.append_nil,run]
  37   | visit x h call next ih =>
  38       simp only [materialize,eval_bind,ih,eval,List.append_nil,run]
  39 
  40 /-- Deterministic-index disintegration for the actual chronological trace,
  41 with an arbitrary score on the complete observation. This equality is an
  42 interpreter theorem, not a new conditional-law premise. The score is not
  43 restricted to a terminal public projection. -/
  44 theorem trace_indexed_law {O : Type} (i : Nat) (T : Trace SRun O)
  45     (t : Table Bytes State) (score : Observation O → ℚ) :
  46     lazyMean (materialize T) t (fun r => score r.2) =
  47       lazyMean (stopAt i (materialize T) t) t (fun r =>
  48         match r.2 with
  49         | .inl o => score o
  50         | .inr (u,q) => lazyMean q u (fun s => score s.2)) := by
  51   rw [indexedPrefixDisintegration (Observation O) i (materialize T) t (fun r => score r.2)]
  52   apply Round102.lazyMean_eval_congr
  53   intro H
  54   cases (eval (complete t H) (stopAt i (materialize T) t)).2 with
  55   | inl o => rfl
  56   | inr pair =>
  57       rcases pair with ⟨u,q⟩
  58       rfl
  59 
  60 #print axioms materialize_eval
  61 #print axioms trace_indexed_law
  62 end AspisRR.Round104
  63 end
```

