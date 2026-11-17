# Round 29 — exact statements and focused evidence

Status: target not yet established. All new results are mathematical model/interpreter facts. No emitted refinement or RR_honest endpoint is claimed.

## AspisRR29SamplerBounds

File: `docs/research/future-version/lean/refine/AspisRR29SamplerBounds.lean`; SHA256 `4703c95f2a644c014877aa22eaed0ecc0fb278942c93a6d81b08837b16b80a11`; clean attempt `RR29-sampler-6`.

Full source, with file line numbers (includes every full theorem statement and proof):

```lean
  1  import AspisRowStarts
  2  import QueryScanModelFailure
  3
  4  /-! The selected independent-answer estimate supplied by the existing model
  5  bounds. Selection may depend on the answer; algebraic parameters are fixed
  6  before that answer. This is not yet an attachment of an arbitrary Prove_h
  7  Program or of its final-adaptive transcript to these four bad sets. -/
  8  set_option autoImplicit false
  9  noncomputable section
 10  namespace AspisRR.SamplerBounds
 11  open FS AspisR1 AspisR1.ConcreteBinding
 12  open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
 13  open AspisPool.AlgorithmicCircleDecoderV7 Polynomial
 14  variable {A E : Type} [Fintype A] [Field E] [Fintype E] [DecidableEq E]
 15    [Algebra (ZMod AspisCircleGroupOrder.P) E]
 16  attribute [local instance] Classical.propDecidable
 17
 18  /-- One of the four existing opening bad sets, selected after the answer.
 19  There is no extra selected-event probability hypothesis. -/
 20  def openingEvent (input : A ≃ Fin (2^256))
 21      (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
 22      (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
 23      (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
 24      (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
 25      (w : Fin 1024 → E) (p0 p1 : E[X]) (a : A) : Fin 4 → Prop
 26    | 0 => OpeningSamplerBound.gammaSample input outputNZ a ∈ gammaBad W F Y
 27    | 1 => OpeningSamplerBound.sample input output a ∈ kappaBad W F F0 Y c0 gamma
 28    | 2 => OpeningSamplerBound.sample input output a ∈ firstBad W gamma w p0
 29    | 3 => OpeningSamplerBound.sample input output a ∈ secondBad W V gamma alpha0 w p1
 30
 31  private theorem four_cover (e : Fin 4 → Prop) (i : Fin 4) :
 32      e i → e 0 ∨ e 1 ∨ e 2 ∨ e 3 := by
 33    intro h
 34    fin_cases i
 35    · exact Or.inl h
 36    · exact Or.inr (Or.inl h)
 37    · exact Or.inr (Or.inr (Or.inl h))
 38    · exact Or.inr (Or.inr (Or.inr h))
 39
 40  /-- Arbitrary answer-dependent selection costs at most the SUM of the four
 41  existing opening estimates. No independence between these four tests is used. -/
 42  theorem selected_opening_mass (input : A ≃ Fin (2^256))
 43      (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
 44      (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
 45      (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
 46      (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
 47      (w : Fin 1024 → E) (p0 p1 : E[X])
 48      (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
 49      (select : A → Fin 4) :
 50      mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
 51        c0 gamma alpha0 w p0 p1 a (select a))) ≤ OpeningSamplerBound.openingCap := by
 52    let ev := openingEvent input output outputNZ W F F0 Y V c0 gamma alpha0 w p0 p1
 53    have pointwise (a : A) : indicator (ev a (select a)) ≤
 54        indicator (ev a 0) + indicator (ev a 1) + indicator (ev a 2) + indicator (ev a 3) := by
 55      have inclusion := four_cover (ev a) (select a)
 56      have hi := (indicator_mono inclusion).trans
 57        ((indicator_or_le _ _).trans (add_le_add (le_refl _) ((indicator_or_le _ _).trans
 58          (add_le_add (le_refl _) (indicator_or_le _ _)))))
 59      linarith
 60    have union := mean_mono pointwise
 61    rw [mean_add, mean_add, mean_add] at union
 62    have hg := OpeningSamplerBound.gamma_mass_le input outputNZ W F Y
 63    have hk := OpeningSamplerBound.kappa_mass_le input output W F F0 Y c0 gamma
 64    have hf := OpeningSamplerBound.first_mass_le input output W gamma w p0 degree0
 65    have hs := OpeningSamplerBound.second_mass_le input output W V gamma alpha0 w p1 degree1
 66    change mean (fun a => indicator (ev a (select a))) ≤ _
 67    change mean (fun a => indicator (ev a 0)) ≤ _ at hg
 68    change mean (fun a => indicator (ev a 1)) ≤ _ at hk
 69    change mean (fun a => indicator (ev a 2)) ≤ _ at hf
 70    change mean (fun a => indicator (ev a 3)) ≤ _ at hs
 71    unfold OpeningSamplerBound.openingCap
 72    linarith
 73
 74  /-- The opening allowance is already one of the EXISTING row-start caps. -/
 75  theorem opening_le_capMax : OpeningSamplerBound.openingCap ≤ AspisPerStep.RowStarts.capMax := by
 76    unfold AspisPerStep.RowStarts.capMax
 77    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
 78
 79  /-- Sum of the existing opening and exhaustion allowances. The exhaustion
 80  term is not misidentified with a decoded-start probability. -/
 81  theorem opening_scan_allowance :
 82      OpeningSamplerBound.openingCap + QueryScanModelFailure.failureProbability (2^18) <
 83        1 / (2:ℚ)^199 + 1 / (2:ℚ)^454 :=
 84    add_lt_add_of_lt_of_le OpeningSamplerBound.openingCap_lt_two_neg_199
 85      QueryScanModelFailure.exhaustion_bound
 86
 87  attribute [local irreducible] OpeningSamplerBound.openingCap
 88    QueryScanModelFailure.failureProbability openingEvent
 89
 90  /-- The selected opening event with the model's separate scan allowance.
 91  This retains the distinction between an answer-event mean and the scan's
 92  finite-word failure probability. -/
 93  theorem selected_opening_with_scan (input : A ≃ Fin (2^256))
 94      (output : Fin (AspisCircleGroupOrder.P^8) ≃ E)
 95      (outputNZ : Fin (AspisCircleGroupOrder.P^8-1) ≃ {x : E // x ≠ 0})
 96      (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E)
 97      (Y : Fin 6 → Fin 29 → E) (V : FinalWord E) (c0 gamma alpha0 : E)
 98      (w : Fin 1024 → E) (p0 p1 : E[X])
 99      (degree0 : p0.natDegree ≤ 6) (degree1 : p1.natDegree ≤ 6)
100      (select : A → Fin 4) :
101      mean (fun a => indicator (openingEvent input output outputNZ W F F0 Y V
102        c0 gamma alpha0 w p0 p1 a (select a))) +
103          QueryScanModelFailure.failureProbability (2^18) <
104        1 / (2:ℚ)^199 + 1 / (2:ℚ)^454 :=
105    lt_of_le_of_lt (add_le_add (selected_opening_mass input output outputNZ W F F0 Y V
106      c0 gamma alpha0 w p0 p1 degree0 degree1 select)
107        (le_refl (QueryScanModelFailure.failureProbability (2^18)))) opening_scan_allowance
108
109  #check @selected_opening_mass
110  #print axioms selected_opening_mass
111  #check opening_le_capMax
112  #print axioms opening_le_capMax
113  #check opening_scan_allowance
114  #print axioms opening_scan_allowance
115  #check @selected_opening_with_scan
116  #print axioms selected_opening_with_scan
117  end AspisRR.SamplerBounds
118  end
```

Verbatim final #check / #print axioms output:

```text
@selected_opening_mass : ∀ {A E : Type} [inst : Fintype A] [inst_1 : Field E] [inst_2 : Fintype E]
  [inst_3 : DecidableEq E] [inst_4 : Algebra (ZMod AspisCircleGroupOrder.P) E] (input : A ≃ Fin (2 ^ 256))
  (output : Fin (AspisCircleGroupOrder.P ^ 8) ≃ E) (outputNZ : Fin (AspisCircleGroupOrder.P ^ 8 - 1) ≃ { x // x ≠ 0 })
  (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E) (Y : Fin 6 → Fin 29 → E) (V : FinalWord E)
  (c0 gamma alpha0 : E) (w : Fin 1024 → E) (p0 p1 : E[X]),
  p0.natDegree ≤ 6 →
    p1.natDegree ≤ 6 →
      ∀ (select : A → Fin 4),
        (mean fun a => indicator (openingEvent input output outputNZ W F F0 Y V c0 gamma alpha0 w p0 p1 a (select a))) ≤
          OpeningSamplerBound.openingCap
'AspisRR.SamplerBounds.selected_opening_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.SamplerBounds.opening_le_capMax : OpeningSamplerBound.openingCap ≤ AspisPerStep.RowStarts.capMax
'AspisRR.SamplerBounds.opening_le_capMax' depends on axioms: [propext, Classical.choice, Quot.sound]
AspisRR.SamplerBounds.opening_scan_allowance :
  OpeningSamplerBound.openingCap + QueryScanModelFailure.failureProbability (2 ^ 18) < 1 / 2 ^ 199 + 1 / 2 ^ 454
'AspisRR.SamplerBounds.opening_scan_allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
@selected_opening_with_scan : ∀ {A E : Type} [inst : Fintype A] [inst_1 : Field E] [inst_2 : Fintype E]
  [inst_3 : DecidableEq E] [inst_4 : Algebra (ZMod AspisCircleGroupOrder.P) E] (input : A ≃ Fin (2 ^ 256))
  (output : Fin (AspisCircleGroupOrder.P ^ 8) ≃ E) (outputNZ : Fin (AspisCircleGroupOrder.P ^ 8 - 1) ≃ { x // x ≠ 0 })
  (W : Fin 29 → InitialWord E) (F : Fin 6 → Functional E) (F0 : Functional E) (Y : Fin 6 → Fin 29 → E) (V : FinalWord E)
  (c0 gamma alpha0 : E) (w : Fin 1024 → E) (p0 p1 : E[X]),
  p0.natDegree ≤ 6 →
    p1.natDegree ≤ 6 →
      ∀ (select : A → Fin 4),
        (mean fun a => indicator (openingEvent input output outputNZ W F F0 Y V c0 gamma alpha0 w p0 p1 a (select a))) +
            QueryScanModelFailure.failureProbability (2 ^ 18) <
          1 / 2 ^ 199 + 1 / 2 ^ 454
'AspisRR.SamplerBounds.selected_opening_with_scan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## AspisRR29VerifierLocalization

File: `docs/research/future-version/lean/refine/AspisRR29VerifierLocalization.lean`; SHA256 `fa927348135e74f6215c740c8bb82e716cedca6322947f810154db7ae959571d`; clean attempt `RR29-verifier-4`.

Full source, with file line numbers (includes every full theorem statement and proof):

```lean
  1  import AspisRR28VerifierPrefixMass
  2
  3  /-! Exact full-block localisation, retaining the terminal oracle decision.
  4  The subsequent split preserves the row-start completion suffix. Neither split
  5  asserts that an arbitrary terminal decision has no additional starts. -/
  6  set_option autoImplicit false
  7  noncomputable section
  8  namespace AspisRR.VisitTrace
  9  open FS FS2 R0C.V3 AspisV8PairedCommitment
 10  open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
 11  open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
 12  open AspisRR.Repaired AspisR1 OraclePortStoredExperimentC4
 13  variable {Tape Seed O R X M C Y : Type}
 14  attribute [local instance] Classical.propDecidable
 15
 16  /-- No loss of bfollow's later completion reads at the row boundary. -/
 17  theorem hits_append_exact (dec : Dec X M C Bytes State Y)
 18      (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 19      (t : Table Bytes State) (pre after : List (Bytes × State)) :
 20      hitsChain3 dec bad t (pre ++ after) ↔
 21        PrefixHit dec bad t pre after ∨ hitsChain3 dec bad (advance t pre) after := by
 22    induction pre generalizing t with
 23    | nil => simp only [List.nil_append, PrefixHit, advance, List.foldl_nil, false_or]
 24    | cons av rest ih =>
 25        rcases av with ⟨a,v⟩
 26        simp only [List.cons_append, hitsChain3, PrefixHit, advance, List.foldl_cons]
 27        change (AspisRR.MarkedMass.Start dec bad t a ((a,v)::(rest ++ after)) ∨ _) ↔ _
 28        rw [ih]
 29        tauto
 30
 31  /-- A differently marked lifted prefix cannot acquire verifier origin from
 32  its suffix; all its reads still advance the chronological table. -/
 33  theorem originHit_other_lift_seq (origin actual : Origin) (different : actual ≠ origin)
 34      (dec : Dec X M C Bytes State Y)
 35      (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 36      (H : Bytes → State) (P : Program Bytes State O) (k : O → Trace Tape R)
 37      (t : Table Bytes State) (after : List (Bytes × State)) :
 38      OriginHit origin dec bad H (seq (lift actual P) k) t after ↔
 39        OriginHit origin dec bad H (k (eval H P).2) (advance t (eval H P).1) after := by
 40    rw [originHit_seq, originHit_lift]
 41    simp only [different, false_and, false_or, erase_lift]
 42
 43  /-- Derived syntactically for the actual game, with arbitrary sample/code,
 44  including arbitrary sampler prefixes and rejected simulator calls. -/
 45  theorem game_no_verifier_start
 46      (dec : Dec X M C Bytes State Y)
 47      (bad : Prefix X M C → M → Table Bytes State → C → Prop)
 48      (sample : Nat → Seed → Program Bytes State Public)
 49      (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 50      (nc pc : Nat → Seed) (adv : Adversary) (H : Bytes → State)
 51      (j : Nat) (xs hs : List Public) (q : Nat) (h : History)
 52      (t : Table Bytes State) (after : List (Bytes × State)) :
 53      ¬ OriginHit .verifier dec bad H (game sample code nc pc adv j xs hs q h) t after := by
 54    induction adv generalizing j xs hs q h t after with
 55    | output f => exact not_false
 56    | hash a k ih =>
 57        simp only [game, OriginHit, mark, erase, eval, List.cons_append,
 58          AspisRR.MarkedMass.Hit, choose, reduceCtorEq, decide_false, Bool.false_eq_true,
 59          false_and, false_or]
 60        exact ih (H a) _ _ _ _ _ _ _
 61    | prove x w k ih =>
 62        by_cases rel : LiteralProtocol.relation x w
 63        · simp only [game, if_pos rel, invoke]
 64          rw [originHit_other_lift_seq .verifier .simulator (by decide)]
 65          exact ih _ _ _ _ _ _ _ _
 66        · simp only [game, if_neg rel]
 67          exact ih _ _ _ _ _ _ _ _
 68    | prove_h i k ih =>
 69        simp only [game]
 70        rw [originHit_other_lift_seq .verifier .sampler (by decide)]
 71        simp only [invoke]
 72        rw [originHit_other_lift_seq .verifier .simulator (by decide)]
 73        exact ih _ _ _ _ _ _ _ _
 74
 75  /-- The exact residual in final_classifier_mass_semantic localises to the
 76  WHOLE verifier block at its ACTUAL incoming table. No collision/freshness or
 77  query budget is needed for this equality, and no table is reset. -/
 78  theorem final_verifier_block
 79      (sample : Nat → Seed → Program Bytes State Public)
 80      (code : Seed → Public → History → Program Bytes State (JointCall Tape))
 81      (nc pc : Nat → Seed) (adv : Adversary)
 82      (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
 83      let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
 84      let E := experiment D d G
 85      FinalOriginHit .verifier whole (snapshot H E) ↔
 86        hitsChain3 AspisRows40.FinalStarts.decFinal
 87          (FinalClassifier whole (snapshot H E).output)
 88          (advance emptyTable (eval H (erase G)).1)
 89          (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 := by
 90    intro G E
 91    change LoggedHit .verifier _ _ (run H E).2.2.1 emptyTable (run H E).1 ↔ _
 92    rw [loggedHit_eq]
 93    change OriginHit .verifier _ _ H (seq G _) emptyTable [] ↔ _
 94    rw [originHit_seq]
 95    have absent := game_no_verifier_start AspisRows40.FinalStarts.decFinal
 96      (FinalClassifier whole (snapshot H E).output) sample code nc pc adv H
 97      0 [] [] 0 ⟨emptyTable,[],[]⟩ emptyTable
 98      ((eval H (erase (seq (lift (Tape := Tape) .verifier (AspisR33.HitMass.verifier D d
 99        (eval H (erase G)).2.forgery)) (fun ok => .done ((eval H (erase G)).2,ok))))).1 ++ [])
100    rw [or_iff_right absent, originHit_seq, originHit_lift]
101    simp only [OriginHit, mark, AspisRR.MarkedMass.Hit, true_and, or_false,
102      erase, eval, List.append_nil]
103    have exactHit := hits_append_exact AspisRows40.FinalStarts.decFinal
104      (FinalClassifier whole (snapshot H E).output)
105      (advance emptyTable (eval H (erase G)).1)
106      (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1 []
107    simpa only [List.append_nil, hitsChain3, or_false] using exactHit.symm
108
109  /-- Exact decomposition of the full verifier residual into row starts with
110  ALL terminal completion reads, and starts IN the terminal decision itself.
111  The pure row event bounded in Round 28 is not substituted for either arm. -/
112  theorem final_verifier_rows_terminal
113      (sample : Nat → Seed → Program Bytes State Public)
114      (code : Seed → Public → History → Program Bytes State (JointCall Tape))
115      (nc pc : Nat → Seed) (adv : Adversary)
116      (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State) :
117      let G := game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
118      let E := experiment D d G
119      let input := (eval H (erase G)).2.forgery
120      let rows := eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
121        ⟨input.statement,[]⟩)
122      let after := (eval H (d input.stored (LiteralTranscript.erasePrefix rows.2)
123        (LiteralTranscript.erase (input.proof 40)))).1
124      let t := advance emptyTable (eval H (erase G)).1
125      let cls := FinalClassifier whole (snapshot H E).output
126      FinalOriginHit .verifier whole (snapshot H E) ↔
127        PrefixHit AspisRows40.FinalStarts.decFinal cls t rows.1 after ∨
128          hitsChain3 AspisRows40.FinalStarts.decFinal cls (advance t rows.1) after := by
129    intro G E input rows after t cls
130    have block : FinalOriginHit .verifier whole (snapshot H E) ↔
131        hitsChain3 AspisRows40.FinalStarts.decFinal cls t
132          (eval H (AspisR33.HitMass.verifier D d input)).1 :=
133      final_verifier_block sample code nc pc adv D d whole H
134    apply block.trans
135    change hitsChain3 AspisRows40.FinalStarts.decFinal cls t
136      (eval H (AspisR33.HitMass.verifier D d input)).1 ↔ _
137    simp only [AspisR33.HitMass.verifier, AspisR33.Decision.verifier, eval_bind]
138    exact hits_append_exact AspisRows40.FinalStarts.decFinal cls t rows.1 after
139
140  #check @hits_append_exact
141  #print axioms hits_append_exact
142  #check @originHit_other_lift_seq
143  #print axioms originHit_other_lift_seq
144  #check @game_no_verifier_start
145  #print axioms game_no_verifier_start
146  #check @final_verifier_block
147  #print axioms final_verifier_block
148  #check @final_verifier_rows_terminal
149  #print axioms final_verifier_rows_terminal
150  end AspisRR.VisitTrace
151  end
```

Verbatim final #check / #print axioms output:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR29VerifierLocalization.lean:63:25: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR29VerifierLocalization.lean:66:25: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRR29VerifierLocalization.lean:135:2: warning: Unused tactic linter: `change
  hitsChain3 AspisRows40.FinalStarts.decFinal cls t (eval H (AspisR33.HitMass.verifier D d input)).1 ↔
    _` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
@hits_append_exact : ∀ {X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (t : Table Bytes State) (pre after : List (Bytes × State)),
  hitsChain3 dec bad t (pre ++ after) ↔ PrefixHit dec bad t pre after ∨ hitsChain3 dec bad (advance t pre) after
'AspisRR.VisitTrace.hits_append_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
@originHit_other_lift_seq : ∀ {Tape O R X M C Y : Type} (origin actual : Origin),
  actual ≠ origin →
    ∀ (dec : Dec X M C Bytes State Y) (bad : Prefix X M C → M → Table Bytes State → C → Prop) (H : Bytes → State)
      (P : Program Bytes State O) (k : O → Trace Tape R) (t : Table Bytes State) (after : List (Bytes × State)),
      OriginHit origin dec bad H (seq (lift actual P) k) t after ↔
        OriginHit origin dec bad H (k (eval H P).2) (advance t (eval H P).1) after
'AspisRR.VisitTrace.originHit_other_lift_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
@game_no_verifier_start : ∀ {Tape Seed X M C Y : Type} (dec : Dec X M C Bytes State Y)
  (bad : Prefix X M C → M → Table Bytes State → C → Prop) (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (H : Bytes → State) (j : ℕ) (xs hs : List Public) (q : ℕ) (h : History) (t : Table Bytes State)
  (after : List (Bytes × State)), ¬OriginHit Origin.verifier dec bad H (game sample code nc pc adv j xs hs q h) t after
'AspisRR.VisitTrace.game_no_verifier_start' depends on axioms: [propext, Classical.choice, Quot.sound]
@final_verifier_block : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State),
  have G := game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] };
  have E := experiment D d G;
  FinalOriginHit Origin.verifier whole (snapshot H E) ↔
    hitsChain3 AspisRows40.FinalStarts.decFinal (FinalClassifier whole (snapshot H E).output)
      (advance emptyTable (eval H (erase G)).1) (eval H (AspisR33.HitMass.verifier D d (eval H (erase G)).2.forgery)).1
'AspisRR.VisitTrace.final_verifier_block' depends on axioms: [propext, Classical.choice, Quot.sound]
@final_verifier_rows_terminal : ∀ {Tape Seed : Type} (sample : ℕ → Seed → Program Bytes State Public)
  (code : Seed → Public → History → Program Bytes State (JointCall Tape)) (nc pc : ℕ → Seed) (adv : Adversary)
  (D : LiteralByteProtocol.Decoder) (d : Decision) (whole : FinalWhole) (H : Bytes → State),
  have G := game sample code nc pc adv 0 [] [] 0 { table := emptyTable, log := [], replies := [] };
  have E := experiment D d G;
  have input := (eval H (erase G)).2.forgery;
  have rows :=
    eval H
      (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0 { statement := input.statement, rounds := [] });
  have after :=
    (eval H (d input.stored (LiteralTranscript.erasePrefix rows.2) (LiteralTranscript.erase (input.proof 40)))).1;
  have t := advance emptyTable (eval H (erase G)).1;
  have cls := FinalClassifier whole (snapshot H E).output;
  FinalOriginHit Origin.verifier whole (snapshot H E) ↔
    PrefixHit AspisRows40.FinalStarts.decFinal cls t rows.1 after ∨
      hitsChain3 AspisRows40.FinalStarts.decFinal cls (advance t rows.1) after
'AspisRR.VisitTrace.final_verifier_rows_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]
```
