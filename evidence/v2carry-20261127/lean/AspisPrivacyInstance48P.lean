import ComposeInstance44P
/- Certificate P lexical pivot port of lean/AspisPrivacyInstance48.lean (sha256 049966bd10b85278): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Instance pass 48: averaged hit/preAny bounds in the factor mixture. See the section comment. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyInstance48P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

local infix:25 " ≃ₑ " => _root_.Equiv


/-! ### Averaged hit and preAny bounds (replacement of the per-environment bounds of compose_factor_mixture44)

compose_factor_mixture44 asks hitBound and preAnyBound FOR EVERY pc.  A fixed observer that asks the
precommit address of one configuration pc* (operands: statement digest, variant, and the private nonce of
pc*; none of them in the published decoder log) hits it with mass 1 over the tape at that pc*, so
a per-pc bound below 1 is unsatisfiable whenever Q2 >= 1 and a coin-only address is read.  The
privacy statement averages over pc; the bound must be on the average.  This file proves the mixture with
the averaged hypotheses (strictly weaker premises, same conclusion). -/

theorem average_add48 {X : Type} [Fintype X] (f g : X → ℚ) :
    average (fun x => f x + g x) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]

theorem average_neg48 {X : Type} [Fintype X] (f : X → ℚ) :
    average (fun x => - f x) = - average f := by
  simp [average, Finset.sum_neg_distrib, neg_div]

theorem average_abs48 {PC : Type} [Fintype PC] [Nonempty PC] (a b e : PC → ℚ)
    (h : ∀ pc, |a pc - b pc| ≤ e pc) : |average a - average b| ≤ average e := by
  rw [← average_sub31]
  apply abs_le.mpr
  constructor
  · have := average_mono31 (fun pc => - e pc) (fun pc => a pc - b pc) (fun pc => (abs_le.mp (h pc)).1)
    rw [average_neg48] at this
    exact this
  · exact average_mono31 (fun pc => a pc - b pc) e (fun pc => (abs_le.mp (h pc)).2)

theorem perpc_hit_unsat48 {X : Type} [Fintype X] [Nonempty X] (hit : X → Prop) (h : ∀ u, hit u)
    (b : ℚ) (hb : b < 1) : ¬ mass (uniform : X → ℚ) hit ≤ b := by
  intro hle
  have h1 : mass (uniform : X → ℚ) hit = 1 := by
    unfold mass uniform
    simp only [h, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  linarith

/-- compose_bound44 with the four bounds left as rational parameters. -/
theorem compose_bound48 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (aliasE collision : X → Prop) (badI : Y → Prop)
    (preAny hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (kill30 (fun x => aliasE x ∨ collision x) f)
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) → (real x ↔ observe (f x)))
    (eps baseline pa cc pm hm : ℚ)
    (aliasBound : mass w aliasE ≤ pa)
    (collisionBound : mass w collision ≤ cc)
    (preAnyBound : mass w preAny ≤ pm)
    (hitBound : mass w hit ≤ hm)
    (approxUp : mass v (fun y => observe (g y) ∧ ¬badI y) ≤ baseline + K*eps)
    (approxLo : baseline ≤ mass v (fun y => observe (g y) ∧ ¬badI y) + mass v badI + K*eps) :
    |mass w real - baseline| ≤ pa + pm + hm + K*eps + cc := by
  obtain ⟨good, pre⟩ := killed_law44 w v f g (fun x => aliasE x ∨ collision x) badI observe law
  have up : mass w real ≤ mass w (fun x => observe (f x) ∧ ¬(aliasE x ∨ collision x)) +
      mass w (fun x => aliasE x ∨ collision x) + mass w (fun x => preAny x ∨ hit x) := by
    refine le_trans (mass_mono w hw (f := fun x => ((observe (f x) ∧ ¬(aliasE x ∨ collision x)) ∨
      (aliasE x ∨ collision x)) ∨ (preAny x ∨ hit x)) ?_) (mass_union3_44 w hw _ _ _)
    intro x hx
    by_cases hb : aliasE x ∨ collision x
    · exact Or.inl (Or.inr hb)
    · by_cases hh : preAny x ∨ hit x
      · exact Or.inr hh
      · exact Or.inl (Or.inl ⟨(off x (by tauto)).mp hx, hb⟩)
  have lo : mass w (fun x => observe (f x) ∧ ¬(aliasE x ∨ collision x)) ≤
      mass w real + mass w (fun x => preAny x ∨ hit x) := by
    refine le_trans (mass_mono w hw (f := fun x => real x ∨ (preAny x ∨ hit x)) ?_) (mass_union w hw _ _)
    intro x hx
    by_cases hh : preAny x ∨ hit x
    · exact Or.inr hh
    · exact Or.inl ((off x (by tauto)).mpr hx.1)
  have hb1 := mass_union w hw aliasE collision
  have hb2 := mass_union w hw preAny hit
  rw [abs_le]
  constructor <;> linarith

/-- The mixture over environment inputs with AVERAGED preAny and hit bounds. -/
theorem compose_mixture48 {PC X O : Type} [Fintype PC] [Nonempty PC] [Fintype X] [Fintype O]
    (Y : PC → Type) [∀ pc, Fintype (Y pc)]
    (w : X → ℚ) (v : ∀ pc, Y pc → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ pc y, 0 ≤ v pc y)
    (f : PC → X → O) (g : ∀ pc, Y pc → O) (aliasE collision : PC → X → Prop)
    (badI : ∀ pc, Y pc → Prop) (preAny hit real : PC → X → Prop) (observe : PC → O → Prop)
    (law : ∀ pc, SameLaw w (kill30 (fun x => aliasE pc x ∨ collision pc x) (f pc))
      (v pc) (fun y => if badI pc y then none else some (g pc y)))
    (off : ∀ pc x, ¬((aliasE pc x ∨ collision pc x) ∨ (preAny pc x ∨ hit pc x)) →
      (real pc x ↔ observe pc (f pc x)))
    (P M Q1 Q2 N V : Nat) (eps : ℚ) (baseline : PC → ℚ)
    (aliasBound : ∀ pc, mass w (aliasE pc) ≤ (P:ℚ)/M)
    (collisionBound : ∀ pc, mass w (collision pc) ≤ Coll30)
    (preAnyBound : average (fun pc => mass w (preAny pc)) ≤ (Q1:ℚ)*N/M)
    (hitBound : average (fun pc => mass w (hit pc)) ≤ (Q2:ℚ)*N*V/M)
    (approxUp : ∀ pc, mass (v pc) (fun y => observe pc (g pc y) ∧ ¬badI pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc, baseline pc ≤ mass (v pc) (fun y => observe pc (g pc y) ∧ ¬badI pc y) +
      mass (v pc) (badI pc) + K*eps) :
    |mass (mixW39 (PC := PC) w) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps + Coll30 := by
  rw [mass_mix39]
  have each : ∀ pc, |mass w (real pc) - baseline pc| ≤
      (((P:ℚ)/M + K*eps + Coll30) + (mass w (preAny pc) + mass w (hit pc))) := by
    intro pc
    have := compose_bound48 w (v pc) hw (hv pc) (f pc) (g pc) (aliasE pc) (collision pc) (badI pc)
      (preAny pc) (hit pc) (real pc) (observe pc) (law pc) (off pc) eps (baseline pc)
      ((P:ℚ)/M) Coll30 (mass w (preAny pc)) (mass w (hit pc))
      (aliasBound pc) (collisionBound pc) le_rfl le_rfl (approxUp pc) (approxLo pc)
    linarith
  have h1 := average_abs48 (fun pc => mass w (real pc)) baseline _ each
  rw [average_add48, average_const, average_add48] at h1
  linarith

theorem compose_factor_mixture48 {PC C D Pi : Type} [Fintype PC] [Nonempty PC] [Fintype Pi]
    (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (weights evaluation : PC → Nat → Bool) (publish : PVSim.Causal.Publication → Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (ff : FactorFieldsPerPC39 inputs store weights evaluation publish sigma)
    (real preAny hit : PC → (Fin 28423216 → State) → Prop) (observe : PC → Observation31 Pi → Prop)
    (off : ∀ pc u, ¬(collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u ∨
        (preAny pc u ∨ hit pc u)) →
      (real pc u ↔ observe pc (srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u)))
    (P M Q1 Q2 N V : Nat) (eps : ℚ) (baseline : PC → ℚ)
    (preAnyBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (preAny pc)) ≤ (Q1:ℚ)*N/M)
    (hitBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (hit pc)) ≤ (Q2:ℚ)*N*V/M)
    (approxUp : ∀ pc, mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => observe pc (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
        () CallLawPivot.K 0 t)) ∧ ¬ BadT38 (inputs pc) (store pc) (sigma pc) t) ≤ baseline pc + CallLawPivot.K*eps)
    (approxLo : ∀ pc, baseline pc ≤ mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => observe pc (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
        () CallLawPivot.K 0 t)) ∧ ¬ BadT38 (inputs pc) (store pc) (sigma pc) t) +
      mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
        (BadT38 (inputs pc) (store pc) (sigma pc)) + CallLawPivot.K*eps) :
    |mass (uniform : PC × (Fin 28423216 → State) → ℚ) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 := by
  have hu : ∀ x : Fin 28423216 → State, 0 ≤ (uniform : (Fin 28423216 → State) → ℚ) x := fun _ => by
    unfold uniform; positivity
  have hv : ∀ pc (y : Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)),
      0 ≤ (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ) y := fun _ _ => by
    unfold uniform; positivity
  rw [← mixW_uniform39 (PC := PC) (X := Fin 28423216 → State)]
  exact compose_mixture48 (fun pc => Fin CallLawPivot.K → Slice38 (inputs pc) (store pc))
    uniform (fun pc => uniform) hu hv
    (fun pc => srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc))
    (fun pc y => modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish) () CallLawPivot.K 0 y))
    (fun _ _ => False)
    (fun pc => collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc))
    (fun pc y => BadT38 (inputs pc) (store pc) (sigma pc) y)
    preAny hit real observe
    (fun pc => law_of_factor39 inputs store weights evaluation publish sigma ff pc)
    (fun pc u h => off pc u (fun h' => h (by
      rcases h' with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h')))
    P M Q1 Q2 N V eps baseline
    (fun pc => by
      have : mass (uniform : (Fin 28423216 → State) → ℚ) (fun _ => False) = 0 := by simp [mass]
      rw [this]; positivity)
    (fun pc => call_collision_bound30 _ _ _ _)
    preAnyBound hitBound approxUp approxLo



/-! ### The assembled conditional statement at the real call

Every field the composition lane supplies is used: the factor law per environment input
(factor_fields39 through PerPCPremises39 = public check, precheck, C2 width and the named allocation
exclusion), the one-sided killed-law approximation (approx_model44) and the collision/alias terms.
What stays a premise is listed as hypotheses; nothing is added silently.  The hit and preAny bounds are
AVERAGED (see above), over pc, jointly with the tape. -/

theorem privacy_final48 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {PC C D Pi : Type} [Fintype PC] [Nonempty PC] [Fintype Pi]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (publish : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (weights evaluation : PC → Nat → Bool)
    (pp : PerPCPremises39 inputs weights evaluation)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ pc c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc) c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc) c))
    (balanced : ∀ pc p q, Nat.card {t // joint42 pivot g base words layout tower (inputs pc) (store pc) t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower (inputs pc) (store pc) t = some q})
    (eps : ℚ)
    (valid : ∀ pc, CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc))
      (W42 pivot g rep ext pre index variant queryPoint foldPoint (inputs pc) (store pc)))
    (bound : ∀ pc, StopBound43 (inputs pc) (store pc) (sigma pc) eps 0 8)
    (hmatch : ∀ pc (t : Fin 8 → Slice38 (inputs pc) (store pc)), ¬ BadT38 (inputs pc) (store pc) (sigma pc) t →
      call31 (attemptF38 (inputs pc) (store pc) (sigma pc) publish ()) retry31 8 0 t =
      call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre (inputs pc) (store pc) (sigma pc) publish dflt j) retry31 8 0 t)
    (real preAny hit : PC → (Fin 28423216 → State) → Prop) (observe : Observation31 Pi → Prop)
    (off : ∀ pc u, ¬(collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u ∨
        (preAny pc u ∨ hit pc u)) →
      (real pc u ↔ observe (srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u)))
    (P M Q1 Q2 N V : Nat)
    (preAnyBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (preAny pc)) ≤ (Q1:ℚ)*N/M)
    (hitBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (hit pc)) ≤ (Q2:ℚ)*N*V/M) :
    |mass (uniform : PC × (Fin 28423216 → State) → ℚ) (fun z => real z.1 z.2) -
      average (fun pc => mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc)) id
        (joint42 pivot g base words layout tower (inputs pc) (store pc))
        (publish42 g base words rep ext (inputs pc) (store pc) (sigma pc) publish dflt)
        (env42 (inputs pc) (store pc) (sigma pc) j) (gates42 (inputs pc) (store pc)) ())
        retry31 8 0) (fun z => observe (modelOutput31 z)))| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 := by
  have ff := factor_fields39 inputs store weights evaluation publish sigma pp
  refine compose_factor_mixture48 inputs store weights evaluation publish sigma ff real preAny hit
    (fun _ => observe) off P M Q1 Q2 N V eps _ preAnyBound hitBound ?_ ?_
  · intro pc
    exact (approx_model44 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      (inputs pc) (store pc) (sigma pc) publish dflt aTyped (degree pc) (balanced pc) eps (valid pc) (bound pc)
      (hmatch pc) observe).1
  · intro pc
    exact (approx_model44 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      (inputs pc) (store pc) (sigma pc) publish dflt aTyped (degree pc) (balanced pc) eps (valid pc) (bound pc)
      (hmatch pc) observe).2

/-- privacy_final48 with `hmatch` DISCHARGED by call_match_offBad43 (off BadT38 the global role run exists and the
call-level match holds).  The call-level hypothesis hmatch is replaced by the premises of that theorem, which are
the composition lane's own retained items: `installed` (the call is instance23), PubDet42 (the publication
readback; NOT built in the composition lane), terminalShape, w26, addLaw, geometry, chart and baseLimb.  The
public check, precheck and C2 width come from `pp`. -/
theorem privacy_final48b {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {PC Pi : Type} [Fintype PC] [Nonempty PC] [Fintype Pi]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : PC → Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain : Nat → F × F) (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (inputs : PC → CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : PC → Store)
    (installed : ∀ pc, inputs pc = instance23 pivot g base layout words tower rep ext pre index variant terminal
      (data pc) publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation)
    (publish : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (weights evaluation : PC → Nat → Bool)
    (pp : PerPCPremises39 inputs weights evaluation)
    (det : ∀ pc, PubDet42 g base words rep ext (inputs pc) (store pc) (sigma pc))
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (geometry : ∀ pc (t : Fin 8 → Slice38 (inputs pc) (store pc))
      (G : Glob38 (inputs pc) (store pc) (sigma pc) (rhoT38 (inputs pc) (store pc) t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 (inputs pc) (store pc) (cut38 (store pc)) (replay38 (inputs pc) (store pc) G.g) (sigma pc))
        (attemptInput27 (sourceHash35 (inputs pc) (store pc) (cut38 (store pc)) (replay38 (inputs pc) (store pc) G.g) (sigma pc)) (inputs pc) r.index usedStore)
        (attemptData7 (backbone21 (inputs pc)).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ pc (t : Fin 8 → Slice38 (inputs pc) (store pc))
      (G : Glob38 (inputs pc) (store pc) (sigma pc) (rhoT38 (inputs pc) (store pc) t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 (inputs pc) (store pc) (cut38 (store pc)) (replay38 (inputs pc) (store pc) G.g) (sigma pc))
        (attemptInput27 (sourceHash35 (inputs pc) (store pc) (cut38 (store pc)) (replay38 (inputs pc) (store pc) G.g) (sigma pc)) (inputs pc) r.index usedStore)
        (attemptData7 (backbone21 (inputs pc)).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ pc c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc) c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc) c))
    (balanced : ∀ pc p q, Nat.card {t // joint42 pivot g base words layout tower (inputs pc) (store pc) t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower (inputs pc) (store pc) t = some q})
    (eps : ℚ)
    (valid : ∀ pc, CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc))
      (W42 pivot g rep ext pre index variant queryPoint foldPoint (inputs pc) (store pc)))
    (bound : ∀ pc, StopBound43 (inputs pc) (store pc) (sigma pc) eps 0 8)
    (real preAny hit : PC → (Fin 28423216 → State) → Prop) (observe : Observation31 Pi → Prop)
    (off : ∀ pc u, ¬(collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u ∨
        (preAny pc u ∨ hit pc u)) →
      (real pc u ↔ observe (srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u)))
    (P M Q1 Q2 N V : Nat)
    (preAnyBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (preAny pc)) ≤ (Q1:ℚ)*N/M)
    (hitBound : average (fun pc => mass (uniform : (Fin 28423216 → State) → ℚ) (hit pc)) ≤ (Q2:ℚ)*N*V/M) :
    |mass (uniform : PC × (Fin 28423216 → State) → ℚ) (fun z => real z.1 z.2) -
      average (fun pc => mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint (inputs pc) (store pc)) id
        (joint42 pivot g base words layout tower (inputs pc) (store pc))
        (publish42 g base words rep ext (inputs pc) (store pc) (sigma pc) publish dflt)
        (env42 (inputs pc) (store pc) (sigma pc) j) (gates42 (inputs pc) (store pc)) ())
        retry31 8 0) (fun z => observe (modelOutput31 z)))| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 :=
  privacy_final48 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
    inputs store publish dflt sigma weights evaluation pp aTyped degree balanced eps valid bound
    (fun pc t nb => call_match_offBad43 pivot (inputs pc) (store pc) (sigma pc) g base words rep ext layout tower pre
      index variant terminal allocateWeights allocateEvaluation (data pc) publicInput history domain queryPoint
      foldPoint earlyGuard traceGuard guard4 (installed pc) publish dflt (det pc) (pp.guard pc) (pp.precheck pc)
      (pp.c2width pc) terminalShape w26 addLaw hpre (geometry pc) (chart pc) baseLimb t nb)
    real preAny hit observe off P M Q1 Q2 N V preAnyBound hitBound

end PTOP.AspisPrivacyInstance48P

#print axioms PTOP.AspisPrivacyInstance48P.average_abs48
#print axioms PTOP.AspisPrivacyInstance48P.perpc_hit_unsat48
#print axioms PTOP.AspisPrivacyInstance48P.compose_bound48
#print axioms PTOP.AspisPrivacyInstance48P.compose_mixture48
#print axioms PTOP.AspisPrivacyInstance48P.compose_factor_mixture48
#print axioms PTOP.AspisPrivacyInstance48P.privacy_final48
#print axioms PTOP.AspisPrivacyInstance48P.privacy_final48b
