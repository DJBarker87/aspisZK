import ComposeInstance43P
/- Pass 36 pivot port of lean/ComposeInstance44.lean (sha256 47f7c3294403616d): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-first pass: readback and cover (ComposeInstance44P).
NEW file; imports ComposeInstance43P only; no existing file edited.
(3) The BadT38 / Coll30 double count: compose_bound44 and compose_factor_mixture44 take a ONE-SIDED pair of
    approximation fields on the KILLED model law (approxUp / approxLo) in place of the two-sided `approx` of
    compose_bound30 / compose_factor_mixture39.  The model-side bad mass is charged on the lower side only, and the
    source-side bad mass (alias or collision, bounded by P/M + Coll30) on the upper side only; the two never add.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeInstance44P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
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

/-! ### (3) one-sided killed-law bound -/
section Bound44

theorem mass_union3_44 {X : Type} [Fintype X] (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (a b c : X → Prop) :
    mass w (fun x => (a x ∨ b x) ∨ c x) ≤ mass w a + mass w b + mass w c := by
  have h1 := mass_union w hw (fun x => a x ∨ b x) c
  have h2 := mass_union w hw a b
  linarith

theorem killed_law44 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (f : X → O) (g : Y → O) (bad : X → Prop) (badI : Y → Prop)
    (observe : O → Prop)
    (law : SameLaw w (kill30 bad f) v (fun y => if badI y then none else some (g y))) :
    mass w (fun x => observe (f x) ∧ ¬bad x) = mass v (fun y => observe (g y) ∧ ¬badI y) ∧
    mass w bad = mass v badI := by
  have law' : SameLaw w (fun x => if bad x then none else some (f x))
      v (fun y => if badI y then none else some (g y)) := law
  have goodLaw := law_event law' (fun o : Option O => o.elim False observe)
  have preLaw := law_event law' (fun o : Option O => o = none)
  have normalize {Z : Type} (a : Z → O) (b : Z → Prop) :
      (fun x => (if b x then (none : Option O) else some (a x)).elim False observe) =
        (fun x => observe (a x) ∧ ¬b x) := by
    funext x
    by_cases hb : b x <;> simp [hb]
  refine ⟨?_, ?_⟩
  · rw [normalize f bad, normalize g badI] at goodLaw
    exact goodLaw
  · simpa only [ite_eq_iff,Option.some_ne_none,not_true_eq_false,and_false,
      and_true,or_false] using preLaw

theorem compose_bound44 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (aliasE collision : X → Prop) (badI : Y → Prop)
    (preAny hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (kill30 (fun x => aliasE x ∨ collision x) f)
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬((aliasE x ∨ collision x) ∨ (preAny x ∨ hit x)) → (real x ↔ observe (f x)))
    (P M Q1 Q2 N V : Nat) (eps baseline : ℚ)
    (aliasBound : mass w aliasE ≤ (P:ℚ)/M)
    (collisionBound : mass w collision ≤ Coll30)
    (preAnyBound : mass w preAny ≤ (Q1:ℚ)*N/M)
    (hitBound : mass w hit ≤ (Q2:ℚ)*N*V/M)
    (approxUp : mass v (fun y => observe (g y) ∧ ¬badI y) ≤ baseline + K*eps)
    (approxLo : baseline ≤ mass v (fun y => observe (g y) ∧ ¬badI y) + mass v badI + K*eps) :
    |mass w real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps + Coll30 := by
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

#print axioms compose_bound44

/-- The per-environment-input mixture of compose_bound44 (compose_mixture39 with the one-sided fields). -/
theorem compose_mixture44 {PC X O : Type} [Fintype PC] [Nonempty PC] [Fintype X] [Fintype O]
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
    (preAnyBound : ∀ pc, mass w (preAny pc) ≤ (Q1:ℚ)*N/M)
    (hitBound : ∀ pc, mass w (hit pc) ≤ (Q2:ℚ)*N*V/M)
    (approxUp : ∀ pc, mass (v pc) (fun y => observe pc (g pc y) ∧ ¬badI pc y) ≤ baseline pc + K*eps)
    (approxLo : ∀ pc, baseline pc ≤ mass (v pc) (fun y => observe pc (g pc y) ∧ ¬badI pc y) +
      mass (v pc) (badI pc) + K*eps) :
    |mass (mixW39 (PC := PC) w) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps + Coll30 := by
  rw [mass_mix39]
  exact average_abs39 _ _ _ (fun pc =>
    compose_bound44 w (v pc) hw (hv pc) (f pc) (g pc) (aliasE pc) (collision pc) (badI pc)
      (preAny pc) (hit pc) (real pc) (observe pc) (law pc) (off pc) P M Q1 Q2 N V eps (baseline pc)
      (aliasBound pc) (collisionBound pc) (preAnyBound pc) (hitBound pc) (approxUp pc) (approxLo pc))

/-- compose_factor_mixture39 with the approx field replaced by the one-sided killed-law pair.  The right-hand
side is the SAME expression; the BadT38 mass of the model is charged only in approxLo and equals (by the none atom
of the killed law, factor field) the source alias/collision mass, so it is never added to the Coll30 term. -/
theorem compose_factor_mixture44 {PC C D Pi : Type} [Fintype PC] [Nonempty PC] [Fintype Pi]
    (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (weights evaluation : PC → Nat → Bool) (publish : PVSim.Causal.Publication → Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (ff : FactorFieldsPerPC39 inputs store weights evaluation publish sigma)
    (real preAny hit : PC → (Fin 28427056 → State) → Prop) (observe : PC → Observation31 Pi → Prop)
    (off : ∀ pc u, ¬(collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u ∨
        (preAny pc u ∨ hit pc u)) →
      (real pc u ↔ observe pc (srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u)))
    (P M Q1 Q2 N V : Nat) (eps : ℚ) (baseline : PC → ℚ)
    (preAnyBound : ∀ pc, mass (uniform : (Fin 28427056 → State) → ℚ) (preAny pc) ≤ (Q1:ℚ)*N/M)
    (hitBound : ∀ pc, mass (uniform : (Fin 28427056 → State) → ℚ) (hit pc) ≤ (Q2:ℚ)*N*V/M)
    (approxUp : ∀ pc, mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => observe pc (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
        () CallLawPivot.K 0 t)) ∧ ¬ BadT38 (inputs pc) (store pc) (sigma pc) t) ≤ baseline pc + CallLawPivot.K*eps)
    (approxLo : ∀ pc, baseline pc ≤ mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => observe pc (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
        () CallLawPivot.K 0 t)) ∧ ¬ BadT38 (inputs pc) (store pc) (sigma pc) t) +
      mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
        (BadT38 (inputs pc) (store pc) (sigma pc)) + CallLawPivot.K*eps) :
    |mass (uniform : PC × (Fin 28427056 → State) → ℚ) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 := by
  have hu : ∀ x : Fin 28427056 → State, 0 ≤ (uniform : (Fin 28427056 → State) → ℚ) x := fun _ => by
    unfold uniform; positivity
  have hv : ∀ pc (y : Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)),
      0 ≤ (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ) y := fun _ _ => by
    unfold uniform; positivity
  rw [← mixW_uniform39 (PC := PC) (X := Fin 28427056 → State)]
  exact compose_mixture44 (fun pc => Fin CallLawPivot.K → Slice38 (inputs pc) (store pc))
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
      have : mass (uniform : (Fin 28427056 → State) → ℚ) (fun _ => False) = 0 := by simp [mass]
      rw [this]; positivity)
    (fun pc => call_collision_bound30 _ _ _ _)
    preAnyBound hitBound approxUp approxLo

#print axioms compose_mixture44
#print axioms compose_factor_mixture44

end Bound44


section Approx44
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

/-- Generic: if two maps agree off `bad`, the killed mass of the observation of the first sits between the mass of the
observation of the second and that mass minus the bad mass. -/
theorem killed_pair44 {X O : Type} [Fintype X] (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (A A' : X → O)
    (bad : X → Prop) (off : ∀ x, ¬ bad x → A x = A' x) (E : O → Prop) (b kappa : ℚ)
    (h1 : mass w (fun x => E (A' x)) ≤ b + kappa) (h2 : b ≤ mass w (fun x => E (A' x)) + kappa) :
    mass w (fun x => E (A x) ∧ ¬ bad x) ≤ b + kappa ∧
    b ≤ mass w (fun x => E (A x) ∧ ¬ bad x) + mass w bad + kappa := by
  constructor
  · refine le_trans (mass_mono w hw ?_) h1
    intro x hx
    rw [← off x hx.2]
    exact hx.1
  · have hm : mass w (fun x => E (A' x)) ≤ mass w (fun x => E (A x) ∧ ¬ bad x) + mass w bad := by
      refine le_trans (mass_mono w hw (f := fun x => (E (A x) ∧ ¬ bad x) ∨ bad x) ?_) (mass_union w hw _ _)
      intro x hx
      by_cases hb : bad x
      · exact Or.inr hb
      · exact Or.inl ⟨by rw [off x hb]; exact hx, hb⟩
    linarith

/-- The staged call of the instance at fuel 8, index 0. -/
def instCall44 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi) (t : Fin 8 → Slice38 s store) :
    CallLawPivot.Publication (Outcome31 Pi) 8 :=
  stagedCall32 (fun (pc : Unit) j => stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt)
        ((fun j => env42 s store sigma j) j) ((fun _ => gates42 s store) j) pc
        ((fun j => arith42 s store sigma j (F := F) (n := 10)) j)
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)) () 8 0 t

/-- The one-sided fields of compose_factor_mixture44 at the instance, for ANY observation predicate, with
baseline := the public-law mass of the observation.  Premises: those of approx_model43 pivot (hmatch = the collision-free
call-level match, call_match_offBad43 pivot; the stop bound).  The BadT38 mass is NOT added to the error: it appears only
in the lower inequality, as the mass of the model-side bad event of the killed law. -/
theorem approx_model44 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
    {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
    (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (balanced : ∀ p q, Nat.card {t // joint42 pivot g base words layout tower s store t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower s store t = some q})
    (eps : ℚ)
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (bound : StopBound43 s store sigma eps 0 8)
    (hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
      call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre s store sigma publish0 dflt j) retry31 8 0 t)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤ baseline + CallLawPivot.K*eps ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  intro baseline
  have h2 := call_near_inst43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
    hpre s store sigma publish0 dflt aTyped degree balanced eps valid 8 0 bound
  have hh := h2 (fun z => observe (modelOutput31 z))
  rw [push_event] at hh
  change |mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
    (fun t => observe (modelOutput31 (instCall44 pivot g base words rep ext layout tower pre index variant terminal
      queryPoint foldPoint hpre s store sigma publish0 dflt t))) - baseline| ≤ ((8:Nat):ℚ)*eps at hh
  have hK : (CallLawPivot.K : ℚ) = ((8:Nat):ℚ) := by norm_num [CallLawPivot.K]
  have hu : ∀ x : Fin 8 → Slice38 s store, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) x := fun _ => by
    unfold uniform; positivity
  obtain ⟨h2a, h2b⟩ := abs_le.mp hh
  have := killed_pair44 (uniform : (Fin 8 → Slice38 s store) → ℚ) hu
    (fun t => modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t))
    (fun t => modelOutput31 (instCall44 pivot g base words rep ext layout tower pre index variant terminal
      queryPoint foldPoint hpre s store sigma publish0 dflt t))
    (BadT38 s store sigma) (fun t nb => congrArg modelOutput31 (hmatch t nb)) observe baseline (((8:Nat):ℚ)*eps)
    (by linarith) (by linarith)
  rw [hK]
  exact this

#print axioms killed_pair44
#print axioms approx_model44

end Approx44

/-! ### (2) the index cover: upper bound (no premise) -/
section CoverUpper44

/-- Every answer path of the program has at most L asks, and every result satisfies Q. -/
def PDP {I A O : Type} : Program I A O → Nat → (O → Prop) → Prop
  | .done o, _, Q => Q o
  | .ask _ _, 0, _ => False
  | .ask _ k, L+1, Q => ∀ v, PDP (k v) L Q

theorem PDP_mono {I A O : Type} (p : Program I A O) (Q : O → Prop) {L L' : Nat} (h : L ≤ L') :
    PDP p L Q → PDP p L' Q := by
  induction p generalizing L L' with
  | done o => intro hp; exact hp
  | ask i k ih =>
    cases L with
    | zero => intro hp; exact absurd hp (by simp [PDP])
    | succ L =>
      cases L' with
      | zero => omega
      | succ L' => intro hp v; exact ih v (by omega) (hp v)

theorem PDP_bind {I A O R : Type} (p : Program I A O) (f : O → Program I A R) {L1 L2 : Nat}
    {Q : O → Prop} {Q' : R → Prop} (hp : PDP p L1 Q) (hf : ∀ o, Q o → PDP (f o) L2 Q') :
    PDP (bind p f) (L1 + L2) Q' := by
  induction p generalizing L1 with
  | done o => exact PDP_mono _ _ (by omega) (hf o hp)
  | ask i k ih =>
    cases L1 with
    | zero => exact absurd hp (by simp [PDP])
    | succ L1 =>
      have e : L1 + 1 + L2 = (L1 + L2) + 1 := by omega
      rw [e]
      show ∀ v, PDP (bind (k v) f) (L1 + L2) Q'
      intro v
      exact ih v (hp v)

theorem PDP_ask_all_one {O : Type} (addr : Bytes) (g : List State → Program Bytes State O) (Q : O → Prop)
    (hg : ∀ v, PDP (g [v]) 0 Q) : PDP (askAll [addr] g) 1 Q := by
  intro v
  exact hg v

def CursorOK44 (c : Cursor) : Prop := 1 ≤ c.word ∧ c.word ≤ 8

theorem next_depth44 (source : Bool) (seed : State) (s : Cursor) (h1 : 1 ≤ s.word) (h8 : s.word ≤ 8) :
    PDP (nextCode source seed s) (if s.word = 8 then 1 else 0)
      (fun z => z.2.1.word = if s.word = 8 then 1 else s.word + 1) := by
  unfold nextCode
  by_cases hw : s.word = 8
  · simp only [hw, if_true]
    exact PDP_ask_all_one _ _ _ (fun v => rfl)
  · simp only [hw, if_false]
    exact rfl

theorem sample_depth44 (source : Bool) (seed : State) : ∀ (k : Nat) (s : Cursor), 1 ≤ s.word → s.word ≤ 8 →
    PDP (sampleCode source seed k s) ((k + s.word - 1) / 8) (fun r => CursorOK44 r.cursor) := by
  intro k
  induction k with
  | zero =>
    intro s h1 h8
    show CursorOK44 s
    exact ⟨h1, h8⟩
  | succ k ih =>
    intro s h1 h8
    unfold sampleCode
    have hn := next_depth44 source seed s h1 h8
    have key := PDP_bind (R := Sample) (Q' := fun r => CursorOK44 r.cursor) (nextCode source seed s)
      (fun z => if z.1 < modulus then .done ⟨some z.1, z.2.1, z.2.2⟩ else
        bind (sampleCode source seed k z.2.1) fun r => .done ⟨r.value, r.cursor, z.2.2 ++ r.trace⟩)
      (L2 := (k + (if s.word = 8 then 1 else s.word + 1) - 1) / 8) hn (by
        intro z hz
        have hz' : z.2.1.word = if s.word = 8 then 1 else s.word + 1 := hz
        by_cases hlt : z.1 < modulus
        · simp only [hlt, if_true]
          show CursorOK44 z.2.1
          unfold CursorOK44
          rw [hz']
          split_ifs <;> omega
        · simp only [hlt, if_false]
          have ih' := ih z.2.1 (by rw [hz']; split_ifs <;> omega) (by rw [hz']; split_ifs <;> omega)
          rw [hz'] at ih'
          have := PDP_bind (R := Sample) (sampleCode source seed k z.2.1)
            (fun r => (.done ⟨r.value, r.cursor, z.2.2 ++ r.trace⟩ : Program Bytes State Sample))
            (L2 := 0) (Q' := fun r => CursorOK44 r.cursor) ih' (fun r hr => hr)
          simpa using this)
    have e : (if s.word = 8 then 1 else 0) + (k + (if s.word = 8 then 1 else s.word + 1) - 1) / 8 =
        (k + 1 + s.word - 1) / 8 := by
      split_ifs <;> omega
    rw [e] at key
    exact key

theorem stream_depth44 (source : Bool) (seed : State) : ∀ (n : Nat) (s : Cursor), 1 ≤ s.word → s.word ≤ 8 →
    PDP (streamCode source seed n s) (2 * n) (fun _ => True) := by
  intro n
  induction n with
  | zero => intro s _ _; exact trivial
  | succ n ih =>
    intro s h1 h8
    unfold streamCode
    have hs := sample_depth44 source seed 16 s h1 h8
    have key := PDP_bind (R := StreamResult) (sampleCode source seed 16 s)
      (fun a => match a.value with
        | none => .done ⟨none, a.cursor, a.trace⟩
        | some v => bind (streamCode source seed n a.cursor) fun r =>
            .done ⟨r.value.map (v :: ·), r.cursor, a.trace ++ r.trace⟩)
      (L2 := 2 * n) (Q' := fun _ => True) hs (by
        intro a ha
        cases hv : a.value with
        | none => simp only [hv]; exact trivial
        | some v =>
          simp only [hv]
          have := PDP_bind (R := StreamResult) (streamCode source seed n a.cursor)
            (fun r => (.done ⟨r.value.map (v :: ·), r.cursor, a.trace ++ r.trace⟩ : Program Bytes State StreamResult))
            (L2 := 0) (Q' := fun _ => True) (ih a.cursor ha.1 ha.2) (fun _ _ => trivial)
          simpa using this)
    refine PDP_mono _ _ ?_ key
    omega

theorem mark_bound44 {O : Type} (a : Nat) (b : Block33) :
    ∀ (p : Program Bytes State O) (L j : Nat), PDP p L (fun _ => True) →
      AllRoles33 (fun r => r.1 = a ∧ r.2.1 = b ∧ j ≤ r.2.2 ∧ r.2.2 < j + L) (mark33 a b p j) := by
  intro p
  induction p with
  | done o => intro L j _; trivial
  | ask addr k ih =>
    intro L j h
    cases L with
    | zero => exact absurd h (by simp [PDP])
    | succ L =>
      exact ⟨⟨rfl, rfl, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos L)⟩, fun v => all_mono33 _ (ih v L (j+1) (h v))
        (fun r hr => ⟨hr.1, hr.2.1, by omega, by omega⟩)⟩

/-- The stream-length bound on every role of the call. -/
def P44 (r : Occurrence33) : Prop :=
  (r.2.1 = Block33.maskStream → r.2.2 < 42750) ∧ (r.2.1 = Block33.dStream → r.2.2 < 8192)

theorem mark_P44 {O : Type} (a : Nat) (b : Block33) (hm : b ≠ .maskStream) (hd : b ≠ .dStream)
    (p : Program Bytes State O) : AllRoles33 P44 (mark33 a b p 0) :=
  all_mono33 _ (mark_all33 a b p 0) (fun r h => ⟨fun e => absurd (h.2.1.symm.trans e) hm,
    fun e => absurd (h.2.1.symm.trans e) hd⟩)

set_option maxRecDepth 100000 in
theorem material_P44 (a : Nat) (enc : Encoder480) (w : Witness) (c : Context) (s : Secrets) (store : Store) :
    AllRoles33 P44 (material33 a enc w c s store) := by
  have cur : CursorOK44 initial := ⟨by simp [initial], by simp [initial]⟩
  unfold material33
  apply all_bind33 _ _ _ (mark_P44 a .maskSeed (by decide) (by decide) _)
  intro mv
  apply all_bind33 _ _ _ (all_mono33 _ (mark_bound44 a .maskStream _ (2 * 21375) 0
    (stream_depth44 false _ 21375 initial cur.1 cur.2)) (fun r h => ⟨fun _ => by have := h.2.2.2; omega,
      fun e => absurd (h.2.1.symm.trans e) (by decide)⟩))
  intro m
  cases m.value with
  | none => trivial
  | some ms =>
    apply all_bind33 _ _ _ (mark_P44 a .sourceBinding (by decide) (by decide) _)
    intro sv
    apply all_bind33 _ _ _ (mark_P44 a .dSeed (by decide) (by decide) _)
    intro dv
    apply all_bind33 _ _ _ (all_mono33 _ (mark_bound44 a .dStream _ (2 * 4096) 0
      (stream_depth44 true _ 4096 initial cur.1 cur.2)) (fun r h => ⟨fun e => absurd (h.2.1.symm.trans e) (by decide),
        fun _ => by have := h.2.2.2; omega⟩))
    intro d
    cases d.value with
    | none => trivial
    | some ds =>
      generalize saltsCode c s.saltSeed 0x71 (List.range (2^18)) = sc1
      generalize saltsCode c s.saltSeed 0xf1 (List.range (2^18)) = sc2
      apply all_bind33 _ _ _ (mark_P44 a .c1Salts (by decide) (by decide) _)
      intro c1
      apply all_bind33 _ _ _ (mark_P44 a .c2Salts (by decide) (by decide) _)
      intro c2
      trivial

theorem prelude_P44 (a : Nat) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) :
    AllRoles33 P44 (prelude33 a st w coins enc available store) := by
  unfold prelude33
  cases getSecrets coins available with
  | error os => trivial
  | ok sec =>
    apply all_bind33 _ _ _ (mark_P44 a .statement (by decide) (by decide) _)
    intro pv
    apply all_bind33 _ _ _ (mark_P44 a .precommit (by decide) (by decide) _)
    intro bv
    split
    · trivial
    · apply all_bind33 _ _ _ (material_P44 _ _ _ _ _ _)
      intro r
      trivial

theorem afterPrelude_P44 {C D : Type} (a : Nat) (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × Prelude.Result) :
    AllRoles33 P44 (afterPrelude33 a d x h helper padding enc mask a4 a5 r) := by
  unfold afterPrelude33
  apply all_bind33 _ _ _ (all_record33 _ _ (mark_P44 a .prefixTranscript (by decide) (by decide) _))
  intro q3
  apply all_bind33 _ _ _ (all_record33 _ _ (mark_P44 a .arithmetic (by decide) (by decide) _))
  intro q4
  exact mark_P44 a .opening (by decide) (by decide) _

theorem attempt_P44 {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) :
    AllRoles33 P44 (attempt33 s k store) := by
  unfold attempt33
  apply all_bind33 _ _ _ (all_record33 _ _ (prelude_P44 _ _ _ _ _ _ _))
  intro r
  apply all_bind33 _ _ _ (all_record33 _ _ (afterPrelude_P44 _ _ _ _ _ _ _ _ _ _ _))
  intro q
  trivial

theorem call_P44 {C D : Type} (s : CallInputs21 C D) (fuel k : Nat) (store : Store) :
    AllRoles33 P44 (call33 s fuel k store) := by
  induction fuel generalizing k store with
  | zero => trivial
  | succ fuel ih =>
    unfold call33
    apply all_bind33 _ _ _ (all_record33 _ _ (attempt_P44 _ _ _))
    intro r
    cases r.2.outcome with
    | refused why =>
      exact all_bind33 _ _ _ (ih (k+1) r.2.store) (fun _ => trivial)
    | terminal why => trivial
    | published pub => trivial

theorem guarded_P44 {C D : Type} (s : CallInputs21 C D) (store : Store) :
    AllRoles33 P44 (guarded33 s store) := by
  unfold guarded33
  split
  · exact call_P44 s 8 0 store
  · trivial

/-- CoverUpper43, proved with no premise: every J coordinate of the guarded call is one of the 42750 mask positions
or the 8192 D positions. -/
theorem cover_upper44 {C D : Type} (s : CallInputs21 C D) (store : Store) : CoverUpper43 s store := by
  intro r
  obtain ⟨⟨pr, hpr⟩, hnt, hj⟩ := r
  have hpr' := hpr
  rw [indexCover33, Finset.mem_insert, Finset.mem_image] at hpr'
  rcases hpr' with h0 | ⟨ro, hro, hro2⟩
  · subst h0
    have hj' : jIndex33 (Block33.statement, 0) := hj
    simp [jIndex33, site33] at hj'
  · have hP := roles_property33 _ _ (guarded_P44 s store) ro hro
    subst hro2
    obtain ⟨ra, rb, rn⟩ := ro
    simp only at hP hj ⊢
    cases rb <;> first
      | exact Or.inl ⟨rfl, hP.1 rfl⟩
      | exact Or.inr ⟨rfl, hP.2 rfl⟩
      | exact absurd hj (by
          simp only [jIndex33, site33, saltSite33, prefixSite33, openingSite33, treeSite33]
          try split_ifs <;> simp
          try simp)

#print axioms cover_upper44

end CoverUpper44

/-! ### (2) the index cover: lower bound (premise: attempt 0 enters the material) -/
section CoverLower44

/-- A reject-everywhere block: every 32-bit word is 0x7fffffff, so every candidate equals the modulus. -/
def rejB44 : State := fun i => if i.val % 4 = 3 then 127 else 255
/-- Words 0..6 reject, word 7 is zero (accepted). -/
def accB44 : State := fun i => if 28 ≤ i.val then 0 else if i.val % 4 = 3 then 127 else 255

theorem cand_rej44 (w : Nat) (hw : w < 8) : ¬ (candidate rejB44 w < modulus) := by
  interval_cases w <;> decide

theorem cand_acc_rej44 (w : Nat) (hw : w < 7) : ¬ (candidate accB44 w < modulus) := by
  interval_cases w <;> decide

theorem cand_acc_ok44 : candidate accB44 7 < modulus := by decide

theorem next_w8_44 (H : Hash) (src : Bool) (seed : State) (s : Cursor) (h : s.word = 8) :
    next H src seed s = (candidate (H (ExtraFrame.expand src seed s.counter).address) 0,
      ⟨(s.counter + 1) % 2^64, H (ExtraFrame.expand src seed s.counter).address, 1⟩,
      [ExtraFrame.expand src seed s.counter]) := by
  simp [next, h, answer]

theorem next_wn_44 (H : Hash) (src : Bool) (seed : State) (s : Cursor) (h : s.word ≠ 8) :
    next H src seed s = (candidate s.block s.word, {s with word := s.word + 1}, []) := by
  simp [next, h]

theorem sample_succ44 (H : Hash) (src : Bool) (seed : State) (k : Nat) (s : Cursor) :
    sample H src seed (k + 1) s =
      (if (next H src seed s).1 < modulus then
        ⟨some (next H src seed s).1, (next H src seed s).2.1, (next H src seed s).2.2⟩ else
        ⟨(sample H src seed k (next H src seed s).2.1).value, (sample H src seed k (next H src seed s).2.1).cursor,
          (next H src seed s).2.2 ++ (sample H src seed k (next H src seed s).2.1).trace⟩) := rfl

theorem sample_run_rej44 (H : Hash) (src : Bool) (seed : State) :
    ∀ (j w : Nat), w + j = 8 → 1 ≤ w → ∀ (k c : Nat) (B : State),
      (∀ w', w' < 8 → ¬ candidate B w' < modulus) →
      sample H src seed (k + j) ⟨c, B, w⟩ = sample H src seed k ⟨c, B, 8⟩ := by
  intro j
  induction j with
  | zero =>
    intro w hw _ k c B _
    have : w = 8 := by omega
    subst this
    rfl
  | succ j ih =>
    intro w hw h1 k c B hrej
    have e1 : next H src seed ⟨c, B, w⟩ = (candidate B w, ⟨c, B, w + 1⟩, []) :=
      next_wn_44 H src seed ⟨c, B, w⟩ (by show w ≠ 8; omega)
    have hr := hrej w (by omega)
    have e2 : k + (j + 1) = (k + j) + 1 := rfl
    rw [e2, sample_succ44 H src seed (k + j) ⟨c, B, w⟩, e1]
    simp only [hr, if_false]
    rw [ih (w + 1) (by omega) (by omega) k c B hrej]
    simp

theorem sample_run_acc44 (H : Hash) (src : Bool) (seed : State) :
    ∀ (j w : Nat), w + j = 7 → 1 ≤ w → ∀ (c : Nat),
      sample H src seed (j + 1) ⟨c, accB44, w⟩ = ⟨some (candidate accB44 7), ⟨c, accB44, 8⟩, []⟩ := by
  intro j
  induction j with
  | zero =>
    intro w hw h1 c
    have : w = 7 := by omega
    subst this
    have e1 : next H src seed ⟨c, accB44, 7⟩ = (candidate accB44 7, ⟨c, accB44, 8⟩, []) :=
      next_wn_44 H src seed ⟨c, accB44, 7⟩ (by show 7 ≠ 8; omega)
    rw [sample_succ44 H src seed 0 ⟨c, accB44, 7⟩, e1]
    simp only [cand_acc_ok44, if_true]
  | succ j ih =>
    intro w hw h1 c
    have e1 : next H src seed ⟨c, accB44, w⟩ = (candidate accB44 w, ⟨c, accB44, w + 1⟩, []) :=
      next_wn_44 H src seed ⟨c, accB44, w⟩ (by show w ≠ 8; omega)
    have hr := cand_acc_rej44 w (by omega)
    rw [sample_succ44 H src seed (j + 1) ⟨c, accB44, w⟩, e1]
    simp only [hr, if_false]
    rw [ih (w + 1) (by omega) (by omega) c]
    simp

theorem sample_pair44 (H : Hash) (src : Bool) (seed : State) (c : Nat) (B0 : State)
    (hc : c + 2 < 2^64)
    (h1 : H (ExtraFrame.expand src seed c).address = rejB44)
    (h2 : H (ExtraFrame.expand src seed (c + 1)).address = accB44) :
    sample H src seed 16 ⟨c, B0, 8⟩ = ⟨some (candidate accB44 7), ⟨c + 2, accB44, 8⟩,
      [ExtraFrame.expand src seed c, ExtraFrame.expand src seed (c + 1)]⟩ := by
  have hc1 : (c + 1) % 2^64 = c + 1 := Nat.mod_eq_of_lt (by omega)
  have hc2 : (c + 1 + 1) % 2^64 = c + 1 + 1 := Nat.mod_eq_of_lt (by omega)
  have n1 : next H src seed ⟨c, B0, 8⟩ = (candidate rejB44 0, ⟨c + 1, rejB44, 1⟩,
      [ExtraFrame.expand src seed c]) := by
    rw [next_w8_44 H src seed ⟨c, B0, 8⟩ rfl]
    simp only [h1, hc1]
  have n2 : next H src seed ⟨c + 1, rejB44, 8⟩ = (candidate accB44 0, ⟨c + 1 + 1, accB44, 1⟩,
      [ExtraFrame.expand src seed (c + 1)]) := by
    rw [next_w8_44 H src seed ⟨c + 1, rejB44, 8⟩ rfl]
    simp only [h2, hc2]
  have r1 := cand_rej44 0 (by omega)
  have r2 := cand_acc_rej44 0 (by omega)
  have run1 := sample_run_rej44 H src seed 7 1 (by omega) (by omega) 8 (c + 1) rejB44 (fun w hw => cand_rej44 w hw)
  have run2 := sample_run_acc44 H src seed 6 1 (by omega) (by omega) (c + 1 + 1)
  have e16 : (16 : Nat) = 15 + 1 := rfl
  rw [e16, sample_succ44 H src seed 15 ⟨c, B0, 8⟩, n1]
  simp only [r1, if_false]
  have e15 : (15 : Nat) = 8 + 7 := rfl
  rw [e15, run1]
  have e8 : (8 : Nat) = 7 + 1 := rfl
  rw [e8, sample_succ44 H src seed 7 ⟨c + 1, rejB44, 8⟩, n2]
  simp only [r2, if_false]
  have e7 : (7 : Nat) = 6 + 1 := rfl
  rw [e7, run2]
  simp

/-- An answer path of exactly L asks ending at output o. -/
inductive PPath {I A O : Type} : Program I A O → Nat → O → Prop
  | done (o : O) : PPath (.done o) 0 o
  | ask (i : I) (k : A → Program I A O) (v : A) {L : Nat} {o : O} : PPath (k v) L o → PPath (.ask i k) (L + 1) o

theorem ppath_eval44 {I A O : Type} (H : I → A) (p : Program I A O) :
    PPath p (eval H p).1.length (eval H p).2 := by
  induction p with
  | done o => exact PPath.done o
  | ask i k ih => exact PPath.ask i k (H i) (ih (H i))

theorem PPath_bind44 {I A O R : Type} {p : Program I A O} {f : O → Program I A R} {L1 L2 : Nat} {o : O} {o' : R}
    (h1 : PPath p L1 o) (h2 : PPath (f o) L2 o') : PPath (bind p f) (L1 + L2) o' := by
  induction h1 with
  | done o => rw [Nat.zero_add]; exact h2
  | ask i k v h ih =>
    rename_i L o0
    have e : L + 1 + L2 = (L + L2) + 1 := by omega
    rw [e]
    exact PPath.ask i _ v (ih h2)

theorem expand_addr_ne44 (src : Bool) (seed : State) (c : Nat) :
    (ExtraFrame.expand src seed c).address ≠ (ExtraFrame.expand src seed (c + 1)).address := by
  intro h
  simp only [ExtraFrame.address] at h
  have h' := List.append_cancel_left h
  have h0 := congrArg (fun l => l[0]?) h'
  simp [le] at h0
  omega

theorem sample_path44 (src : Bool) (seed : State) (c : Nat) (B0 : State) (hc : c + 2 < 2^64) :
    PPath (sampleCode src seed 16 ⟨c, B0, 8⟩) 2
      ⟨some (candidate accB44 7), ⟨c + 2, accB44, 8⟩,
        [ExtraFrame.expand src seed c, ExtraFrame.expand src seed (c + 1)]⟩ := by
  let H : Hash := fun a => if a = (ExtraFrame.expand src seed c).address then rejB44 else accB44
  have h1 : H (ExtraFrame.expand src seed c).address = rejB44 := by simp [H]
  have h2 : H (ExtraFrame.expand src seed (c + 1)).address = accB44 := by
    simp only [H, if_neg (expand_addr_ne44 src seed c).symm]
  have key := sample_pair44 H src seed c B0 hc h1 h2
  have hp := ppath_eval44 H (sampleCode src seed 16 ⟨c, B0, 8⟩)
  rw [sampleCode_eval, key] at hp
  simpa [reads] using hp

theorem stream_path44 (src : Bool) (seed : State) : ∀ (n c : Nat) (B0 : State), c + 2 * n < 2^64 →
    ∃ o : StreamResult, PPath (streamCode src seed n ⟨c, B0, 8⟩) (2 * n) o ∧ o.value.isSome = true ∧
      o.cursor.word = 8 ∧ o.cursor.counter = c + 2 * n := by
  intro n
  induction n with
  | zero =>
    intro c B0 _
    exact ⟨⟨some [], ⟨c, B0, 8⟩, []⟩, PPath.done _, rfl, rfl, rfl⟩
  | succ n ih =>
    intro c B0 hc
    obtain ⟨r, hr, hrv, hrw, hrc⟩ := ih (c + 2) accB44 (by omega)
    have hs := sample_path44 src seed c B0 (by omega)
    have inner : PPath (bind (streamCode src seed n ⟨c + 2, accB44, 8⟩) fun r' =>
        (.done ⟨r'.value.map (candidate accB44 7 :: ·), r'.cursor,
          [ExtraFrame.expand src seed c, ExtraFrame.expand src seed (c + 1)] ++ r'.trace⟩ :
          Program Bytes State StreamResult)) (2 * n + 0)
        ⟨r.value.map (candidate accB44 7 :: ·), r.cursor,
          [ExtraFrame.expand src seed c, ExtraFrame.expand src seed (c + 1)] ++ r.trace⟩ :=
      PPath_bind44 hr (PPath.done _)
    have outer := PPath_bind44 (R := StreamResult) (f := fun a => match a.value with
        | none => .done ⟨none, a.cursor, a.trace⟩
        | some v => bind (streamCode src seed n a.cursor) fun r' =>
            .done ⟨r'.value.map (v :: ·), r'.cursor, a.trace ++ r'.trace⟩) hs inner
    refine ⟨⟨r.value.map (candidate accB44 7 :: ·), r.cursor,
      [ExtraFrame.expand src seed c, ExtraFrame.expand src seed (c + 1)] ++ r.trace⟩, ?_, ?_, ?_, ?_⟩
    · have e : 2 * (n + 1) = 2 + (2 * n + 0) := by omega
      rw [e]
      exact outer
    · simpa using hrv
    · exact hrw
    · show r.cursor.counter = _
      omega

theorem PPath_mark44 {O : Type} (a : Nat) (b : Block33) {p : Program Bytes State O} {L : Nat} {o : O}
    (h : PPath p L o) : ∀ j, PPath (mark33 a b p j) L o := by
  induction h with
  | done o => intro j; exact PPath.done o
  | ask i k v h ih => intro j; exact PPath.ask _ _ v (ih (j + 1))

theorem PPath_askAll44 {O : Type} : ∀ (addrs : List Bytes) (g : List State → Program Bytes State O)
    (vs : List State) {L : Nat} {o : O}, vs.length = addrs.length → PPath (g vs) L o →
    PPath (askAll addrs g) (addrs.length + L) o := by
  intro addrs
  induction addrs with
  | nil =>
    intro g vs L o hl h
    have : vs = [] := List.length_eq_zero_iff.mp hl
    subst this
    simpa [askAll] using h
  | cons x rest ih =>
    intro g vs L o hl h
    cases vs with
    | nil => simp at hl
    | cons v vs' =>
      have hl' : vs'.length = rest.length := by simpa using hl
      have e : (x :: rest).length + L = (rest.length + L) + 1 := by simp; omega
      rw [e]
      exact PPath.ask x _ v (ih (fun ws => g (v :: ws)) vs' hl' h)

theorem mark_roles44 {O : Type} (a : Nat) (b : Block33) {p : Program Bytes State O} {L : Nat} {o : O}
    (h : PPath p L o) : ∀ (j i : Nat), i < L → (a, b, j + i) ∈ roleSet33 (mark33 a b p j) := by
  induction h with
  | done o => intro j i hi; omega
  | ask addr k v h ih =>
    intro j i hi
    show (a, b, j + i) ∈ ({(a, b, j)} ∪ ⋃ v', roleSet33 (mark33 a b (k v') (j + 1)) : Set Occurrence33)
    cases i with
    | zero => exact Or.inl rfl
    | succ i' =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨v, ?_⟩)
      have := ih (j + 1) i' (by omega)
      rw [show j + (i' + 1) = j + 1 + i' by omega]
      exact this

theorem roleSet_bind_left44 {O Z : Type} (p : Code33 O) (f : O → Code33 Z) :
    roleSet33 p ⊆ roleSet33 (bind p f) := by
  induction p with
  | done o => intro x hx; exact absurd hx (by simp [roleSet33])
  | ask ra k ih =>
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, ih v hv⟩)

theorem roleSet_bind_cont44 {O Z : Type} {p : Code33 O} {L : Nat} {o : O} (h : PPath p L o) (f : O → Code33 Z) :
    roleSet33 (f o) ⊆ roleSet33 (bind p f) := by
  induction h with
  | done o => exact subset_rfl
  | ask i k v h ih =>
    intro x hx
    exact Or.inr (Set.mem_iUnion.mpr ⟨v, ih hx⟩)

theorem roleSet_record44 {O : Type} (p : Code33 O) : roleSet33 p ⊆ roleSet33 (record33 p) := by
  induction p with
  | done o => intro x hx; exact absurd hx (by simp [roleSet33])
  | ask ra k ih =>
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, (roleSet_bind_left44 _ _) (ih v hv)⟩)

theorem lower_material44 (a : Nat) (enc : Encoder480) (w : Witness) (c : Context) (s : Secrets) (store : Store) :
    (∀ i, i < 42750 → (a, Block33.maskStream, i) ∈ roleSet33 (material33 a enc w c s store)) ∧
    (∀ i, i < 8192 → (a, Block33.dStream, i) ∈ roleSet33 (material33 a enc w c s store)) := by
  have z : State := fun _ => 0
  have seedPath : ∀ (x : Bytes) (blk : Block33), PPath (mark33 a blk (askAll [x] Program.done) 0) 1 [z] := by
    intro x blk
    exact PPath_mark44 a blk (PPath_askAll44 [x] Program.done [z] rfl (PPath.done [z])) 0
  obtain ⟨om, hmP, hmv, hmw, hmc⟩ := stream_path44 false (answerAt [z] 0) 21375 0 (fun _ => 0) (by norm_num)
  constructor
  · intro i hi
    unfold material33
    refine (roleSet_bind_cont44 (seedPath (maskFrame c s.root).address .maskSeed) _) ?_
    refine roleSet_bind_left44 _ _ ?_
    have := mark_roles44 a .maskStream hmP 0 i (by omega)
    rw [Nat.zero_add] at this
    exact this
  · intro i hi
    unfold material33
    refine (roleSet_bind_cont44 (seedPath (maskFrame c s.root).address .maskSeed) _) ?_
    refine (roleSet_bind_cont44 (PPath_mark44 a .maskStream hmP 0) _) ?_
    obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.mp hmv
    simp only [hms]
    have two : PPath (mark33 a .sourceBinding (askAll [(Prelude.sourceFrame c s.root).address, (bindingFrame c).address]
        Program.done) 0) 2 [z, z] :=
      PPath_mark44 a .sourceBinding (PPath_askAll44 [(Prelude.sourceFrame c s.root).address, (bindingFrame c).address]
        Program.done [z, z] rfl (PPath.done [z, z])) 0
    refine (roleSet_bind_cont44 two _) ?_
    refine (roleSet_bind_cont44 (seedPath (ExtraFrame.dSeed (answerAt [z, z] 1) (answerAt [z, z] 0)).address .dSeed) _) ?_
    obtain ⟨od, hdP, hdv, hdw, hdc⟩ := stream_path44 true (answerAt [z] 0) 4096 0 (fun _ => 0) (by norm_num)
    refine roleSet_bind_left44 _ _ ?_
    have := mark_roles44 a .dStream hdP 0 i (by omega)
    rw [Nat.zero_add] at this
    exact this

def zero44 : State := fun _ => 0

theorem ask_one_path44 (a : Nat) (blk : Block33) (x : Bytes) :
    PPath (mark33 a blk (askAll [x] Program.done) 0) 1 [zero44] :=
  PPath_mark44 a blk (PPath_askAll44 [x] Program.done [zero44] rfl (PPath.done [zero44])) 0

theorem lower_prelude44 (a : Nat) (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (sec : Secrets)
    (hsec : getSecrets coins available = .ok sec) (hres : ¬ ∃ old ∈ store, old.2 = sec.nonce) :
    (∀ i, i < 42750 → (a, Block33.maskStream, i) ∈ roleSet33 (prelude33 a st w coins enc available store)) ∧
    (∀ i, i < 8192 → (a, Block33.dStream, i) ∈ roleSet33 (prelude33 a st w coins enc available store)) := by
  have hr : ∀ d : State, reserve d sec.nonce store = some (store ++ [(d, sec.nonce)]) := by
    intro d
    simp [reserve, hres]
  constructor
  · intro i hi
    unfold prelude33
    rw [hsec]
    refine (roleSet_bind_cont44 (ask_one_path44 a .statement _) _) ?_
    refine (roleSet_bind_cont44 (ask_one_path44 a .precommit _) _) ?_
    simp only [answerAt, List.getElem?_cons_zero, Option.getD_some, hr]
    exact roleSet_bind_left44 _ _ ((lower_material44 _ _ _ _ _ _).1 i hi)
  · intro i hi
    unfold prelude33
    rw [hsec]
    refine (roleSet_bind_cont44 (ask_one_path44 a .statement _) _) ?_
    refine (roleSet_bind_cont44 (ask_one_path44 a .precommit _) _) ?_
    simp only [answerAt, List.getElem?_cons_zero, Option.getD_some, hr]
    exact roleSet_bind_left44 _ _ ((lower_material44 _ _ _ _ _ _).2 i hi)

theorem env_none44 (coins : Coins) (available : Fin 16 → Bool) (store : Store)
    (h : environment31 coins available store = none) :
    ∃ sec, getSecrets coins available = .ok sec ∧ ¬ ∃ old ∈ store, old.2 = sec.nonce := by
  unfold environment31 at h
  cases hg : getSecrets coins available with
  | error os => simp [hg] at h
  | ok sec =>
    refine ⟨sec, rfl, ?_⟩
    simp only [hg] at h
    by_contra hc
    simp [hc] at h

/-- The first attempt passes the entropy and reservation tests, so it enters the material (the J slice is read). -/
def EntersMaterial44 {C D : Type} (s : CallInputs21 C D) (store : Store) : Prop :=
  environment31 (s.data 0).coins (s.data 0).available store = none

theorem lower_guarded44 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (hent : EntersMaterial44 s store) :
    (∀ i, i < 42750 → (0, Block33.maskStream, i) ∈ roleSet33 (guarded33 s store)) ∧
    (∀ i, i < 8192 → (0, Block33.dStream, i) ∈ roleSet33 (guarded33 s store)) := by
  obtain ⟨sec, hsec, hres⟩ := env_none44 _ _ _ hent
  have key := lower_prelude44 0 ⟨s.publicInput, ((backbone21 s).data 0).variant⟩
    ((attemptData7 (backbone21 s).data 0 store).witness) ((attemptData7 (backbone21 s).data 0 store).coins)
    ((attemptData7 (backbone21 s).data 0 store).encoder) ((attemptData7 (backbone21 s).data 0 store).available)
    ((attemptData7 (backbone21 s).data 0 store).store) sec hsec hres
  have lift : ∀ x, x ∈ roleSet33 (prelude33 0 ⟨s.publicInput, ((backbone21 s).data 0).variant⟩
      ((attemptData7 (backbone21 s).data 0 store).witness) ((attemptData7 (backbone21 s).data 0 store).coins)
      ((attemptData7 (backbone21 s).data 0 store).encoder) ((attemptData7 (backbone21 s).data 0 store).available)
      ((attemptData7 (backbone21 s).data 0 store).store)) → x ∈ roleSet33 (guarded33 s store) := by
    intro x hx
    unfold guarded33
    rw [if_pos hpre]
    change x ∈ roleSet33 (call33 s (7 + 1) 0 store)
    unfold call33
    refine roleSet_bind_left44 _ _ (roleSet_record44 _ ?_)
    unfold attempt33
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ hx)
  exact ⟨fun i hi => lift _ (key.1 i hi), fun i hi => lift _ (key.2 i hi)⟩

theorem cover_lower44 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (hent : EntersMaterial44 s store) : CoverLower43 s store := by
  obtain ⟨hM, hD⟩ := lower_guarded44 s store hpre hent
  have mem : ∀ r : Occurrence33, r ∈ roleSet33 (guarded33 s store) → r.2 ∈ indexCover33 (guarded33 s store) :=
    fun r hr => index_mem33 _ r ((mem_roles33 _ _).mpr hr)
  exact ⟨fun i => mem _ (hM i.val i.isLt), fun j => mem _ (hD j.val j.isLt)⟩

#print axioms cover_lower44

/-- joint42 is balanced on the J slice carrier, with CoverLower43 and CoverUpper43 now PROVED.  Premises: the retained
public precheck (publicPrecheck21 s = true) and the ADDED condition EntersMaterial44 (attempt 0 passes the entropy and
reservation tests). -/
theorem joint42_balanced44 {C D : Type} {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 C D) (store : Store)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base)
    (hpre : publicPrecheck21 s = true) (hent : EntersMaterial44 s store) :
    ∀ p q, Nat.card {x // joint42 pivot g base words layout tower s store x = some p} =
      Nat.card {x // joint42 pivot g base words layout tower s store x = some q} :=
  joint42_balanced43 pivot s store g base words layout tower (cover_lower44 s store hpre hent) (cover_upper44 s store)

#print axioms joint42_balanced44

end CoverLower44

/-! ### (1) readback, first slice: the C1 forest slots of the prefix transcript (no premise beyond a published stage) -/
section Readback44

theorem c1_slot44 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub)
    (i : Nat) (hi : i < PModel.offset 18 19) :
    ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ i = PModel.offset 18 l + idx ∧
      (sourceTranscript36s H s k st).1[i]? =
        some (nativeTreeAddress36s s.publicInput H
          (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) .c1 l idx,
          PModel.foldRow s.publicInput H
            (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) l idx) := by
  have accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome =
      .Accepted q.ready := q.accepted
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) q.ready accepted
  have hT : (sourceTranscript36s H s k st).1 = _ := T
  obtain ⟨l, lb, idx, ib, same, slot⟩ := native_tree_ordinal36s s.publicInput H
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) .c1 18 i hi
  refine ⟨l, lb, idx, ib, same, ?_⟩
  rw [hT]
  have cnt := body_tree_count36s s.publicInput H
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18
  have cf := c1_full_count36s s.publicInput H
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18
  have h1 : i < (eval H (treeCode s.publicInput
      (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).1.length := by
    rw [cf]; exact Nat.lt_succ_of_lt hi
  have h2 : i < (eval H (treeBodyCode3 s.publicInput
      (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).1.length := by
    rw [cnt]; exact hi
  rw [List.getElem?_append_left h1, tree_body_prefix36s, List.getElem?_append_left h2]
  exact slot

/-- Site injectivity at the C1 tree sites: only (prefixTranscript, i) has the site of C1 position i. -/
theorem site_c1_inj44 (b0 : Block33) (i0 i : Nat) (hi : i < PModel.offset 18 19)
    (h : site33 b0 i0 = site33 .prefixTranscript i) : b0 = .prefixTranscript ∧ i0 = i := by
  rw [prefix_c1_site36s i hi] at h
  have count := height18_count36s
  generalize hN : (2^18 : Nat) = n at *
  cases b0 <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)


#print axioms c1_slot44

theorem c1_value44 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (i : Nat) (hi : i < PModel.offset 18 19) :
    ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ i = PModel.offset 18 l + idx ∧
      PModel.foldRow s.publicInput (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) l idx =
      ρ (k, .prefixTranscript, i) := by
  obtain ⟨l, lb, idx, ib, same, slot⟩ := c1_slot44 _ s k st pub q i hi
  refine ⟨l, lb, idx, ib, same, ?_⟩
  have wd := accepted_width35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptData7 (backbone21 s).data k st) s.publicInput G.guard q.ready q.accepted
  have hs : site33 .prefixTranscript i = treeSite33 0 i := prefix_c1_site36s i hi
  have h1 : site33 .prefixTranscript i ≠ .statement := by
    rw [hs]; unfold treeSite33; split_ifs <;> simp
  have h2 : site33 .prefixTranscript i ≠ .precommit := by
    rw [hs]; unfold treeSite33; split_ifs <;> simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .prefixTranscript i →
      e0.ra.1.2 = (.prefixTranscript, i) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_c1_inj44 _ _ i hi h
    exact Prod.ext c1 c2
  cases l with
  | zero =>
    have sh := leaf_shape35 s.publicInput.pubBytes.length .c1
      ((input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready).payload idx)
      ((input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready).salt idx) (Or.inl rfl)
      (by have w := wd idx; simp only [length35]; change (q.ready.payload idx).length + 34 = 514; omega)
    simp only [if_true] at sh
    exact tc_slot_value40b G k st reached .prefixTranscript (Or.inl rfl) i _ _ slot .c1 sh (by decide) h1 h2 uniq
  | succ l' =>
    exact tc_slot_value40b G k st reached .prefixTranscript (Or.inl rfl) i _ _ slot .parent
      (parent_shape35 _ _ _) (by decide) h1 h2 uniq

#print axioms c1_value44

end Readback44

#print axioms killed_law44
#print axioms compose_bound44
#print axioms lower_material44
#print axioms lower_prelude44
#print axioms lower_guarded44
#print axioms stream_path44
#print axioms sample_pair44
#print axioms site_c1_inj44

end PTOP.ComposeInstance44P
end
