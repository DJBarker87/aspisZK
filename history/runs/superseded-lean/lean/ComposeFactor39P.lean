import ComposeFactor38P
/- Pass 36 pivot port of lean/ComposeFactor39.lean (sha256 26216f144966df29): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Factor law per environment input, J alignment and the records instance (twenty-sixth pass).
PROVED, in order:
(1) factor_at39 / factor_fields39: FactorTarget32 at EVERY fixed environment input pc (a CallInputs21 with
    its store and statement answers), the PC = Unit argument of factor38 at the pc-dependent S, encode, kind,
    carrier and ideal bad event; FactorFieldsPerPC39 is the family statement.  No common cover or carrier.
(2) compose_mixture39 / compose_factor_mixture39: compose_bound32 applied per pc (carrier `Y pc` per pc), the
    mixture over pc obeys the SAME expression; law_of_factor39 turns the factor field into compose_bound32's `law`.
(3, partial) typed identification on the J coordinates and the environment branch:
    stream_first39 (off collision a stream read is a first touch, its answer is the role coordinate),
    j_align39 / jrole39 (the role coordinate of label (a, maskStream|dStream, j) is block j of the stream tape of the
    labelled hash), answerOut_prefix39 / answerOut_role39 (the sampler depends only on the positions the stream
    program reads), joint_attempt39 (joint decode of the hash's stream tapes = joint decode of the role tape
    jRole39), env_branch39 (the environment-terminal branch of the model equals the staged environment).
(4, partial) records_role39 / records_value_instance39: the records equation of native_instance27 at instance23 with the
    joint decoder applied to the ROLE coordinates of the receipt's attempt, off AnswerCollision30 (Glob38.safe).
NOT proved here: a decoder of the transcript-challenge role coordinates TC into ControlChallenges32 (cOf39, issued39),
so the value equation is at the stage's received challenge; the identification of attemptF38 with stagedAttempt32 on
the refusal/arithmetic/published branches; the retained public/representation premises of native_instance27. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFactor39P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section PerPC
variable {PC C D Pi : Type}

/-- The factor field in per-environment-input form: for each pc, FactorTarget32 at one
environment input (the index type is Unit), with S, encode, kind, attempt model and the ideal bad
event all allowed to depend on pc. -/
def FactorFieldsPerPC39 (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (weights evaluation : PC → Nat → Bool) (publish : PVSim.Causal.Publication → Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State) : Prop :=
  ∀ pc, FactorTarget32 (sourceShared35 (inputs pc) (store pc)) (enc38 (inputs pc) (store pc)) 28427056
    (fun _ : Unit => inputs pc) (store pc) (fun _ => weights pc) (fun _ => evaluation pc)
    publish (sigma pc) (kindF38 (inputs pc) (store pc) (sigma pc) publish)
    (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
    (fun _ t => BadT38 (inputs pc) (store pc) (sigma pc) t)

/-- The per-pc premises of factor38 (the public guard, the precheck, the c2 width, and the
all-late-allocations-available fallback at pc). -/
structure PerPCPremises39 (inputs : PC → CallInputs21 C D) (weights evaluation : PC → Nat → Bool) : Prop where
  guard : ∀ pc, sourcePublicCheck (inputs pc).publicInput = true
  precheck : ∀ pc, publicPrecheck21 (inputs pc) = true
  c2width : ∀ pc (r : Ready) (hs : List Semantic.Q) (i : Nat),
    ((backbone21 (inputs pc)).encodeC2 r hs i).length = 128
  hw : ∀ pc k, weights pc k = true
  hev : ∀ pc k, evaluation pc k = true

/-- (1) Factor law at EVERY fixed environment input. -/
theorem factor_at39 (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (publish : PVSim.Causal.Publication → Pi)
    (weights evaluation : Nat → Bool)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (hw : ∀ k, weights k = true) (hev : ∀ k, evaluation k = true) :
    FactorTarget32 (sourceShared35 s store) (enc38 s store) 28427056 (fun _ : Unit => s) store
      (fun _ => weights) (fun _ => evaluation) publish sigma (kindF38 s store sigma publish)
      (attemptF38 s store sigma publish) (fun _ t => BadT38 s store sigma t) :=
  factor38 s store sigma publish guard precheck c2width (fun _ => weights) (fun _ => evaluation)
    (fun k => hw k) (fun k => hev k)

theorem factor_fields39 (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (weights evaluation : PC → Nat → Bool) (publish : PVSim.Causal.Publication → Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (P : PerPCPremises39 inputs weights evaluation) :
    FactorFieldsPerPC39 inputs store weights evaluation publish sigma := fun pc =>
  factor_at39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc)
    (P.guard pc) (P.precheck pc) (P.c2width pc) (P.hw pc) (P.hev pc)

end PerPC

#print axioms factor_at39
#print axioms factor_fields39

section Mixture

/-- Uniform mixture weight on PC times a tape weight. -/
def mixW39 {PC X : Type} [Fintype PC] (w : X → ℚ) : PC × X → ℚ := fun z => w z.2 / Fintype.card PC

theorem mass_mix39 {PC X : Type} [Fintype PC] [Nonempty PC] [Fintype X] (w : X → ℚ) (e : PC → X → Prop) :
    mass (mixW39 (PC := PC) w) (fun z => e z.1 z.2) =
      average (fun pc => mass w (e pc)) := by
  unfold mass mixW39 average
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro pc _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [div_right_comm]

theorem mixW_uniform39 {PC X : Type} [Fintype PC] [Fintype X] [Nonempty PC] [Nonempty X] :
    mixW39 (PC := PC) (uniform : X → ℚ) = (uniform : PC × X → ℚ) := by
  funext z
  simp only [mixW39, uniform, Fintype.card_prod, Nat.cast_mul]
  have h1 : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card PC : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mixW_nonneg39 {PC X : Type} [Fintype PC] (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) :
    ∀ z, 0 ≤ mixW39 (PC := PC) w z := fun z => div_nonneg (hw _) (Nat.cast_nonneg _)

theorem average_abs39 {PC : Type} [Fintype PC] [Nonempty PC] (a : PC → ℚ) (b : PC → ℚ) (c : ℚ)
    (h : ∀ pc, |a pc - b pc| ≤ c) : |average a - average b| ≤ c := by
  rw [← average_sub31]
  apply abs_le.mpr
  constructor
  · have := average_mono31 (fun _ : PC => -c) (fun pc => a pc - b pc) (fun pc => (abs_le.mp (h pc)).1)
    simpa only [average_const] using this
  · have := average_mono31 (fun pc => a pc - b pc) (fun _ : PC => c) (fun pc => (abs_le.mp (h pc)).2)
    simpa only [average_const] using this

/-- (2) The numerical consumer per environment input: compose_bound32 is applied at each pc (with
its own model carrier `Y pc`), and the mixture over pc obeys the SAME expression. -/
theorem compose_mixture39 {PC X O : Type} [Fintype PC] [Nonempty PC] [Fintype X] [Fintype O]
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
    (approx : ∀ pc, |mass (v pc) (fun y => observe pc (g pc y)) - baseline pc| ≤ CallLawPivot.K*eps) :
    |mass (mixW39 (PC := PC) w) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 := by
  rw [mass_mix39]
  exact average_abs39 _ _ _ (fun pc =>
    compose_bound32 w (v pc) hw (hv pc) (f pc) (g pc) (aliasE pc) (collision pc) (badI pc)
      (preAny pc) (hit pc) (real pc) (observe pc) (law pc) (off pc) P M Q1 Q2 N V eps (baseline pc)
      (aliasBound pc) (collisionBound pc) (preAnyBound pc) (hitBound pc) (approx pc))

end Mixture

#print axioms mass_mix39
#print axioms mixW_uniform39
#print axioms compose_mixture39

section Instance
variable {PC C D Pi : Type}

def srcTree39 (s : CallInputs21 C D) (store : Store) (publish : PVSim.Causal.Publication → Pi)
    (weights evaluation : Nat → Bool) :=
  observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
    (guardedSourceCall32 s weights evaluation store)

def srcOut39 (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    (publish : PVSim.Causal.Publication → Pi) (weights evaluation : Nat → Bool)
    (u : Fin 28427056 → State) : Observation31 Pi :=
  (fresh (sourceShared35 s store) (srcTree39 s store publish weights evaluation) (fun _ => none) u sigma).output

def collE39 (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    (publish : PVSim.Causal.Publication → Pi) (weights evaluation : Nat → Bool) :
    (Fin 28427056 → State) → Prop :=
  AnswerCollision30 (sourceShared35 s store) (srcTree39 s store publish weights evaluation) sigma
    (kindF38 s store sigma publish ())

theorem law_of_factor39 [Fintype Pi] (inputs : PC → CallInputs21 C D) (store : PC → Store)
    (weights evaluation : PC → Nat → Bool) (publish : PVSim.Causal.Publication → Pi)
    (sigma : ∀ pc, ↥(sourceShared35 (inputs pc) (store pc)) → State)
    (ff : FactorFieldsPerPC39 inputs store weights evaluation publish sigma) (pc : PC) :
    SameLaw (uniform : (Fin 28427056 → State) → ℚ)
      (kill30 (fun u => False ∨ collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u)
        (srcOut39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc)))
      (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => if BadT38 (inputs pc) (store pc) (sigma pc) t then none else
        some (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish) () CallLawPivot.K 0 t))) := by
  have e : (fun u => False ∨ collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) u) =
      collE39 (inputs pc) (store pc) (sigma pc) publish (weights pc) (evaluation pc) :=
    funext (fun _ => false_or _)
  rw [e]
  exact ff pc ()

end Instance

#print axioms law_of_factor39

section ConsumerInstance
variable {PC C D Pi : Type}

/-- compose_bound32's conclusion, from the per-environment factor field, with the SAME expression.
aliasE is the empty event (FactorTarget32 kills only AnswerCollision30); the three remaining error
events keep their own bounds. -/
theorem compose_factor_mixture39 [Fintype PC] [Nonempty PC] [Fintype Pi]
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
    (approx : ∀ pc, |mass (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ)
      (fun t => observe pc (modelOutput31 (stagedCall32 (attemptF38 (inputs pc) (store pc) (sigma pc) publish)
        () CallLawPivot.K 0 t))) - baseline pc| ≤ CallLawPivot.K*eps) :
    |mass (uniform : PC × (Fin 28427056 → State) → ℚ) (fun z => real z.1 z.2) - average baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + CallLawPivot.K*eps + Coll30 := by
  have hu : ∀ x : Fin 28427056 → State, 0 ≤ (uniform : (Fin 28427056 → State) → ℚ) x := fun _ => by
    unfold uniform; positivity
  have hv : ∀ pc (y : Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)),
      0 ≤ (uniform : (Fin CallLawPivot.K → Slice38 (inputs pc) (store pc)) → ℚ) y := fun _ _ => by
    unfold uniform; positivity
  rw [← mixW_uniform39 (PC := PC) (X := Fin 28427056 → State)]
  exact compose_mixture39 (fun pc => Fin CallLawPivot.K → Slice38 (inputs pc) (store pc))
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
    preAnyBound hitBound approx

end ConsumerInstance

#print axioms compose_factor_mixture39

section FirstTouch
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

/-- A non-first, non-shared event repeats the address of an EARLIER event of the same run, or
reads an address already in the input cache. -/
theorem first_false39 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r →
    ∀ (pre : List (Ev38 Addr)) (e : Ev38 Addr) (post : List (Ev38 Addr)),
      r.evs = pre ++ e :: post → e.first = false →
      e.addr ∈ S ∨ c e.addr ≠ none ∨ ∃ e0 ∈ pre, e0.addr = e.addr := by
  intro n
  induction n with
  | zero =>
    intro i p c r h pre e post hev hf
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hev; simp at hev
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h pre e post hev hf
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hev; simp at hev
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      simp only [cons38] at hev
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hev
        obtain ⟨rfl,_⟩ := hev
        simp only [evAt38] at hf
        by_cases hS : ad ra.2 ∈ S
        · exact Or.inl hS
        · exact Or.inr (Or.inl (fun h0 => (of_decide_eq_false hf) ⟨hS,h0⟩))
      | cons x pre' =>
        simp only [List.cons_append,List.cons.injEq] at hev
        obtain ⟨rfl,hev'⟩ := hev
        rcases ih _ _ _ _ hr' pre' e post hev' hf with h1 | h1 | ⟨e0,he0,hea⟩
        · exact Or.inl h1
        · by_cases hae : e.addr = ad ra.2
          · exact Or.inr (Or.inr ⟨_,List.mem_cons_self,by simpa [evAt38] using hae.symm⟩)
          · simp only [cAt38,Function.update_of_ne hae] at h1; exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨e0,List.mem_cons_of_mem _ he0,hea⟩)

theorem val_first39 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r →
    ∀ e ∈ r.evs, e.first = true → ∃ j, e.val = draw j e.ra.1 := by
  intro n
  induction n with
  | zero =>
    intro i p c r h e he hf
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h e he hf
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      simp only [cons38,List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨i,?_⟩
        have hh := of_decide_eq_true hf
        simp only [evAt38,bAt38,read33,hh.1,dite_false,hh.2,Option.getD_none]
      · exact ih _ _ _ _ hr' e he hf

end FirstTouch

#print axioms first_false39
#print axioms val_first39

section StreamSites

theorem site_mask39 (b : Block33) (i j : Nat) (h : site33 b i = .maskBlock j) : b = .maskStream ∧ i = j := by
  cases b <;> simp only [site33,saltSite33,prefixSite33,openingSite33,treeSite33] at h <;>
    first
    | (obtain ⟨rfl⟩ := Site33.maskBlock.inj h; exact ⟨rfl,rfl⟩)
    | (split_ifs at h <;> first | cases h | skip)
    | cases h

theorem site_d39 (b : Block33) (i j : Nat) (h : site33 b i = .dBlock j) : b = .dStream ∧ i = j := by
  cases b <;> simp only [site33,saltSite33,prefixSite33,openingSite33,treeSite33] at h <;>
    first
    | (obtain ⟨rfl⟩ := Site33.dBlock.inj h; exact ⟨rfl,rfl⟩)
    | (split_ifs at h <;> first | cases h | skip)
    | cases h

end StreamSites

#print axioms site_mask39
#print axioms site_d39

section StreamFirst
variable {C D : Type}

theorem stream_point39 (H : Hash) (s : CallInputs21 C D) (store : Store) (precheck : publicPrecheck21 s = true)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1)
    (hb : e.1.1.2.1 = .maskStream ∨ e.1.1.2.1 = .dStream) :
    ∃ p : PreludePoint36s H s store,
      (preludePointKind36s p = .maskStream ∨ preludePointKind36s p = .dStream) ∧
      (preludePointFrame36s p).address = e.1.2 := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos precheck]
  rw [call] at member
  obtain ⟨a,sa,ra,hxa⟩ := labelled_call_read_attempt36s _ s 8 0 store e member
  rw [labelled_attempt_reads36s,List.mem_append] at hxa
  rcases hxa with hx | hx
  · obtain ⟨p,site,addr⟩ := labelled_prelude_point36s H s store a sa ra e hx
    refine ⟨p,?_,addr⟩
    unfold callSite36s at site
    rcases hb with hb | hb <;> rw [hb] at site <;>
    cases p <;> simp only [preludePointSite36s,site33,Prod.mk.injEq] at site <;>
      first | (left; rfl) | (right; rfl) | (exfalso; simp at site)
  · exfalso
    have all := eval_all33 _ _ (nativeLabelHash36s H) (by
      unfold labelledAfter36s
      exact (afterPrelude_bounds33 _ _ _ _ _ _ _ _ _ _ _).1) e hx
    have r9 := all.2.1
    rcases hb with hb | hb <;> rw [hb] at r9 <;> simp [blockRank33] at r9

end StreamFirst

#print axioms stream_point39

section StreamValue
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem labels_nodup39 (G : Glob38 s store sigma ρ) : (G.g.evs.map (fun e => e.ra.1)).Nodup := by
  have h := eval_roles_nodup33 (guarded33 s store)
    (nativeLabelHash36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
    (guarded_range33 s store).2
  rw [labelled38 s store sigma (DR ρ) G.g G.hg] at h
  simpa only [List.map_map,Function.comp_def] using h

theorem stream_unshared39 (G : Glob38 s store sigma ρ) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs)
    (hb : e.ra.1.2.1 = .maskStream ∨ e.ra.1.2.1 = .dStream) : e.addr ∉ sourceShared35 s store := by
  intro hS
  have mem : (e.ra,e.val) ∈ (eval (nativeLabelHash36s (sourceHash35 s store (cut38 store)
      (replay38 s store G.g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma (DR ρ) G.g G.hg]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨p,hk,addr⟩ := stream_point39 _ s store G.precheck (e.ra,e.val) mem hb
  have ad := evs_addr38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg e he
  have anchor : e.addr = sourceAnchor35 s store := Finset.mem_singleton.mp hS
  have pubmem : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  have bytes : e.ra.2 = s.publicInput.pubBytes :=
    enc_inj38 s store _ _ (cover38 s store sigma (DR ρ) G.g G.hg e he) pubmem
      (by rw [← ad,anchor,enc_pub38])
  have shape := prelude_point_shape36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    s store G.guard p
  have st := shared_only_statement35 s.publicInput G.guard _ _ shape (addr.trans bytes)
  rcases hk with hk | hk <;> rw [hk] at st <;> cases st

end StreamValue

#print axioms labels_nodup39
#print axioms stream_unshared39

section StreamValue2
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- Off collision, every mask-stream and d-stream event of the global role run is a first touch
of a non-shared address, hence its answer is the role coordinate of its label. -/
theorem stream_first39 (G : Glob38 s store sigma ρ) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs)
    (hb : e.ra.1.2.1 = .maskStream ∨ e.ra.1.2.1 = .dStream) :
    e.first = true ∧ e.val = ρ e.ra.1 := by
  have first : e.first = true := by
    by_contra hf
    have hf' : e.first = false := by simpa using hf
    obtain ⟨pre,post,hev⟩ := List.append_of_mem he
    rcases first_false39 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg pre e post hev hf'
      with h1 | h1 | ⟨e0,he0,hea⟩
    · exact stream_unshared39 G e he hb h1
    · exact h1 rfl
    · have he0' : e0 ∈ G.g.evs := by rw [hev]; exact List.mem_append_left _ he0
      have hint := hall38 s store sigma (DR ρ) G.g G.hg G.guard G.precheck G.c2width G.safe e0 e he0' he hea
      have nd := labels_nodup39 G
      rw [hev,List.map_append,List.map_cons] at nd
      obtain ⟨_,_,hd⟩ := List.nodup_append.mp nd
      unfold Intended36s IntendedSite36s callSite36s at hint
      rcases hint with h | ⟨h1,h2⟩ | ⟨h1,h2,_⟩
      · have h' := Prod.mk.inj h
        have lab : e0.ra.1 = e.ra.1 := by
          rcases hb with hb | hb
          · rw [hb] at h'
            obtain ⟨hb0,hi0⟩ := site_mask39 _ _ _ h'.2
            exact Prod.ext h'.1 (Prod.ext (hb0.trans hb.symm) hi0)
          · rw [hb] at h'
            obtain ⟨hb0,hi0⟩ := site_d39 _ _ _ h'.2
            exact Prod.ext h'.1 (Prod.ext (hb0.trans hb.symm) hi0)
        exact hd e0.ra.1 (List.mem_map.mpr ⟨e0,he0,rfl⟩) e.ra.1 List.mem_cons_self lab
      · rcases hb with hb | hb <;> rw [hb] at h2 <;> simp [site33] at h2
      · rcases hb with hb | hb <;> rw [hb] at h2 <;> simp [site33] at h2
  refine ⟨first,?_⟩
  obtain ⟨j,hj⟩ := val_first39 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ G.g G.hg e he first
  exact hj

end StreamValue2

#print axioms stream_first39

section StreamAlign
variable {C D : Type}
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P

theorem stream_entry39 (H : Hash) (s : CallInputs21 C D) (store : Store) (precheck : publicPrecheck21 s = true)
    (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1)
    (hb : e.1.1.2.1 = .maskStream ∨ e.1.1.2.1 = .dStream) :
    ∃ (a : Nat) (target : Store) (reached : Reached35 H s 8 0 store a target)
      (q : MaterialEntry35 H (attemptData7 (backbone21 s).data a target) s.publicInput),
      e.1.1.1 = a ∧ e ∈ (eval (nativeLabelHash36s H)
        (material33 a (attemptData7 (backbone21 s).data a target).encoder
          (attemptData7 (backbone21 s).data a target).witness
          (entryContext35 H (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec q.nextStore)).1 := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos precheck]
  rw [call] at member
  obtain ⟨a,sa,ra,hxa⟩ := labelled_call_read_attempt36s _ s 8 0 store e member
  rw [labelled_attempt_reads36s,List.mem_append] at hxa
  rcases hxa with hx | hx
  · rcases labelled_prelude_paths36s H a (attemptData7 (backbone21 s).data a sa) s.publicInput e hx with
      ⟨l,_⟩ | ⟨sec,_,l,_⟩ | ⟨q,seen⟩
    · rcases hb with hb | hb <;> rw [l] at hb <;> cases hb
    · rcases hb with hb | hb <;> rw [l] at hb <;> cases hb
    · refine ⟨a,sa,ra,q,?_,seen⟩
      have all := eval_all33 _ _ (nativeLabelHash36s H) (material_bounds33 a _ _ _ _ _).1 e seen
      exact all.1
  · exfalso
    have all := eval_all33 _ _ (nativeLabelHash36s H) (by
      unfold labelledAfter36s
      exact (afterPrelude_bounds33 _ _ _ _ _ _ _ _ _ _ _).1) e hx
    have r9 := all.2.1
    rcases hb with hb | hb <;> rw [hb] at r9 <;> simp [blockRank33] at r9

end StreamAlign

#print axioms stream_entry39

section StreamValueAlign
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P

/-- The answer of the i-th mask-stream (resp. d-stream) read of a material block is the i-th
received block of the stream tape of the same hash. -/
theorem stream_value39 (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (e : (Occurrence33 × Bytes) × State)
    (member : e ∈ (eval (nativeLabelHash36s H) (material33 a enc w c sec store)).1) :
    (e.1.1.2.1 = .maskStream → e.2 = block17 H false (maskSeedOf17 H c sec) e.1.1.2.2 ∧ e.1.1.2.2 < 42750) ∧
    (e.1.1.2.1 = .dStream → e.2 = block17 H true (dSeedOf17 H c sec) e.1.1.2.2 ∧ e.1.1.2.2 < 8192) := by
  obtain ⟨⟨⟨a',b',i'⟩,addr⟩,val⟩ := e
  obtain ⟨i,ib,eq⟩ := labelled_material_slot36s H a enc w c sec store _ member
  simp only at eq ib
  have hi : i' = i := by have := congrArg (fun x => x.1.1.2.2) eq; simpa using this
  have hv : val = ((materialBlockReads36s H c sec b')[i]'ib).2 := by
    have := congrArg (fun x => x.2) eq; simpa using this
  subst hi
  constructor
  · intro hb
    simp only at hb
    subst hb
    have ib' : i' < (eval H (streamCode false (answer H (maskFrame c sec.root)) 21375 initial)).1.length := by
      simpa only [material_mask_list36s] using ib
    have slot := native_stream_slot35 H false (answer H (maskFrame c sec.root)) 21375 (by omega) i' ib'
    have lt := (native_stream_index_bounds35 H (answer H (maskFrame c sec.root)) zero).1 i' ib'
    have look : (materialBlockReads36s H c sec .maskStream)[i']? = some ((ExtraFrame.expand false
        (answer H (maskFrame c sec.root)) i').address,answer H (ExtraFrame.expand false (answer H (maskFrame c sec.root)) i')) := by
      rw [material_mask_list36s]; exact slot
    rw [List.getElem?_eq_getElem ib] at look
    have look' := Option.some.inj look
    refine ⟨?_,lt⟩
    simp only
    rw [hv,look',block17,Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro hb
    simp only at hb
    subst hb
    have enabled := material_mask_gate36s H c sec .dStream (by decide) (by decide) i' ib
    have raw := material_dstream_list_at36s H c sec 21375 4096 enabled
    have ib' : i' < (eval H (streamCode true (dSeedOf17 H c sec) 4096 initial)).1.length := by
      have br := ib
      rw [materialBlockReads36s,raw] at br
      exact br
    have slot := native_stream_slot35 H true (dSeedOf17 H c sec) 4096 (by omega) i' ib'
    have lt := (native_stream_index_bounds35 H zero (dSeedOf17 H c sec)).2 i' ib'
    have look : (materialBlockReads36s H c sec .dStream)[i']? = some ((ExtraFrame.expand true
        (dSeedOf17 H c sec) i').address,answer H (ExtraFrame.expand true (dSeedOf17 H c sec) i')) := by
      rw [materialBlockReads36s,raw]; exact slot
    rw [List.getElem?_eq_getElem ib] at look
    have look' := Option.some.inj look
    refine ⟨?_,lt⟩
    simp only
    rw [hv,look',block17,Nat.mod_eq_of_lt (by omega)]

end StreamValueAlign

#print axioms stream_value39

section JAlign
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- J alignment. For the global role run, off AnswerCollision30, the role coordinate of every
mask-stream (d-stream) label is the corresponding received block of the stream tape of the labelled
hash `sourceHash35 .. (replay38 g)`, for the seed of that attempt's material entry. -/
theorem j_align39 (G : Glob38 s store sigma ρ) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs)
    (hb : e.ra.1.2.1 = .maskStream ∨ e.ra.1.2.1 = .dStream) :
    ∃ (a : Nat) (target : Store)
      (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
      (q : MaterialEntry35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptData7 (backbone21 s).data a target) s.publicInput),
      e.ra.1.1 = a ∧
      (e.ra.1.2.1 = .maskStream →
        ρ e.ra.1 = block17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) false
          (maskSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
              (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec) e.ra.1.2.2 ∧
        e.ra.1.2.2 < 42750) ∧
      (e.ra.1.2.1 = .dStream →
        ρ e.ra.1 = block17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) true
          (dSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
              (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec) e.ra.1.2.2 ∧
        e.ra.1.2.2 < 8192) := by
  have mem : (e.ra,e.val) ∈ (eval (nativeLabelHash36s (sourceHash35 s store (cut38 store)
      (replay38 s store G.g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma (DR ρ) G.g G.hg]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨a,target,reached,q,la,seen⟩ := stream_entry39 _ s store G.precheck (e.ra,e.val) mem hb
  have val := stream_value39 _ a _ _ _ q.sec q.nextStore (e.ra,e.val) seen
  have fv := (stream_first39 G e he hb).2
  refine ⟨a,target,reached,q,la,?_,?_⟩
  · intro hm
    have := val.1 hm
    exact ⟨fv.symm.trans this.1,this.2⟩
  · intro hd
    have := val.2 hd
    exact ⟨fv.symm.trans this.1,this.2⟩

end JAlign

#print axioms j_align39

section Prefix
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P

/-- Oracle evaluation depends only on the answers actually read. -/
theorem eval_congr39 {O : Type} (p : Program Bytes State O) : ∀ (L L' : Hash),
    (∀ x ∈ (eval L p).1, L' x.1 = x.2) → eval L' p = eval L p := by
  induction p with
  | done o => intro L L' h; rfl
  | ask a k ih =>
    intro L L' h
    have h0 : L' a = L a := by
      have := h (a,L a) (by simp [eval]); exact this
    simp only [eval,h0]
    have := ih (L a) L (L' ) (fun x hx => h x (by simp [eval,hx]))
    rw [this]

/-- The sampler's output depends only on the tape positions the stream program actually reads. -/
theorem answerOut_prefix39 (source : Bool) (seed : State) (m n : Nat) (hm : m ≤ 21375)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64) (t t' : Fin n → SerialSampler.Answer)
    (agree : ∀ j : Fin n, j.val <
      (eval (tapeOracle17 source seed n t) (streamCode source seed m initial)).1.length → t j = t' j) :
    SerialSampler.answerOut 16 m n t = SerialSampler.answerOut 16 m n t' := by
  let O := tapeOracle17 source seed n t
  let O' := tapeOracle17 source seed n t'
  have h1 := received_out17 source seed m n t enough bound
  have h2 := received_out17 source seed m n t' enough bound
  have same : eval O' (streamCode source seed m initial) = eval O (streamCode source seed m initial) := by
    apply eval_congr39
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    have slot := native_stream_slot35 O source seed m hm j hj
    rw [List.getElem?_eq_getElem hj] at slot
    have sl := Option.some.inj slot
    have cap := native_stream_capacity35 O source seed m hm
    have jn : j < n := by omega
    have a1 := tapeOracle_answers17 source seed n t bound ⟨j,jn⟩
    have a2 := tapeOracle_answers17 source seed n t' bound ⟨j,jn⟩
    simp only [block17,Nat.mod_eq_of_lt (lt_of_lt_of_le jn bound),answer] at a1 a2
    rw [sl]
    simp only
    change tapeOracle17 source seed n t' _ = tapeOracle17 source seed n t _
    rw [a2,a1]
    exact (agree ⟨j,jn⟩ hj).symm
  have eq : receivedOut17 source seed m n t = receivedOut17 source seed m n t' := by
    unfold receivedOut17
    rw [show tapeOracle17 source seed n t' = O' from rfl,show tapeOracle17 source seed n t = O from rfl]
    exact (congrArg (fun z => z.2.value) same).symm
  rw [h1,h2] at eq
  have hinj : Function.Injective (fun y : Fin m → SerialSampler.FieldValue => List.ofFn (fun i => (y i).val)) := by
    intro y z h
    funext i
    exact Fin.ext (congrFun (List.ofFn_injective h) i)
  exact Option.map_injective hinj eq

end Prefix

#print axioms eval_congr39
#print axioms answerOut_prefix39

section Events
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P
variable {C D : Type}

theorem material_event39 (H : Hash) (a : Nat) (enc : Encoder480) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (b : Block33) (j : Nat)
    (ib : j < (materialBlockReads36s H c sec b).length) :
    ∃ e ∈ (eval (nativeLabelHash36s H) (material33 a enc w c sec store)).1,
      e.1.1 = (a,b,j) ∧ e.2 = ((materialBlockReads36s H c sec b)[j]'ib).2 := by
  have get := mark_reads_get36s a b 0 (materialBlockReads36s H c sec b) j ib
  have mem := List.mem_of_getElem? get
  rw [← material_filter36s H a enc w c sec b,blockFilter36s] at mem
  have mem' := (List.mem_filter.mp mem).1
  rw [← labelled_material_reads36s H a enc w c sec store] at mem'
  exact ⟨_,mem',by simp,rfl⟩

theorem reached_labelled39 (H : Hash) (s : CallInputs21 C D) (n k : Nat) (store : Store) (j : Nat)
    (target : Store) (reached : Reached35 H s n k store j target) :
    ∀ e ∈ (eval (nativeLabelHash36s H) (attempt33 s j target)).1,
      e ∈ (eval (nativeLabelHash36s H) (call33 s n k store)).1 := by
  induction reached with
  | here n k store =>
    intro v hv
    simp only [call33,eval_bind,eval_record33_36s]
    exact List.mem_append_left _ hv
  | next n k store why j target refused tail ih =>
    intro v hv
    have same : (eval (nativeLabelHash36s H) (attempt33 s k store)).2 =
        (eval H (attemptCode21 s k store)).2 :=
      (congrArg Prod.snd (labelled_attempt_native36s H s k store)).symm
    simp only [call33,eval_bind,eval_record33_36s]
    have out : (eval (nativeLabelHash36s H) (attempt33 s k store)).2.outcome = .refused why := by
      rw [same]; exact refused
    simp only [out,eval_bind,eval,List.append_nil]
    rw [same]
    exact List.mem_append_right _ (ih v hv)
end Events

#print axioms material_event39
#print axioms reached_labelled39

section JRole
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem material_in_guarded39 (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck : publicPrecheck21 s = true) (a : Nat) (target : Store)
    (reached : Reached35 H s 8 0 store a target)
    (q : MaterialEntry35 H (attemptData7 (backbone21 s).data a target) s.publicInput)
    (e : (Occurrence33 × Bytes) × State)
    (mem : e ∈ (eval (nativeLabelHash36s H) (material33 a (attemptData7 (backbone21 s).data a target).encoder
      (attemptData7 (backbone21 s).data a target).witness
      (entryContext35 H (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec q.nextStore)).1) :
    e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos precheck]
  rw [call]
  apply reached_labelled39 H s 8 0 store a target reached
  rw [labelled_attempt_reads36s,List.mem_append]
  left
  unfold labelledPrelude36s
  rw [labelled_prelude_reads36s]
  have hs := q.secrets
  have dg : (preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data a target).variant⟩ q.sec).digest =
      H s.publicInput.pubBytes := by
    simp only [preludeContext26,answer,ExtraFrame.address]
  have hr : reserve (H s.publicInput.pubBytes) q.sec.nonce
      (attemptData7 (backbone21 s).data a target).store = some q.nextStore := by
    rw [← dg]; exact q.reservation
  have cx : entryContext35 H (attemptData7 (backbone21 s).data a target) s.publicInput q =
      ⟨H s.publicInput.pubBytes,H (ExtraFrame.precommit s.publicInput.pubBytes
        (attemptData7 (backbone21 s).data a target).variant (H s.publicInput.pubBytes) q.sec.nonce).address,
        q.sec.nonce⟩ := entry_context_values36s H _ _ q
  rw [cx] at mem
  simp only [hs,hr]
  exact List.mem_append_right _ mem

theorem jrole39 (G : Glob38 s store sigma ρ) (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (q : MaterialEntry35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptData7 (backbone21 s).data a target) s.publicInput) (j : Nat) :
    (j < (materialBlockReads36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec .maskStream).length →
      ρ (a,.maskStream,j) = block17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) false
        (maskSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec) j ∧ j < 42750) ∧
    (j < (materialBlockReads36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec .dStream).length →
      ρ (a,.dStream,j) = block17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) true
        (dSeedOf17 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec) j ∧ j < 8192) := by
  have step : ∀ (b : Block33) (hb : b = .maskStream ∨ b = .dStream) (j : Nat)
      (ib : j < (materialBlockReads36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec b).length),
      ∃ ev ∈ G.g.evs, ev.ra.1 = (a,b,j) ∧ (ev.ra,ev.val) ∈ (eval (nativeLabelHash36s
        (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
        (material33 a (attemptData7 (backbone21 s).data a target).encoder
          (attemptData7 (backbone21 s).data a target).witness
          (entryContext35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
            (attemptData7 (backbone21 s).data a target) s.publicInput q) q.sec q.nextStore)).1 := by
    intro b hb j ib
    obtain ⟨e,hmem,hlab,_⟩ := material_event39 _ a (attemptData7 (backbone21 s).data a target).encoder
      (attemptData7 (backbone21 s).data a target).witness _ q.sec q.nextStore b j ib
    have inc := material_in_guarded39 _ s store G.precheck a target reached q e hmem
    rw [labelled38 s store sigma (DR ρ) G.g G.hg] at inc
    obtain ⟨ev,hev,rfl⟩ := List.mem_map.mp inc
    exact ⟨ev,hev,hlab,hmem⟩
  constructor
  · intro ib
    obtain ⟨ev,hev,hl,hm⟩ := step .maskStream (Or.inl rfl) j ib
    have hb : ev.ra.1.2.1 = .maskStream := by rw [hl]
    have f := (stream_first39 G ev hev (Or.inl hb)).2
    have v := (stream_value39 _ a _ _ _ q.sec q.nextStore (ev.ra,ev.val) hm).1 hb
    rw [hl] at f v
    exact ⟨f.symm.trans v.1,v.2⟩
  · intro ib
    obtain ⟨ev,hev,hl,hm⟩ := step .dStream (Or.inr rfl) j ib
    have hb : ev.ra.1.2.1 = .dStream := by rw [hl]
    have f := (stream_first39 G ev hev (Or.inr hb)).2
    have v := (stream_value39 _ a _ _ _ q.sec q.nextStore (ev.ra,ev.val) hm).2 hb
    rw [hl] at f v
    exact ⟨f.symm.trans v.1,v.2⟩

end JRole

#print axioms material_in_guarded39
#print axioms jrole39

section PrefixTape
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P

theorem oracle_eval39 (H : Hash) (source : Bool) (seed : State) (m n : Nat) (hm : m ≤ 21375)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64) :
    eval (tapeOracle17 source seed n (streamTape25 H source seed n)) (streamCode source seed m initial) =
      eval H (streamCode source seed m initial) := by
  apply eval_congr39
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have slot := native_stream_slot35 H source seed m hm j hj
  rw [List.getElem?_eq_getElem hj] at slot
  have sl := Option.some.inj slot
  have cap := native_stream_capacity35 H source seed m hm
  have jn : j < n := by omega
  have a1 := tapeOracle_answers17 source seed n (streamTape25 H source seed n) bound ⟨j,jn⟩
  simp only [streamTape25,block17,Nat.mod_eq_of_lt (lt_of_lt_of_le jn bound),answer] at a1
  rw [sl]
  simp only [answer]
  exact a1

theorem answerOut_role39 (H : Hash) (source : Bool) (seed : State) (m n : Nat) (hm : m ≤ 21375)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64) (t' : Fin n → SerialSampler.Answer)
    (agree : ∀ j : Fin n, j.val < (eval H (streamCode source seed m initial)).1.length →
      streamTape25 H source seed n j = t' j) :
    SerialSampler.answerOut 16 m n (streamTape25 H source seed n) = SerialSampler.answerOut 16 m n t' := by
  apply answerOut_prefix39 source seed m n hm enough bound
  intro j hj
  rw [oracle_eval39 H source seed m n hm enough bound] at hj
  exact agree j hj

end PrefixTape

#print axioms oracle_eval39
#print axioms answerOut_role39

section JointRole
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P
open ComposeArithmetic18P ComposeArithmetic23P LinkModel LinkModelPivot SpecAttemptPivot

/-- The received tape of one attempt, read off its role coordinates. -/
def jRole39 (ρ : Occurrence33 → State) (a : Nat) : ReceivedTape18 42750 8192 :=
  (fun i => ρ (a,.maskStream,i.val),fun j => ρ (a,.dStream,j.val))

theorem pair_role39 (tm tm' : Fin 42750 → SerialSampler.Answer) (td td' : Fin 8192 → SerialSampler.Answer)
    (hmask : SerialSampler.answerOut 16 21375 42750 tm = SerialSampler.answerOut 16 21375 42750 tm')
    (hd : SerialSampler.answerOut 16 21375 42750 tm = none ∨
      SerialSampler.answerOut 16 4096 8192 td = SerialSampler.answerOut 16 4096 8192 td') :
    SerialSampler.pairSampler (SerialSampler.answerOut 16 21375 42750) (SerialSampler.answerOut 16 4096 8192) (tm,td) =
    SerialSampler.pairSampler (SerialSampler.answerOut 16 21375 42750) (SerialSampler.answerOut 16 4096 8192) (tm',td') := by
  simp only [SerialSampler.pairSampler]
  rw [← hmask]
  rcases hd with h | h
  · rw [h]
  · rw [h]

theorem joint_pair39 {F E Ch : Type} [Field F] [Field E] [Fintype F]
    (c : Public F E Ch 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot c (TraceModelP.elig pivot c) (TraceModelP.depR pivot c))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ms ds : State)
    (u u' : ReceivedTape18 42750 8192)
    (hmask : SerialSampler.answerOut 16 21375 42750 u.1 = SerialSampler.answerOut 16 21375 42750 u'.1)
    (hd : SerialSampler.answerOut 16 21375 42750 u.1 = none ∨
      SerialSampler.answerOut 16 4096 8192 u.2 = SerialSampler.answerOut 16 4096 8192 u'.2) :
    jointOf23 pivot c base (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) layout words tower ms ds 42750 8192 u =
    jointOf23 pivot c base (TraceModelP.elig pivot c) (TraceModelP.depR pivot c) layout words tower ms ds 42750 8192 u' := by
  obtain ⟨tm,td⟩ := u
  obtain ⟨tm',td'⟩ := u'
  simp only at hmask hd
  unfold jointOf23 SerialSampler.forget
  rw [receivedPair_eq18 ms ds 42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [pair_role39 tm tm' td td' hmask hd]

end JointRole

#print axioms pair_role39
#print axioms joint_pair39

section JointAttempt
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeWidths35P
open ComposeArithmetic18P ComposeArithmetic23P LinkModel LinkModelPivot SpecAttemptPivot

theorem enabled_gen39 (H : Hash) (source : Bool) (seed : State) (m n : Nat) (hm : m ≤ 21375)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64)
    (hnone : SerialSampler.answerOut 16 m n (streamTape25 H source seed n) ≠ none) :
    (eval H (streamCode source seed m initial)).2.value.isSome = true := by
  have vl := received_out17 source seed m n (streamTape25 H source seed n) enough bound
  unfold receivedOut17 at vl
  rw [ComposeArithmetic15P.receivedSampler15,oracle_eval39 H source seed m n hm enough bound] at vl
  cases ha : SerialSampler.answerOut 16 m n (streamTape25 H source seed n) with
  | none => exact absurd ha hnone
  | some y =>
    rw [ha] at vl
    rw [vl]
    rfl

theorem enabled39 (H : Hash) (c : Context) (sec : Secrets)
    (hnone : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) ≠ none) :
    (eval H (streamCode false (maskSeedOf17 H c sec) 21375 initial)).2.value.isSome = true :=
  enabled_gen39 H false (maskSeedOf17 H c sec) 21375 42750 (by omega) (by norm_num) (by norm_num) hnone

theorem dlist39 (H : Hash) (c : Context) (sec : Secrets)
    (hnone : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) ≠ none) :
    materialBlockReads36s H c sec .dStream =
      (eval H (streamCode true (dSeedOf17 H c sec) 4096 initial)).1 := by
  have enabled0 := enabled39 H c sec hnone
  have enabled : (eval H (streamCode false (answer H (maskFrame c sec.root)) 21375 initial)).2.value.isSome = true := by
    simpa only [maskSeedOf17] using enabled0
  exact material_dstream_list_at36s H c sec 21375 4096 enabled

#print axioms enabled39
#print axioms dlist39

/-- The joint decode of an attempt's stream tapes (those of the labelled hash) equals the joint
decode of its role-coordinate tape, whenever the role coordinates carry the blocks that the
attempt's streams read. -/
theorem joint_attempt39 {F E Ch : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E Ch 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (H : Hash) (c : Context) (sec : Secrets) (ρ : Occurrence33 → State) (a : Nat)
    (hmaskRole : ∀ j, j < (materialBlockReads36s H c sec .maskStream).length →
      ρ (a,.maskStream,j) = block17 H false (maskSeedOf17 H c sec) j ∧ j < 42750)
    (hdRole : ∀ j, j < (materialBlockReads36s H c sec .dStream).length →
      ρ (a,.dStream,j) = block17 H true (dSeedOf17 H c sec) j ∧ j < 8192) :
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      (maskSeedOf17 H c sec) (dSeedOf17 H c sec) 42750 8192
      (streamTape25 H false (maskSeedOf17 H c sec) 42750,streamTape25 H true (dSeedOf17 H c sec) 8192) =
    jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
      (maskSeedOf17 H c sec) (dSeedOf17 H c sec) 42750 8192 (jRole39 ρ a) := by
  have mlist : materialBlockReads36s H c sec .maskStream =
      (eval H (streamCode false (maskSeedOf17 H c sec) 21375 initial)).1 := material_mask_list36s H c sec
  have hmask := answerOut_role39 H false (maskSeedOf17 H c sec) 21375 42750 (by omega) (by norm_num) (by norm_num)
    (jRole39 ρ a).1 (by
      intro j hj
      have := (hmaskRole j.val (by rw [mlist]; exact hj)).1
      exact this.symm)
  have hd : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) = none ∨
      SerialSampler.answerOut 16 4096 8192 (streamTape25 H true (dSeedOf17 H c sec) 8192) =
        SerialSampler.answerOut 16 4096 8192 (jRole39 ρ a).2 := by
    by_cases hnone : SerialSampler.answerOut 16 21375 42750 (streamTape25 H false (maskSeedOf17 H c sec) 42750) = none
    · exact Or.inl hnone
    · right
      have dlist := dlist39 H c sec hnone
      exact answerOut_role39 H true (dSeedOf17 H c sec) 4096 8192 (by omega) (by norm_num) (by norm_num)
        (jRole39 ρ a).2 (by
          intro j hj
          have := (hdRole j.val (by rw [dlist]; exact hj)).1
          exact this.symm)
  exact joint_pair39 pivot g base layout words tower (maskSeedOf17 H c sec) (dSeedOf17 H c sec)
    (streamTape25 H false (maskSeedOf17 H c sec) 42750,streamTape25 H true (dSeedOf17 H c sec) 8192)
    (jRole39 ρ a) hmask hd

end JointAttempt

#print axioms joint_attempt39

section ReceiptReached
open ComposeWidths35P ComposeArithmetic24P
variable {C D : Type}

theorem receipt_reached39 (H : Hash) (s : CallInputs21 C D) (n k : Nat) (store : Store) (r : AttemptReceipt21)
    (member : r ∈ (eval H (callCode21 s n k store)).2.attempts) :
    ∃ usedStore : Store, Reached35 H s n k store r.index usedStore ∧
      eval H (attemptCode21 s r.index usedStore) = (r.reads,r.result) := by
  induction n generalizing k store with
  | zero => simp [callCode21,eval] at member
  | succ n ih =>
    simp only [callCode21,eval_bind,record_eval] at member
    generalize ha : eval H (attemptCode21 s k store) = av at member
    cases ho : av.2.outcome with
    | refused why =>
      simp only [ho,eval_bind,eval,prependAttempt21,List.mem_cons] at member
      rcases member with he | ht
      · subst r
        exact ⟨store,Reached35.here n k store,ha⟩
      · obtain ⟨u,hr,hu⟩ := ih (k+1) av.2.store ht
        refine ⟨u,?_,hu⟩
        have refused : (eval H (attemptCode21 s k store)).2.outcome = .refused why := by rw [ha]; exact ho
        have hr' : Reached35 H s n (k+1) (eval H (attemptCode21 s k store)).2.store r.index u := by rw [ha]; exact hr
        exact Reached35.next n k store why r.index u refused hr'
    | terminal why =>
      simp only [ho,eval,terminalCall21,List.mem_singleton] at member
      subst r
      exact ⟨store,Reached35.here n k store,ha⟩
    | published pub =>
      simp only [ho,eval,terminalCall21,List.mem_singleton] at member
      subst r
      exact ⟨store,Reached35.here n k store,ha⟩

end ReceiptReached

#print axioms receipt_reached39

section RecordsRole
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic25P ComposeArithmetic27P ComposeWidths35P
open ComposeArithmetic18P ComposeArithmetic23P LinkModel LinkModelPivot SpecAttemptPivot
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem out_eq39 (G : Glob38 s store sigma ρ) :
    (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (honestCallGuarded21 s store)).2 =
      G.g.out := by
  have e := erase_eval36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (guarded33 s store)
  rw [erase_honest38] at e
  rw [labelled38 s store sigma (DR ρ) G.g G.hg] at e
  exact congrArg Prod.snd e

/-- The J-alignment transport for the receipts of the global role run.  The hypothesis `nat` is the
hash-level conclusion of native_instance27 for the stage of the receipt (it is discharged by that
theorem under ITS public/representation premises, which are not touched here); the conclusion is
the same statement for the role-coordinate received tape `jRole39 ρ a` of the attempt. -/
theorem records_role39 {F E Ch : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E Ch 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (G : Glob38 s store sigma ρ) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (R : ∀ usedStore : Store, Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub →
      ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g) → Prop)
    (nat : ∀ usedStore : Store,
      ∀ q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub,
      ∃ sec, getSecrets (attemptData7 (backbone21 s).data r.index usedStore).coins
          (attemptData7 (backbone21 s).data r.index usedStore).available = .ok sec ∧
        let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
        let ctx := preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data r.index usedStore).variant⟩ sec
        ∃ p, jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
            (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) 42750 8192
            (streamTape25 H false (maskSeedOf17 H ctx sec) 42750,streamTape25 H true (dSeedOf17 H ctx sec) 8192) = some p ∧ R usedStore q p) :
    ∃ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub) (sec : Secrets),
      getSecrets (attemptData7 (backbone21 s).data r.index usedStore).coins
          (attemptData7 (backbone21 s).data r.index usedStore).available = .ok sec ∧
      let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
      let ctx := preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data r.index usedStore).variant⟩ sec
      ∃ p, jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) 42750 8192 (jRole39 ρ r.index) = some p ∧ R usedStore q p := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore,reached,actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hp : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .published pub := by
    rw [actual]; exact published
  obtain ⟨stage⟩ := stages27 H s r.index usedStore pub hp
  have acc : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput)).2.outcome =
      .Accepted stage.ready := stage.accepted
  obtain ⟨sec,ns,raw,hs,hr,hmat,hready⟩ := prelude_material26 H _ s.publicInput stage.ready acc
  let q : MaterialEntry35 H (attemptData7 (backbone21 s).data r.index usedStore) s.publicInput :=
    ⟨sec,ns,hs,hr⟩
  obtain ⟨sec',hs',p,hj,hR⟩ := nat usedStore stage
  have hsec : sec = sec' := (Except.ok.inj (hs.symm.trans hs'))
  subst hsec
  have jr := jrole39 G r.index usedStore reached q
  have ja := joint_attempt39 pivot g base layout words tower H (entryContext35 H _ s.publicInput q) sec ρ r.index
    (fun j hj => (jr j).1 hj) (fun j hj => (jr j).2 hj)
  exact ⟨usedStore,stage,sec,hs,p,ja.symm.trans hj,hR⟩

end RecordsRole

#print axioms out_eq39
#print axioms records_role39

section RecordsInstance
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeObligations26P ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P ComposeWidths35P LinkModel LinkModelPivot
local infix:25 " ≃ₑ " => _root_.Equiv

/-- The records equation at instance23, on the global role run of the fallback guarded call, off
AnswerCollision30 (the hypothesis `G.safe`), with the joint decoder applied to the ROLE coordinates
`jRole39 ρ a` of the receipt's attempt and the retained public/representation premises of
native_instance27 stated, unchanged, for every reached stage.  The challenge in the value equation is
the stage's received challenge (not a function of the transcript-challenge role coordinates). -/
theorem records_value_instance39 {F E : Type} [Field F] [Field E] [Fintype F]
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (ρ : Occurrence33 → State)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    (G : Glob38 s store sigma ρ) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∃ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub) (sec : Secrets),
      getSecrets (attemptData7 (backbone21 s).data r.index usedStore).coins
          (attemptData7 (backbone21 s).data r.index usedStore).available = .ok sec ∧
      let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
      let ctx := preludeContext26 H ⟨s.publicInput,(attemptData7 (backbone21 s).data r.index usedStore).variant⟩ sec
      ∃ p, jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower
          (maskSeedOf17 H ctx sec) (dSeedOf17 H ctx sec) 42750 8192 (jRole39 ρ r.index) = some p ∧
        readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p ∧
        decodeRecords23 g base words rep ext pub =
          ((valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).1.val,
          (valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).2) := by
  refine records_role39 pivot g base layout words tower G r pub member published
    (fun usedStore q p => readySources23 pivot g base layout words tower (restrictReady21 q.ready) = some p ∧
      decodeRecords23 g base words rep ext pub =
        ((valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).1.val,
          (valueT pivot base (ConcreteSources.aSource base 10)
            (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
            (challengeOf22 g rep ext queryPoint foldPoint q.received)
            (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
            (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint q.received)
            (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre) p).2)) ?_
  intro usedStore q
  obtain ⟨sec,a,b,hs,hj,hready,hv⟩ := native_instance27 pivot g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
    (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore pub q installed
    terminalShape w26 addLaw 42750 8192 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre)
    (geometry usedStore q) (chart usedStore q) baseLimb
  exact ⟨sec,hs,(a,b),hj,hready,hv⟩

end RecordsInstance

#print axioms records_value_instance39

section EnvBranch
open ComposeWidths35P
variable {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (publish : PVSim.Causal.Publication → Pi)

/-- The environment-terminal branch of the role-carrier attempt model is the staged environment
terminal: if `environment31` of attempt k (coins, availability bits, the threaded store) is a terminal tag
then the attempt model returns that tag on EVERY role slice. -/
theorem env_branch39 (k : Nat) (tag : Terminal21)
    (henv : environment31 (s.data k).coins (s.data k).available
      (stAt38 s store (dig38 s store sigma) k) = some tag)
    (x : Slice38 s store) :
    attemptF38 s store sigma publish () k x = .inl tag := by
  unfold attemptF38 att31 iaOut38
  obtain ⟨A,hA⟩ := ia_total38 (s := s) (store := store) (sigma := sigma)
    (ρ := rhoT38 s store (fun _ => x)) k (stAt38 s store (dig38 s store sigma) k)
  rw [hA]
  have ao := (attempt_out38 s store sigma (fun _ ra => rhoT38 s store (fun _ => x) ra) 28427056 0 k
    (stAt38 s store (dig38 s store sigma) k) (fun _ => none) A (by intro a ha b hb; cases hb) hA).1
  simp only [ao]
  rcases hg : getSecrets (s.data k).coins (s.data k).available with os | sec
  · simp only [environment31,hg,Option.some.injEq] at henv
    subst henv
    have rej : (eval (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A)
        (preludeProgram14m (attemptData7 (backbone21 s).data k (stAt38 s store (dig38 s store sigma) k)) s.publicInput)).2.outcome =
        .Rejected (if os then .entropyOS else .entropyZero) := by
      rw [preludeProgram14m,preludeCode_eval]
      simp [finiteResult,prelude,hg,finiteOutcome,attemptData7,backbone21]
    have fo := attempt_prelude_rejected31 (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A) s k
      (stAt38 s store (dig38 s store sigma) k) _ rej
    rw [fo]
    cases os <;> rfl
  · simp only [environment31,hg] at henv
    split_ifs at henv with hres
    · cases henv
      have res := outcome_reserved38 s k (stAt38 s store (dig38 s store sigma) k)
        (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A) ⟨sec,hg,hres⟩
      rw [res]

end EnvBranch

#print axioms env_branch39

end PTOP.ComposeFactor39P
end
