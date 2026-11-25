import ComposeStop45P
/- Pass 36 pivot port of lean/ComposeStop46.lean (sha256 02ce85420ecfa2d3): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Stop bound over executed attempts of the global run (job stop2, suffix 46).  NEW file; imports ComposeStop45P
(and through it ComposeInstance43P) only; no existing file edited. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStop46P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeStop45P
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
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv

/-! ### (L1a) the semantic stage stopped at the helper: the two squeeze slots and the helper equation -/
section Semantic46

theorem semantic_helper46 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (stop : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome =
      .stopped (.helper .activePole)) :
    ∃ a v a' v', semSlot40 x H attempt coins store r state prior helper pad enc mask 1 = some (a, v) ∧
      semSlot40 x H attempt coins store r state prior helper pad enc mask 4 = some (a', v') ∧
      (∃ u, a = challengeInput u) ∧ (∃ u, a' = challengeInput u) ∧
      helper (Semantic.sample v) (Semantic.sample v') = .error .activePole := by
  unfold semSlot40
  obtain ⟨a0, a1, a2, hr0, hv0, hs0, hsh0⟩ := step_reads40 x H state 0 0 []
  obtain ⟨b0, b1, b2, hr1, hv1, hs1, hsh1⟩ := step_reads40 x H (eval H (stepCode3 x state 0 0 [])).2.state 1 0 []
  rw [hs0] at hr1 hv1 hs1
  simp only [semanticCode, eval_bind, hr0, hr1, hv0, hv1, hs0, hs1] at stop ⊢
  generalize hH : helper (Semantic.sample (H a1)) (Semantic.sample (H b1)) = hres at stop ⊢
  cases hres with
  | error why =>
    simp only [eval] at stop ⊢
    have hw : why = .activePole := by simpa using stop
    subst hw
    exact ⟨a1, H a1, b1, H b1, by simp, by simp, hsh0, hsh1, hH⟩
  | ok raw =>
    exfalso
    simp only at stop
    generalize hP : pad raw = pres at stop
    cases pres with
    | error e => simp [eval] at stop
    | ok hs =>
      by_cases hlen : hs.length ≠ 1024
      · simp [hlen, eval] at stop
      · by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · simp [hlen, hsum, eval] at stop
        · simp only [hlen, hsum, if_false, eval_bind, eval, List.append_nil] at stop
          simp at stop

end Semantic46

/-! ### (L1b) the finishing map: a helperPole refusal is exactly an accepted prelude and a helper-stopped semantic run -/
section Finish46

theorem finish_helperPole46 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (h : (finishAttempt21 s d pad rs o).outcome = .refused .helperPole) :
    ∃ ready run, (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome =
        .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .stopped (.helper .activePole) := by
  unfold finishAttempt21 at h
  dsimp only at h
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => simp only [ho] at h; cases why <;> simp [preludeFailure21] at h
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho, hr] at h
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => simp [ho, hr, hs, semanticFailure21] at h; cases why <;> simp [preludeFailure21] at h
        | helper why =>
          cases why with
          | activePole => exact ⟨ready, run, rfl, rfl, hs⟩
          | publicError => simp [ho, hr, hs, semanticFailure21] at h
        | padding => simp [ho, hr, hs, semanticFailure21] at h
        | helperLength => simp [ho, hr, hs, semanticFailure21] at h
        | helperSum => simp [ho, hr, hs, semanticFailure21] at h
      | success sem =>
        exfalso
        simp only [ho, hr, hs] at h
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at h
        | sumcheck why => cases why <;> simp [cut] at h
        | equalCirclePoints => simp [cut] at h
        | success =>
          simp only [cut] at h
          cases hop : o.opening with
          | none => simp [hop] at h
          | some op =>
            simp only [hop] at h
            cases ocut : op.cut <;> try (simp [ocut] at h; done)
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc, ocut] at h
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc, hcir, ocut] at h
              | some circ =>
                simp only [hsc, hcir, ocut] at h
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc] at h
                | some c =>
                  simp only [hc] at h
                  unfold postQuery21 at h
                  split_ifs at h <;> simp at h

end Finish46

/-! ### (L1c) the transcript slots of a helperPole attempt -/
section Slots46

theorem helper_slots46 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (hout : (eval H (attemptCode21 s k st)).2.outcome = .refused .helperPole) :
    ∃ a v a' v', (sourceTranscript36s H s k st).1[A40+1]? = some (a, v) ∧
      (sourceTranscript36s H s k st).1[A40+4]? = some (a', v') ∧
      (∃ u, a = challengeInput u) ∧ (∃ u, a' = challengeInput u) ∧
      s.helper (Semantic.sample v) (Semantic.sample v') = .error .activePole := by
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k st) = (body.1, finishAttempt21 s d pad body.1 body.2) :=
    attempt_body26 H s k st
  rw [hb] at hout
  obtain ⟨ready, run, ha, hr, hs⟩ := finish_helperPole46 s d pad body.1 body.2 hout
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum
    b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hr
  simp only [prefixExecution9, eval_bind] at ha hr
  have pre : ∃ ready, (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready := by
    cases ho : (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome with
    | Rejected why => simp [ho, eval] at hr
    | Accepted actual => exact ⟨actual, ho⟩
  obtain ⟨ready, accepted⟩ := pre
  have semantic : (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
      (eval H (preludeProgram14m d s.publicInput)).2.store ready
      (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m d s.publicInput)).2.trace.map EEvent.read ++
        (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m d s.publicInput)).2.trace.length e)))
      s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome = .stopped (.helper .activePole) := by
    have ho : (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted ready := accepted
    simp only [ho, eval_bind, eval] at hr
    exact (congrArg Semantic.Run.outcome (Option.some.inj hr)).trans hs
  have h1 := prefix_accepted_reads36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
    (eval H (preludeProgram14m d s.publicInput)) ready accepted
  obtain ⟨a, v, a', v', e1, e2, s1, s2, hh⟩ := semantic_helper46 s.publicInput H (nonceId d.coins.1) d.coins
    (eval H (preludeProgram14m d s.publicInput)).2.store ready
    (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2) _ s.helper
    (Semantic.applyPadding pad) b.encodeC2 b.maskSum semantic
  have cnt : (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  have T : (sourceTranscript36s H s k st).1 = _ := h1
  refine ⟨a, v, a', v', ?_, ?_, s1, s2, hh⟩
  · rw [T, app_slot40 _ _ A40 1 cnt]; exact e1
  · rw [T, app_slot40 _ _ A40 4 cnt]; exact e2

end Slots46

/-! ### (L1d) the decode through the global role run -/
section Decode46
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- (L1) On an attempt receipt of the global role run on the tape `t` that ends at `refused helperPole`, the native
helper of the instance returns `activePole` at the decoded early challenges (lambda, chi) of the TC slice of that
attempt.  The two slot positions are covered by the call (slot_cover40: they are event labels of G), so this
theorem needs no cover premise.  Premises: the global run `G` (guard, precheck, c2width, collision-free), nothing else. -/
theorem helper_decode46 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .helperPole) :
    s.helper (lambda40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1))
      (chi40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) =
      .error .activePole := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore, reached, actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hout' : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .refused .helperPole := by
    rw [actual]; exact hout
  obtain ⟨a, v, a', v', e1, e2, ⟨u, hu⟩, ⟨u', hu'⟩, hh⟩ := helper_slots46 H s r.index usedStore hout'
  have s0 : sqPrefix40 0 = A40 + 1 := by unfold sqPrefix40; simp
  have s1 : sqPrefix40 1 = A40 + 4 := by unfold sqPrefix40; simp
  have v1 := prefix_value40 G r.index usedStore reached 0 (by omega) (A40+1)
    (by unfold posPrefix40; simp) a v e1 u hu
  have v2 := prefix_value40 G r.index usedStore reached 1 (by omega) (A40+4)
    (by unfold posPrefix40; simp) a' v' e2 u' hu'
  have c1 := slot_cover40 G r.index usedStore reached .prefixTranscript (Or.inl rfl) (A40+1) (a, v) e1
  have c2 := slot_cover40 G r.index usedStore reached .prefixTranscript (Or.inl rfl) (A40+4) (a', v') e2
  have t1 := tc_prefix_pos40 0 (by omega)
  have t2 := tc_prefix_pos40 1 (by omega)
  rw [s0] at t1
  rw [s1] at t2
  have d1 : lambda40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1) =
      Semantic.sample v := by
    unfold lambda40
    rw [s0, tcReader40_eq _ _ _ _ c1 t1, ← rhoT38_tc40 t r.index _ _ c1 t1, v1]
  have d2 : chi40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1) =
      Semantic.sample v' := by
    unfold chi40
    rw [s1, tcReader40_eq _ _ _ _ c2 t2, ← rhoT38_tc40 t r.index _ _ c2 t2, v2]
  rw [d1, d2]
  exact hh

end Decode46

/-! ### (L2) the executed-attempt event and the marginal lemma -/
section Exec46

theorem mass_coord46 {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S] (a : ι) (P : S → Prop) :
    mass (uniform : (ι → S) → ℚ) (fun f => P (f a)) = mass (uniform : S → ℚ) P := by
  rw [mass_card45, mass_card45]
  have hc : (Finset.univ.filter (fun f : ι → S => P (f a))).card =
      (Finset.univ.filter P).card * Fintype.card ({j // j ≠ a} → S) := by
    have ka : ∀ (y : S) (g : {j // j ≠ a} → S),
        (Equiv.piSplitAt a (fun _ : ι => S)).symm (y, g) a = y := by
      intro y g; simp [Equiv.piSplitAt_symm_apply]
    have inner : ∀ g : ({j // j ≠ a} → S), ∑ y : S, (if P y then 1 else 0) = (Finset.univ.filter P).card := by
      intro g; rw [← Finset.card_filter]
    rw [Finset.card_filter, ← Equiv.sum_comp (Equiv.piSplitAt a (fun _ : ι => S)).symm, Fintype.sum_prod_type_right]
    simp only [ka]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Finset.card_filter]
  have h2 : Fintype.card (ι → S) = Fintype.card S * Fintype.card ({j // j ≠ a} → S) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (Equiv.piSplitAt a (fun _ : ι => S))
  have hS : (Fintype.card S : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hG : (Fintype.card ({j // j ≠ a} → S) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hc, h2]
  push_cast
  field_simp

variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

/-- THE NEW FORM.  Attempt j of the call is EXECUTED on the tape t when every earlier attempt of the independent
model attemptF38 refused (retried); the event is the helper-pole / checked cut of attempt j, on its own slice. -/
def ExecStop46 (j : Fin 8) (t : Fin 8 → Slice38 s store) : Prop :=
  (∀ i : Fin 8, i.val < j.val → retry31 (attemptF38 s store sigma publish0 () i.val (t i))) ∧
    StopCut43 s store sigma j.val (t j)

/-- StopBoundExec46: for every attempt j of the call, the mass of the executed stop event OFF the collision event
BadT38 is at most eps. -/
def StopBoundExec46 (eps : ℚ) : Prop :=
  ∀ j : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
    (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t) ≤ eps

/-- The old per-slice form (StopBound43 over the window [0, 8)) implies the new one: the executed event is contained
in the slice event, whose mass is the slice mass by the marginal lemma. -/
theorem old_imp_new46 (eps : ℚ) (old : StopBound43 s store sigma eps 0 8) :
    StopBoundExec46 s store sigma publish0 eps := by
  intro j
  have h := old j.val (Nat.zero_le _) (by have := j.isLt; omega)
  have e := mass_coord46 (S := Slice38 s store) j (fun x => StopCut43 s store sigma j.val x)
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => StopCut43 s store sigma j.val (t j)) :=
        mass_mono _ hw (fun t ht => ht.2.2)
    _ = _ := e
    _ ≤ eps := h

end Exec46

/-! ### (L1e) pointwise: an executed helper-pole attempt off BadT38 is a pole at the decoded challenges -/
section ExecPole46
variable {F : Type} [Field F] [Fintype F] {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

theorem exec_pole_point46 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (j : Fin 8) (t : Fin 8 → Slice38 s store) (nb : ¬ BadT38 s store sigma t)
    (hx : ExecStop46 s store sigma publish0 j t) :
    poleTC45 s store rep pre index variant (t j).1 ∨ CheckedCut45 s store sigma j.val (t j) := by
  rcases stop_split45 s store sigma j.val (t j) hx.2 with hp | hc
  · left
    obtain ⟨g0, hg0⟩ := guarded_total38 s store (fun (_ : Nat) (ra : Occurrence33) => rhoT38 s store t ra) sigma
    have hc' : ¬ CollEv38 (kfn38 s store) g0.evs := fun h => nb ⟨g0, hg0, h⟩
    let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g0, hg0, guard, precheck, c2width, hc'⟩
    have hprev : ∀ i', i' < j.val → ∃ why,
        (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')).outcome =
          .refused why := by
      intro i' hi'
      have hi8 : i' < 8 := by have := j.isLt; omega
      have h1 := hx.1 ⟨i', hi8⟩ hi'
      have e := ia_slice38 s store sigma publish0 t ⟨i', hi8⟩
      unfold iaModel38 at e
      exact retry_att31_43 publish0 _ (Eq.mp (congrArg retry31 e.symm) h1)
    obtain ⟨r, member, hri⟩ := exists_receipt43 G j.val j.isLt hprev
    obtain ⟨hk, hia⟩ := receipts_ia41 G r member
    have hout : r.result.outcome = .refused .helperPole := by
      rw [← hia, hri, iaOut_slice38 s store sigma t j]
      exact hp
    have hh := helper_decode46 t G r member hout
    have e : t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩ = t j :=
      congrArg t (Fin.ext (by rw [hri]; exact Nat.mod_eq_of_lt j.isLt))
    rw [e] at hh
    exact hhelper _ _ hh
  · exact Or.inr hc

end ExecPole46

/-! ### (L2b) the executed stop bound with explicit constants -/
section Bound46
variable {F : Type} [Field F] [Fintype F] {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)

/-- the instance helper (`installed : s = instance23 ...` gives `s.helper = helper23 ...` by rfl) refuses only at a pole -/
theorem helper_pole46 {E : Type} [Field E] (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (hH : s.helper = helper23 pivot g layout rep pre index variant) :
    ∀ lam chi, s.helper lam chi = .error .activePole → ¬ helperClear23 pre index variant (rep lam) (rep chi) := by
  intro lam chi h hc
  rw [hH] at h
  unfold helper23 at h
  rw [if_pos hc] at h
  cases h

theorem stop_bound_exec46 (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClear23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store))
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk) :
    StopBoundExec46 s store sigma publish0 (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  intro j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  have hp : mass (uniform : Slice38 s store → ℚ) (fun x => poleTC45 s store rep pre index variant x.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := pole_mass45 s store rep pre index variant h0 h1
  have hk : mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk := hChk j
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => poleTC45 s store rep pre index variant (t j).1 ∨ CheckedCut45 s store sigma j.val (t j)) :=
        mass_mono _ hw (fun t ht => exec_pole_point46 s store sigma publish0 rep pre index variant hhelper guard
          precheck c2width j t ht.1 ht.2)
    _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => poleTC45 s store rep pre index variant (t j).1) +
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => CheckedCut45 s store sigma j.val (t j)) :=
        mass_union _ hw _ _
    _ = mass (uniform : Slice38 s store → ℚ) (fun x => poleTC45 s store rep pre index variant x.1) +
        mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) := by
        rw [mass_coord46 (S := Slice38 s store) j (fun x => poleTC45 s store rep pre index variant x.1),
          mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)]
    _ ≤ _ := add_le_add hp hk

end Bound46

/-! ### (L3) the interface: the executed stop bound in the K * eps slot of approx_model44 pivot -/
section Interface46
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

/-- Same conclusion as `approx_model44` (ComposeInstance44P), with `bound : StopBound43 ... eps 0 8` replaced by the
executed form `StopBoundExec46` and the whole-call `hmatch` replaced by its per-executed-attempt form `hmatch46`
(the hypothesis of call_congr_reach43 inside call_match43 pivot).  BadT38 is NOT charged again: the stop mass is taken OFF
BadT38, and the collision mass appears only in the lower inequality exactly as in approx_model44. -/
theorem approx_model46 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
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
    (bound : StopBoundExec46 s store sigma publish0 eps)
    (hmatch46 : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt i.val (t i))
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
  let f : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt j
  let gP : Nat → Slice38 s store → Outcome31 Pi := fun j =>
    publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ()
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
  let fN : Nat → Slice38 s store → Outcome31 Pi := fun j => attemptF38 s store sigma publish0 () j
  have hw : ∀ t, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) t := fun _ => by unfold uniform; positivity
  have hK : (CallLawPivot.K : ℚ) = 8 := by norm_num [CallLawPivot.K]
  -- (A) retries transfer from the staged attempts to the native ones, off BadT38
  have trans : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Nat, ∀ hi8 : i ≤ 8,
      (∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩))) →
      ∀ i' (hi' : i' < i), retry31 (fN i' (t ⟨i', by omega⟩)) := by
    intro t nb i
    induction i with
    | zero => intro _ _ i' hi'; omega
    | succ i ih =>
      intro hi8 hpr i' hi'
      have ih' := ih (by omega) (fun i' hi' => hpr i' (by omega))
      have heq : fN i (t ⟨i, by omega⟩) = f i (t ⟨i, by omega⟩) :=
        hmatch46 t nb ⟨i, by omega⟩ (fun i'' hi'' => ih' i''.val hi'')
      by_cases h : i' = i
      · subst h
        exact Eq.mpr (congrArg retry31 heq) (hpr i' (by omega))
      · exact ih' i' (by omega)
  -- (B) native call = staged call off BadT38
  have hnat : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 fN retry31 8 0 t = call31 f retry31 8 0 t := by
    intro t nb
    apply call_congr_reach43 fN f retry31 8 0 t
    intro i hi hpr
    have := hmatch46 t nb ⟨i, hi⟩ (fun i' hi' => by
      have := hpr i'.val hi'
      simpa only [Nat.zero_add] using this)
    simpa only [Nat.zero_add] using this
  -- (C) staged call = public call off BadT38 and off the executed stop event
  have hpub : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) →
      call31 f retry31 8 0 t = call31 gP retry31 8 0 t := by
    intro t nb nE
    apply call_congr_reach43 f gP retry31 8 0 t
    intro i hi hpr
    have hpr' : ∀ i' (hi' : i' < i), retry31 (f i' (t ⟨i', by omega⟩)) := fun i' hi' => by
      have := hpr i' hi'
      simpa only [Nat.zero_add] using this
    have hn := trans t nb i (by omega) hpr'
    have hnot : ¬ StopCut43 s store sigma i (t ⟨i, hi⟩) := fun hs =>
      nE ⟨⟨i, hi⟩, fun i2 hi2 => hn i2.val hi2, hs⟩
    have := staged_off_stop43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt i (t ⟨i, hi⟩) hnot
    simpa only [Nat.zero_add] using this
  -- (D) the baseline is the observation of the public call
  have hbase : baseline = mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (call31 gP retry31 8 0 t))) := by
    have laws : (fun j => push (uniform : Slice38 s store → ℚ) (gP j)) =
        (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
          (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
          (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
          (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
          (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ()) := by
      funext j
      exact attempt_public_law32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt) aTyped degree balanced
        (env42 s store sigma j) (gates42 s store) ()
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid
    have e1 := call_product31 gP retry31 8 0
    rw [laws] at e1
    show mass (callLaw31 _ retry31 8 0) _ = _
    rw [← e1]
    exact push_event _ _ _
  -- (E) the executed stop event off BadT38 has mass at most 8 eps
  have hE : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) ≤ 8 * eps := by
    calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ∃ j : Fin 8, ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t) :=
          mass_mono _ hw (fun t ht => by obtain ⟨hb, j, hj⟩ := ht; exact ⟨j, hb, hj⟩)
      _ ≤ ∑ j : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t) :=
          mass_exists_le _ hw _
      _ ≤ ∑ _j : Fin 8, eps := Finset.sum_le_sum (fun j _ => bound j)
      _ = 8 * eps := by simp
  have hN : ∀ t, modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t) =
      modelOutput31 (call31 fN retry31 8 0 t) := fun t => rfl
  have hEq : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      (¬ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t) →
      call31 fN retry31 8 0 t = call31 gP retry31 8 0 t := fun t nb nE =>
    (hnat t nb).trans (hpub t nb nE)
  rw [hK]
  constructor
  · rw [hbase]
    calc _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (observe (modelOutput31 (call31 gP retry31 8 0 t))) ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)) := by
          refine mass_mono _ hw (fun t ht => ?_)
          by_cases hE' : ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t
          · exact Or.inr ⟨ht.2, hE'⟩
          · left
            have := hEq t ht.2 hE'
            have h1 := ht.1
            rw [hN t, this] at h1
            exact h1
      _ ≤ _ + _ := mass_union _ hw _ _
      _ ≤ _ := by linarith
  · rw [hbase]
    have h2 : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (call31 gP retry31 8 0 t))) ≤
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => (observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
            ¬ BadT38 s store sigma t) ∨ BadT38 s store sigma t ∨
            (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)) := by
      refine mass_mono _ hw (fun t ht => ?_)
      by_cases hb : BadT38 s store sigma t
      · exact Or.inr (Or.inl hb)
      · by_cases hE' : ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t
        · exact Or.inr (Or.inr ⟨hb, hE'⟩)
        · left
          refine ⟨?_, hb⟩
          rw [hN t, hEq t hb hE']
          exact ht
    have h3 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t)
      (fun t => BadT38 s store sigma t ∨
        (¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t))
    have h4 := mass_union (uniform : (Fin 8 → Slice38 s store) → ℚ) hw
      (fun t => BadT38 s store sigma t)
      (fun t => ¬ BadT38 s store sigma t ∧ ∃ j : Fin 8, ExecStop46 s store sigma publish0 j t)
    linarith

end Interface46

/-! ### (L4) numerics and the restated bound -/
section Final46

theorem fibre45_value46 : fibre45 = 5444517880876220229045745149051146347265 := by
  unfold fibre45; norm_num

theorem pole_exact46 : (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ)) =
    (4096 * 5444517880876220229045745149051146347265 : ℚ) / 2^256 := by
  rw [fibre45_value46]; norm_num

/-- the attempt count K = 8 times the per-attempt pole constant lies in [2^-109, 2^-109 + 2^-137] -/
theorem total_numeric46 :
    (1 : ℚ) / 2^109 ≤ 8 * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ)) ∧
    8 * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ)) ≤ 1 / 2^109 + 1 / 2^137 := by
  obtain ⟨h1, h2⟩ := pole_const_numeric45
  have e1 : (1 : ℚ) / 2^109 = 8 * (1 / 2^112) := by norm_num
  have e2 : (1 : ℚ) / 2^137 = 8 * (1 / 2^140) := by norm_num
  constructor <;> linarith

end Final46

/-! ### (L5) attachment of `hmatch46` to the premises of call_match_offBad43 pivot -/
section Match46
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

set_option maxRecDepth 16384 in
/-- `hmatch46` of approx_model46, from the premises of call_match_offBad43 (the call-level match off BadT38).  The proof
is the body of call_match43 pivot at ONE executed attempt: exists_receipt43 gives the receipt of the executed attempt i in
the collision-free global run G, and staged_match43 pivot gives the equality at that receipt. -/
theorem hmatch46_inst {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (det : PubDet42 g base words rep ext s store sigma)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t → ∀ i : Fin 8,
      (∀ i' : Fin 8, i'.val < i.val → retry31 (attemptF38 s store sigma publish0 () i'.val (t i'))) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt i.val (t i) := by
  intro t nb i hpre'
  obtain ⟨g0, hg0⟩ := guarded_total38 s store (DR (rhoT38 s store t)) sigma
  have hc : ¬ CollEv38 (kfn38 s store) g0.evs := fun hc => nb ⟨g0, hg0, hc⟩
  let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g0, hg0, guard, precheck, c2width, hc⟩
  have hprev : ∀ i', i' < i.val → ∃ why,
      (iaOut38 s store sigma (rhoT38 s store t) i' (stAt38 s store (dig38 s store sigma) i')).outcome =
        .refused why := by
    intro i' hi'
    have hi8 : i' < 8 := by have := i.isLt; omega
    have h1 := hpre' ⟨i', hi8⟩ hi'
    have e := ia_slice38 s store sigma publish0 t ⟨i', hi8⟩
    unfold iaModel38 at e
    exact retry_att31_43 publish0 _ (Eq.mp (congrArg retry31 e.symm) h1)
  obtain ⟨r, member, hri⟩ := exists_receipt43 G i.val i.isLt hprev
  obtain ⟨hk, heq⟩ := staged_match43 pivot s store sigma g base words rep ext layout tower pre index variant terminal
    allocateWeights allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
    guard4 installed publish0 dflt det t G r member terminalShape w26 addLaw hpre
    (fun pub h => geometry t G r member pub h) (fun pub h => chart t G r member pub h) baseLimb
  have key : ∀ (m : Nat) (hm : m < 8), m = i.val →
      attemptF38 s store sigma publish0 () m (t ⟨m,hm⟩) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt m (t ⟨m,hm⟩) →
      attemptF38 s store sigma publish0 () i.val (t i) =
        stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt i.val (t i) := by
    intro m hm e h
    have : (⟨m, hm⟩ : Fin 8) = i := Fin.ext e
    subst this
    exact h
  exact key r.index hk hri heq

end Match46

/-! ### (L6) the final plug: eps = pole constant + L3 in the K * eps slot -/
section Plug46
open ComposeArithmetic24P ComposeArithmetic25P ComposeArithmetic27P

theorem stop_final46 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)
    (det : PubDet42 g base words rep ext s store sigma)
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t)),
      ∀ r ∈ G.g.out.attempts, ∀ pub, r.result.outcome = .published pub →
      ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x)
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (balanced : ∀ p q, Nat.card {t // joint42 pivot g base words layout tower s store t = some p} =
      Nat.card {t // joint42 pivot g base words layout tower s store t = some q})
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    -- L4 (named, as before)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store))
    -- L3 (named, as before): per-slice mass of the checked terminals
    (epsChk : ℚ)
    (hChk : ∀ j : Fin 8, mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk)
    (observe : Observation31 Pi → Prop) :
    let baseline := mass (callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
        retry31 8 0) (fun z => observe (modelOutput31 z))
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤
      baseline + CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) ∧
    baseline ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) +
      CallLawPivot.K*(((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + epsChk) := by
  have hH : s.helper = helper23 pivot g layout rep pre index variant := by rw [installed]; rfl
  have bound := stop_bound_exec46 s store sigma publish0 rep pre index variant
    (helper_pole46 pivot s g layout rep pre index variant hH) guard precheck c2width h0 h1 epsChk hChk
  exact approx_model46 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
    s store sigma publish0 dflt aTyped degree balanced _ valid bound
    (hmatch46_inst pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
      allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
      publish0 dflt det guard precheck c2width terminalShape w26 addLaw hpre geometry chart baseLimb) observe

end Plug46

end PTOP.ComposeStop46P

#print axioms PTOP.ComposeStop46P.semantic_helper46
#print axioms PTOP.ComposeStop46P.finish_helperPole46
#print axioms PTOP.ComposeStop46P.helper_slots46
#print axioms PTOP.ComposeStop46P.helper_decode46
#print axioms PTOP.ComposeStop46P.mass_coord46
#print axioms PTOP.ComposeStop46P.old_imp_new46
#print axioms PTOP.ComposeStop46P.exec_pole_point46
#print axioms PTOP.ComposeStop46P.helper_pole46
#print axioms PTOP.ComposeStop46P.stop_bound_exec46
#print axioms PTOP.ComposeStop46P.approx_model46
#print axioms PTOP.ComposeStop46P.fibre45_value46
#print axioms PTOP.ComposeStop46P.pole_exact46
#print axioms PTOP.ComposeStop46P.total_numeric46
#print axioms PTOP.ComposeStop46P.hmatch46_inst
#print axioms PTOP.ComposeStop46P.stop_final46
