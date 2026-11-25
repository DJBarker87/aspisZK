import ComposeInstance44P
import CausalFoldedAttach11
/- Pass 36 pivot port of lean/ComposeReadback47.lean (sha256 2a4a42e1fdb2dde8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-second pass: publication readback (ComposeReadback47P).
NEW file; imports ComposeInstance44P only; no existing file edited.
(1) EntersMaterial44 is a THEOREM about the call's publication: an entropy / reservation outcome of attempt 0 is a
    terminal, so a publishing call has environment31 = none at attempt 0; the consumer statement approx_model47 pivot no
    longer takes `balanced` or EntersMaterial44 (case split on EntersMaterial44; the other case is a constant call).
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback47P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P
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
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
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
local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-! ### (1) a publishing call enters the material -/
section Enters47

theorem callLaw_const47 {Pi : Type} [Fintype Pi] (w : Nat → Outcome31 Pi → ℚ) (tag : Terminal21)
    (h0 : w 0 = fun o => indicator (Sum.inl tag = o)) (n : Nat) :
    callLaw31 w retry31 (n+1) 0 =
      fun z => indicator (z = some ((0 : Fin (n+1)), (Sum.inl tag : Outcome31 Pi))) := by
  have hrho : rho (w 0) retry31 = 0 := by
    unfold rho mass
    apply Finset.sum_eq_zero
    intro o _
    split_ifs with h
    · rw [h0]
      cases o with
      | inl a => simp [retry31] at h
      | inr x => cases x <;> simp [indicator]
    · rfl
  funext z
  cases z with
  | none => simp [callLaw31, hrho, indicator]
  | some p =>
    obtain ⟨i, o⟩ := p
    simp only [callLaw31]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
      by_cases hr : retry31 o
      · cases o with
        | inl a => simp [retry31] at hr
        | inr x => cases x <;> simp [retry31, indicator] at hr ⊢
      · simp only [hr, if_false, h0, indicator]
        simp only [eq_comm (a := Sum.inl tag)]
        simp [eq_comm]
    · intro j
      simp only [Fin.cases_succ, hrho, zero_mul, indicator]
      simp [Fin.succ_ne_zero]

theorem push_const47 {X O : Type} [Fintype X] [Nonempty X] (f : X → O) (o0 : O) (h : ∀ x, f x = o0) :
    push (uniform : X → ℚ) f = fun z => indicator (z = o0) := by
  funext z
  unfold push
  rw [mass_uniform_average]
  simp only [h, indicator]
  by_cases hz : o0 = z
  · simp [hz, average_const]
  · have hz' : ¬ z = o0 := fun h => hz h.symm
    simp [hz, hz', average_const]

theorem near_refl47 {X : Type} [Fintype X] (w : X → ℚ) (a : ℚ) (ha : 0 ≤ a) : Near w w a := by
  intro e
  simpa using ha

section Attempt47
variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- Under an environment terminal the attempt law is the point mass at that terminal, with no sampler balance. -/
theorem attemptLaw_env47
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped → terminalDegree terminal (issued c))
    (W : C → Columns F n) (hW : ∀ c, W c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (e : Environment32 PC) (g : Gates32 C) (pc : PC) (tag : Terminal21) (he : e.prelude pc = some tag) :
    attemptLaw32 pivot base aSource bSource terminal bTyped issued cOf joint publish e g pc =
      fun o => indicator (Sum.inl tag = o) := by
  funext o
  unfold attemptLaw32
  have hr : ∀ (c : C) (r : TR) (x : Option (Option (C × (URecord F nq × V F E n m nq)))),
      render32 e g publish pc c r x = Sum.inl tag := by
    intro c r x
    simp [render32, he]
  have hE : ∀ (c : C) (k : ℚ), expect (publicLawT pivot base aSource bSource terminal bTyped issued
      (fun d => if d = c then 1 else 0)) (fun _ => k) = k := by
    intro c k
    have h := field_expect32 pivot base aSource bSource terminal bTyped issued aTyped degree W hW valid c (fun _ => k)
    rw [← h]
    exact average_const k
  simp only [hr, hE]
  have hc : ∀ a : ℚ, a * indicator (Sum.inl tag = o) + (1 - a) * indicator (Sum.inl tag = o) =
      indicator (Sum.inl tag = o) := by
    intro a; ring
  simp only [hc, average_const]

end Attempt47

section Inst47
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} [Fintype Pi]
  (publish0 : PVSim.Causal.Publication → Pi) (dflt : Pi)

/-- The public baseline law of the instance call. -/
def baseLaw47 : CallLawPivot.Publication (Outcome31 Pi) 8 → ℚ :=
  callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
    retry31 8 0

theorem env0_47 : (env42 s store sigma 0).prelude () = environment31 (s.data 0).coins (s.data 0).available store := rfl

/-- If attempt 0 hits an entropy / reservation terminal, EVERY tape yields that terminal as the whole call. -/
theorem call_env_const47 (tag : Terminal21)
    (he : environment31 (s.data 0).coins (s.data 0).available store = some tag)
    (t : Fin 8 → Slice38 s store) :
    instCall44 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt t = some (0, Sum.inl tag) := by
  unfold instCall44 stagedCall32
  have h0 : stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt)
        (env42 s store sigma 0) (gates42 s store) ()
        (arith42 s store sigma 0 (F := F) (n := 10))
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) (t 0) = Sum.inl tag := by
    simp only [stagedAttempt32, env0_47, he, Option.elim_some]
  exact call_terminal31 (fun j x => stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
        (publish42 g base words rep ext s store sigma publish0 dflt)
        (env42 s store sigma j) (gates42 s store) ()
        (arith42 s store sigma j (F := F) (n := 10))
        (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
        (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x) 7 0 t tag h0

/-- THE READBACK OF ENTRY: a call that publishes (model output a publication) entered the material. -/
theorem publishing_enters47 (t : Fin 8 → Slice38 s store) (i : Fin 8) (p : Pi)
    (hpub : modelOutput31 (instCall44 pivot g base words rep ext layout tower pre index variant terminal queryPoint
      foldPoint hpre s store sigma publish0 dflt t) = Sum.inr (some (i, p))) :
    EntersMaterial44 s store := by
  unfold EntersMaterial44
  cases hv : environment31 (s.data 0).coins (s.data 0).available store with
  | none => rfl
  | some tag =>
    rw [call_env_const47 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 dflt tag hv t] at hpub
    simp [modelOutput31] at hpub

/-- In the non-entering case the instance call law equals the public baseline law (both the point mass). -/
theorem near_noEnter47
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (valid : CausalWitness20P.valid20 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store))
    (tag : Terminal21)
    (he : environment31 (s.data 0).coins (s.data 0).available store = some tag) :
    push (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (instCall44 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
        s store sigma publish0 dflt) =
    baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt := by
  have hlaw := attemptLaw_env47 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) aTyped degree
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) valid
    (env42 s store sigma 0) (gates42 s store) () tag (by rw [env0_47]; exact he)
  unfold baseLaw47
  have e8 : callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
    retry31 8 0 =
    callLaw31 (fun j => attemptLaw32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (publish42 g base words rep ext s store sigma publish0 dflt) (env42 s store sigma j) (gates42 s store) ())
    retry31 (7+1) 0 := rfl
  rw [e8, callLaw_const47 _ tag hlaw 7]
  exact push_const47 _ _ (fun t => call_env_const47 pivot g base words rep ext layout tower pre index variant terminal
    queryPoint foldPoint hpre s store sigma publish0 dflt tag he t)

/-- The tail of approx_model44, from a Near statement for the instance call. -/
theorem approx_tail47
    (eps : ℚ)
    (h2 : Near (push (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (instCall44 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
          s store sigma publish0 dflt))
      (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
      (((8:Nat):ℚ)*eps))
    (hmatch : ∀ t : Fin 8 → Slice38 s store, ¬ BadT38 s store sigma t →
      call31 (attemptF38 s store sigma publish0 ()) retry31 8 0 t =
      call31 (fun j => stagedInst42 pivot g base words rep ext layout tower pre index variant terminal queryPoint
        foldPoint hpre s store sigma publish0 dflt j) retry31 8 0 t)
    (observe : Observation31 Pi → Prop) :
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤
      mass (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
        (fun z => observe (modelOutput31 z)) + CallLawPivot.K*eps ∧
    mass (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
        (fun z => observe (modelOutput31 z)) ≤
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
          ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  have hh := h2 (fun z => observe (modelOutput31 z))
  rw [push_event] at hh
  have hK : (CallLawPivot.K : ℚ) = ((8:Nat):ℚ) := by norm_num [CallLawPivot.K]
  have hu : ∀ x : Fin 8 → Slice38 s store, 0 ≤ (uniform : (Fin 8 → Slice38 s store) → ℚ) x := fun _ => by
    unfold uniform; positivity
  obtain ⟨h2a, h2b⟩ := abs_le.mp hh
  have := killed_pair44 (uniform : (Fin 8 → Slice38 s store) → ℚ) hu
    (fun t => modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t))
    (fun t => modelOutput31 (instCall44 pivot g base words rep ext layout tower pre index variant terminal
      queryPoint foldPoint hpre s store sigma publish0 dflt t))
    (BadT38 s store sigma) (fun t nb => congrArg modelOutput31 (hmatch t nb)) observe
    (mass (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
        (fun z => observe (modelOutput31 z))) (((8:Nat):ℚ)*eps)
    (by linarith) (by linarith)
  rw [hK]
  exact this

/-- approx_model44 WITHOUT the `balanced` premise and without EntersMaterial44: the premises are those of
approx_model44 pivot except `balanced`, plus the retained public precheck `hprecheck`.  Case split: if attempt 0 passes
the entropy and reservation tests, balanced is joint42_balanced44 pivot; otherwise attempt 0 is a terminal on every tape
and the call and its public law are both the point mass at that terminal (near_noEnter47 pivot, no sampler balance). -/
theorem approx_model47
    (aTyped : ∀ a, ConcreteSources.aSource base 10 a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c))
    (hprecheck : publicPrecheck21 s = true)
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
    mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
      (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
        ¬ BadT38 s store sigma t) ≤
      mass (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
        (fun z => observe (modelOutput31 z)) + CallLawPivot.K*eps ∧
    mass (baseLaw47 pivot g base words rep ext layout tower terminal queryPoint foldPoint s store sigma publish0 dflt)
        (fun z => observe (modelOutput31 z)) ≤
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => observe (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish0) () CallLawPivot.K 0 t)) ∧
          ¬ BadT38 s store sigma t) +
      mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (BadT38 s store sigma) + CallLawPivot.K*eps := by
  refine approx_tail47 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
    s store sigma publish0 dflt eps ?_ hmatch observe
  by_cases hent : EntersMaterial44 s store
  · exact call_near_inst43 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
      hpre s store sigma publish0 dflt aTyped degree
      (joint42_balanced44 pivot s store g base words layout tower hprecheck hent) eps valid 8 0 bound
  · cases hv : environment31 (s.data 0).coins (s.data 0).available store with
    | none => exact absurd hv hent
    | some tag =>
      have heps : 0 ≤ eps := by
        have h0 := bound 0 le_rfl (by omega)
        have hz : 0 ≤ mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
            (TRIndex33 (guarded33 s store) → State) → ℚ) (fun x => StopCut43 s store sigma 0 x) :=
          mass_nonneg _ (fun _ => by unfold uniform; positivity) _
        linarith
      rw [near_noEnter47 pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint
        hpre s store sigma publish0 dflt aTyped degree valid tag hv]
      exact near_refl47 _ _ (by positivity)

#print axioms publishing_enters47
#print axioms near_noEnter47
#print axioms approx_tail47
#print axioms approx_model47

end Inst47

end Enters47

/-! ### (2) value lemmas: the C2 forest -/
section Values47

theorem semantic_success_reads47 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (sem : Semantic.Success)
    (hsucc : (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome =
      .success sem) :
    ∃ hs, hs = sem.helper ∧
      (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).1 =
        (eval H (rowsCode3 x (fun _ => (0,[])) 0 2 state)).1 ++
        (eval H (c2Code3 x (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).1 ++
        (eval H (rowsCode3 x (Semantic.payloads
          (eval H (c2Code3 x (Semantic.c2Input attempt r hs (fun _ => enc (restrictReady r))) 18)).2.1
          (mask (restrictReady r) hs)) 2 13 (stateAfterTwo36s x H state))).1 := by
  revert hsucc
  simp only [semanticCode,eval_bind,stepCode3_eval]
  split
  · simp only [eval]; intro h; cases h
  · split
    · simp only [eval]; intro h; cases h
    · split
      · simp only [eval]; intro h; cases h
      · split
        · simp only [eval]; intro h; cases h
        · rename_i hs hpad hlen hsum
          intro hh
          simp only [eval_bind, eval] at hh
          injection hh with hh'
          subst hh'
          refine ⟨hs, rfl, ?_⟩
          rw [rows_two_trace35]
          simp only [stateAfterTwo36s,rows_two_state35,eval_bind,eval,stepCode3_eval,List.append_nil,List.append_assoc]

theorem c2_slot47 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub)
    (m : Nat) (hm : m < PModel.offset 18 19) :
    ∃ hs, hs = q.sem.helper ∧ ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ m = PModel.offset 18 l + idx ∧
      (sourceTranscript36s H s k st).1[2*2^18+6+m]? =
        some (nativeTreeAddress36s s.publicInput H
          (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
            (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) .c2 l idx,
          PModel.foldRow s.publicInput (Semantic.c2Hash H)
            (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
              (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) l idx) := by
  have accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome =
      .Accepted q.ready := q.accepted
  have hsem : (eval H (prefixSemantic36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.helper
      (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
      (backbone21 s).encodeC2 (backbone21 s).maskSum
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) q.ready)).2.outcome =
      .success q.sem := q.semantic
  unfold prefixSemantic36s at hsem
  obtain ⟨hs, hhs, hreads⟩ := semantic_success_reads47 _ _ _ _ _ _ _ _ _ _ _ _ _ hsem
  refine ⟨hs, hhs, ?_⟩
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) q.ready accepted
  have hT : (sourceTranscript36s H s k st).1 = _ := T
  obtain ⟨l, lb, idx, ib, same, slot⟩ := native_tree_ordinal36s s.publicInput H
    (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
      (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) .c2 18 m hm
  refine ⟨l, lb, idx, ib, same, ?_⟩
  rw [hT]
  have lenTree : (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
      q.ready) 18)).1.length = 2*2^18 := by
    rw [c1_full_count36s, height18_count36s]
  have e1 : 2*2^18+6+m = (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1)
      q.ready) 18)).1.length + (6+m) := by rw [lenTree]; omega
  rw [e1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hreads]
  have cnt := native_tree_count36s s.publicInput H
    (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
      (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) .c2 18
  have two := two_rows_count36s s.publicInput H (lastState3 (eval H (treeCode s.publicInput
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18)).2)
  rw [List.getElem?_append_left (by simp only [List.length_append]; rw [two]; change _ < 6 + (eval H (nativeTreeCode36s _ _ 18 .c2)).1.length; rw [cnt]; have e19 : PModel.offset 18 (18+1) = PModel.offset 18 19 := rfl; omega),
    List.getElem?_append_right (by rw [two]; omega), two, show 6 + m - 6 = m by omega]
  exact slot


theorem site_c2_inj47 (b0 : Block33) (i0 m : Nat) (hm : m < PModel.offset 18 19)
    (h : site33 b0 i0 = site33 .prefixTranscript (2*2^18+6+m)) :
    b0 = .prefixTranscript ∧ i0 = 2*2^18+6+m := by
  rw [prefix_c2_site36s m hm] at h
  have count := height18_count36s
  generalize hN : (2^18 : Nat) = n at *
  cases b0 <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

theorem c2_value47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (m : Nat) (hm : m < PModel.offset 18 19) :
    ∃ hs, hs = q.sem.helper ∧ ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ m = PModel.offset 18 l + idx ∧
      PModel.foldRow s.publicInput (Semantic.c2Hash (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
        (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
          (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) l idx =
      ρ (k, .prefixTranscript, 2*2^18+6+m) := by
  obtain ⟨hs, hhs, l, lb, idx, ib, same, slot⟩ := c2_slot47 _ s k st pub q m hm
  refine ⟨hs, hhs, l, lb, idx, ib, same, ?_⟩
  have hs' : site33 .prefixTranscript (2*2^18+6+m) = treeSite33 1 m := prefix_c2_site36s m hm
  have h1 : site33 .prefixTranscript (2*2^18+6+m) ≠ .statement := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have h2 : site33 .prefixTranscript (2*2^18+6+m) ≠ .precommit := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .prefixTranscript (2*2^18+6+m) →
      e0.ra.1.2 = (.prefixTranscript, 2*2^18+6+m) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_c2_inj47 _ _ m hm h
    exact Prod.ext c1 c2
  cases l with
  | zero =>
    have hw : ((Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).payload idx).length + 34 =
        length35 s.publicInput.pubBytes.length .c2 := by
      change ((backbone21 s).encodeC2 (restrictReady q.ready) hs idx).length + 34 = 162
      rw [G.c2width]
    have sh := leaf_shape35 s.publicInput.pubBytes.length .c2
      ((Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).payload idx)
      ((Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready hs
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).salt idx) (Or.inr (Or.inl rfl)) hw
    have e : (if Kind35.c2 = Kind35.c1 then (0x71 : Fin 256) else if Kind35.c2 = Kind35.c2 then 0xf1 else 0x72) = 0xf1 := by
      decide
    rw [e] at sh
    exact tc_slot_value40b G k st reached .prefixTranscript (Or.inl rfl) _ _ _ slot .c2 sh (by decide) h1 h2 uniq
  | succ l' =>
    exact tc_slot_value40b G k st reached .prefixTranscript (Or.inl rfl) _ _ _ slot .parent
      (parent_shape35 _ _ _) (by decide) h1 h2 uniq

#print axioms c2_slot47
#print axioms c2_value47

/-- The closed form of a successful opening, with the folded builder input exposed field by field. -/
theorem closed_opening_input47 {C : Type} (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (variant : Fin 256) (state : State) (attempt : Nat)
    (ctx : Context) (seed : State)
    (hs : (closedOpening6 a m x H variant state attempt ctx seed).cut = .success) :
    let op := closedOpening6 a m x H variant state attempt ctx seed
    ∃ (d : PModel.Input) (word : Vector5 (2^18)),
      op.tree = foldedEvents6 x H d 18 ∧
      (∀ i, d.payload i = (foldedPayload5 a word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) ∧
      op.start.length = 1 ∧ op.first.length = 3 ∧ op.saltReads.length = 2*2^18 ∧
      op.saltReads = reads H (saltTrace H ctx seed 0x72) := by
  unfold closedOpening6 at hs ⊢
  try dsimp only at hs ⊢
  split at hs
  · simp_all [emptyOpening6]
  · try simp_all only [ite_false]
    try dsimp only at hs ⊢
    split at hs
    · simp_all
    · try simp_all only
      try dsimp only at hs ⊢
      split at hs
      · simp_all
      · try simp_all only
        try dsimp only at hs ⊢
        split at hs
        · simp_all
        · try simp_all only
          refine ⟨_,‹Vector5 (2 ^ 18)›,rfl,fun i => rfl,?_,?_,?_,?_,trivial⟩
          · intro i hi
            simp only [answerAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
          · rfl
          · rfl
          · simp only [reads,List.length_map,saltTrace_length3]

#print axioms closed_opening_input47

theorem opening_block47 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State)
      (before after : List (Bytes × State)),
      before.length = 10 + 2*2^18 ∧
      (sourceOpening36s H s k st).1 = before ++ (eval H (foldedTreeCode6 s.publicInput d 18)).1 ++ after ∧
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer H (saltFrame H ctx seed 0x72 i)) ∧
      (∀ j, j < 2*2^18 → before[10+j]? = (eval H (saltsCode ctx seed 0x72 (List.range (2^18)))).1[j]?) := by
  obtain ⟨m, ctx, seed, st', hm, hop⟩ := body_opening26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.op q.opening
  have hre : (sourceOpening36s H s k st).1 =
      (eval H (openingCode (backbone21 s).arith5 m s.publicInput (attemptData7 (backbone21 s).data k st).variant
        st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed)).1 := by
    unfold sourceOpening36s
    have hm' : openingMaterial6 (attemptData7 (backbone21 s).data k st) s.publicInput (sourcePrefix435 H s k st).1
        s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
        (backbone21 s).encodeC2 (backbone21 s).maskSum (sourcePrefix435 H s k st).2 =
        some (m, ctx, seed, st') := hm
    simp only [afterPrefix6, hm', eval_bind, eval, List.append_nil]
  have ev := openingCode_eval (backbone21 s).arith5 m s.publicInput H
    (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed
  have hq : q.op = closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed :=
    hop.trans (congrArg Prod.snd ev)
  have hcut : (closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
      st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed).cut = .success := by
    rw [← hq]; exact q.op_cut
  obtain ⟨d, word, htree, hpay, hsalt, hstart, hfirst, hsl, hsr⟩ := closed_opening_input47 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed hcut
  generalize hO : closedOpening6 (backbone21 s).arith5 m s.publicInput H (attemptData7 (backbone21 s).data k st).variant
    st' (nonceId (attemptData7 (backbone21 s).data k st).coins.1) ctx seed = op at htree hstart hfirst hsl hsr ev hq hcut
  have hf : ∀ bs : List Block5, (bs.flatMap Block5.reads).length = 3*bs.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.flatMap_cons,List.length_append,blockReads5_length,List.length_cons]; omega
  have hlen : (op.start ++ op.first.flatMap Block5.reads ++ op.saltReads).length = 10 + 2*2^18 := by
    simp only [List.length_append, hf, hstart, hfirst, hsl]
  refine ⟨d, word, ctx, seed, op.start ++ op.first.flatMap Block5.reads ++ op.saltReads,
    (op.second.map Block5.reads).getD [] ++ (op.queries.map QueryReceipt5.reads).getD [] ++
      (op.rho.map Block5.reads).getD [], hlen, ?_, hpay, hsalt, ?_⟩
  · have ft : (eval H (foldedTreeCode6 s.publicInput d 18)).1 =
        sreads s.publicInput (foldedEvents6 s.publicInput H d 18) := by
      rw [foldedTreeCode6_eval]
    have hrd : op.reads s.publicInput = (op.start ++ op.first.flatMap Block5.reads ++ op.saltReads) ++
        sreads s.publicInput op.tree ++ ((op.second.map Block5.reads).getD [] ++
          (op.queries.map QueryReceipt5.reads).getD [] ++ (op.rho.map Block5.reads).getD []) := by
      unfold OpeningResult6.reads
      simp only [List.append_assoc]
    have h1 := congrArg Prod.fst ev
    dsimp only at h1
    rw [hre, h1, hrd, htree, ft]
  · intro j hj
    rw [List.getElem?_append_right (by rw [List.length_append, hf, hstart, hfirst]; omega)]
    have e : 10 + j - (op.start ++ op.first.flatMap Block5.reads).length = j := by
      rw [List.length_append, hf, hstart, hfirst]; omega
    rw [e, hsr]
    simp only [saltsCode_eval]
    rfl

#print axioms opening_block47

theorem site_open_tree_inj47 (b0 : Block33) (i0 m : Nat) (hm : m < PModel.offset 18 19)
    (h : site33 b0 i0 = site33 .opening (10+2*2^18+m)) :
    b0 = .opening ∧ i0 = 10+2*2^18+m := by
  rw [opening_tree_site36s m hm] at h
  have count := height18_count36s
  generalize hN : (2^18 : Nat) = n at *
  cases b0 <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

theorem site_open_salt_inj47 (b0 : Block33) (i0 j : Nat) (hj : j < 2*2^18) (hodd : j % 2 = 1)
    (h : site33 b0 i0 = site33 .opening (10+j)) :
    b0 = .opening ∧ i0 = 10+j := by
  have hs : site33 .opening (10+j) = Site33.salt 2 (j/2) := by
    have count := height18_count36s
    simp only [site33, openingSite33, saltSite33]
    have positive : 0 < (2^18 : Nat) := by positivity
    generalize hN : (2^18 : Nat) = n at *
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    congr 1 <;> omega
  rw [hs] at h
  have count := height18_count36s
  generalize hN : (2^18 : Nat) = n at *
  cases b0 <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

#print axioms site_open_tree_inj47
#print axioms site_open_salt_inj47

theorem folded_value47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (m : Nat) (hm : m < PModel.offset 18 19) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State),
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      (∀ i, i < 2^18 → d.salt i = answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) ctx seed 0x72 i)) ∧
      ∃ l, l ≤ 18 ∧ ∃ idx, idx < PModel.width 18 l ∧ m = PModel.offset 18 l + idx ∧
        PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
          d l idx = ρ (k, .opening, 10+2*2^18+m) := by
  obtain ⟨d, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, _⟩ := opening_block47 _ s k st pub q
  refine ⟨d, word, ctx, seed, hpay, hsalt, ?_⟩
  obtain ⟨l, lb, idx, ib, same, slot0⟩ := native_tree_ordinal36s s.publicInput
    (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded 18 m hm
  refine ⟨l, lb, idx, ib, same, ?_⟩
  have slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st
      .opening)[10+2*2^18+m]? = some (nativeTreeAddress36s s.publicInput
        (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded l idx,
      PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma))
        d l idx) := by
    change (sourceOpening36s _ s k st).1[10+2*2^18+m]? = _
    rw [hreads, List.getElem?_append_left (by
      rw [List.length_append]
      have cnt := native_tree_count36s s.publicInput (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        d .folded 18
      change _ < before.length + (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length
      rw [hlen]
      have : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (foldedTreeCode6 s.publicInput d 18)).1.length
          = PModel.offset 18 (18+1) := cnt
      have e19 : PModel.offset 18 (18+1) = PModel.offset 18 19 := rfl
      omega), List.getElem?_append_right (by omega)]
    have e : 10 + 2*2^18 + m - before.length = m := by omega
    rw [e]
    exact slot0
  have hs' : site33 .opening (10+2*2^18+m) = treeSite33 2 m := opening_tree_site36s m hm
  have h1 : site33 .opening (10+2*2^18+m) ≠ .statement := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have h2 : site33 .opening (10+2*2^18+m) ≠ .precommit := by
    rw [hs']; unfold treeSite33; split_ifs <;> simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .opening (10+2*2^18+m) →
      e0.ra.1.2 = (.opening, 10+2*2^18+m) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_open_tree_inj47 _ _ m hm h
    exact Prod.ext c1 c2
  cases l with
  | zero =>
    have hw : (d.payload idx).length + 34 = length35 s.publicInput.pubBytes.length .folded := by
      rw [hpay]
      change (foldedPayload5 (backbone21 s).arith5 word idx).1.length + 34 = 162
      rw [foldedPayload5_width]
    have sh := leaf_shape35 s.publicInput.pubBytes.length .folded (d.payload idx) (d.salt idx)
      (Or.inr (Or.inr rfl)) hw
    have e : (if Kind35.folded = Kind35.c1 then (0x71 : Fin 256) else if Kind35.folded = Kind35.c2 then 0xf1 else 0x72) = 0x72 := by
      decide
    rw [e] at sh
    exact tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .folded sh (by decide) h1 h2 uniq
  | succ l' =>
    exact tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .parent
      (parent_shape35 _ _ _) (by decide) h1 h2 uniq

#print axioms folded_value47

theorem salt_site47 (i : Nat) (hi : i < 2^18) : site33 .opening (10+(2*i+1)) = Site33.salt 2 i := by
  have count := height18_count36s
  simp only [site33, openingSite33, saltSite33]
  generalize hN : (2^18 : Nat) = n at *
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  congr 1 <;> omega

theorem folded_salt_value47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (i : Nat) (hi : i < 2^18) :
    ∃ (d : PModel.Input) (word : Vector5 (2^18)) (ctx : Context) (seed : State),
      (∀ i, d.payload i = (foldedPayload5 (backbone21 s).arith5 word i).1) ∧
      d.salt i = ρ (k, .opening, 10+(2*i+1)) := by
  obtain ⟨d, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, hbefore⟩ := opening_block47 _ s k st pub q
  refine ⟨d, word, ctx, seed, hpay, ?_⟩
  rw [hsalt i hi]
  have hj : 2*i+1 < 2*2^18 := by omega
  have slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st
      .opening)[10+(2*i+1)]? = some ((saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        ctx seed 0x72 i).address, answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) ctx seed 0x72 i)) := by
    change (sourceOpening36s _ s k st).1[10+(2*i+1)]? = _
    rw [hreads, List.getElem?_append_left (by
      rw [List.length_append]; omega), List.getElem?_append_left (by omega), hbefore _ hj,
      salts_native_slot36s _ _ _ _ _ hj]
    have e1 : ¬ (2*i+1) % 2 = 0 := by omega
    have e2 : (2*i+1)/2 = i := by omega
    rw [if_neg e1, e2]
  have hs' : site33 .opening (10+(2*i+1)) = Site33.salt 2 i := salt_site47 i hi
  have h1 : site33 .opening (10+(2*i+1)) ≠ .statement := by rw [hs']; simp
  have h2 : site33 .opening (10+(2*i+1)) ≠ .precommit := by rw [hs']; simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 .opening (10+(2*i+1)) →
      e0.ra.1.2 = (.opening, 10+(2*i+1)) := by
    intro e0 _ h
    obtain ⟨c1, c2⟩ := site_open_salt_inj47 _ _ (2*i+1) hj (by omega) h
    exact Prod.ext c1 c2
  have sh : Shape35 s.publicInput.pubBytes.length .salt (saltFrame (sourceHash35 s store (cut38 store)
      (replay38 s store G.g) sigma) ctx seed 0x72 i).address :=
    extra_shape35 s.publicInput G.guard (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      ctx seed 0x72 i) trivial
  exact (tc_slot_value40b G k st reached .opening (Or.inr (Or.inr rfl)) _ _ _ slot .salt sh (by decide) h1 h2 uniq)

#print axioms folded_salt_value47

theorem salts_enabled47 (H : Hash) (enc : Encoder) (w : Witness) (ctx : Context) (sec : Secrets)
    (store : Store) (raw : Ready)
    (hacc : (material H enc w ctx sec store).outcome = .Accepted raw) :
    (eval H (streamCode false (answer H (maskFrame ctx sec.root)) 21375 initial)).2.value.isSome &&
      (eval H (streamCode true (answer H (ExtraFrame.dSeed (answer H (bindingFrame ctx))
        (answer H (sourceFrame ctx sec.root)))) 4096 initial)).2.value.isSome = true := by
  unfold material at hacc
  dsimp only at hacc
  rw [streamCode_eval, streamCode_eval]
  dsimp only
  cases hm : (stream H false (answer H (maskFrame ctx sec.root)) 21375 initial).value with
  | none => simp [hm] at hacc
  | some ms =>
    cases hd : (stream H true (answer H (ExtraFrame.dSeed (answer H (bindingFrame ctx))
        (answer H (sourceFrame ctx sec.root)))) 4096 initial).value with
    | none => simp [hm, hd] at hacc
    | some ds => simp [hm, hd]

#print axioms salts_enabled47

theorem site_salts_inj47 (b0 : Block33) (i0 : Nat) (second : Bool) (i : Nat) (hi : i < 2^18)
    (h : site33 b0 i0 = site33 (saltsBlock36s second) (2*i+1)) :
    b0 = saltsBlock36s second ∧ i0 = 2*i+1 := by
  have hs : site33 (saltsBlock36s second) (2*i+1) = Site33.salt (if second then 1 else 0) i := by
    cases second <;> simp only [saltsBlock36s, site33, saltSite33] <;> simp <;> omega
  rw [hs] at h
  have count := height18_count36s
  generalize hN : (2^18 : Nat) = n at *
  cases second <;> cases b0 <;> simp only [saltsBlock36s, site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h ⊢
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

#print axioms site_salts_inj47

theorem salt_answer_value47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (a : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store a target)
    (ready : Ready)
    (ps : PreludeSource35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptData7 (backbone21 s).data a target) s.publicInput ready)
    (second : Bool) (i : Nat) (hi : i < 2^18) :
    answer (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (saltFrame (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (ComposeObligations26P.preludeContext26 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          ⟨s.publicInput, (attemptData7 (backbone21 s).data a target).variant⟩ ps.sec)
        ps.sec.saltSeed (treeTag36s (saltsTree36s second)) i) =
      ρ (a, saltsBlock36s second, 2*i+1) := by
  let Hs := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let q : MaterialEntry35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput :=
    ⟨ps.sec, ps.nextStore, ps.secrets, ps.reservation⟩
  have enabled := salts_enabled47 Hs _ _ _ _ _ _ ps.accepted
  have lst := material_salts_list_at36s Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target)
    s.publicInput q) ps.sec 21375 4096 second enabled
  have hj : 2*i+1 < 2*2^18 := by omega
  have ib : 2*i+1 < (materialBlockReads36s Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target)
      s.publicInput q) q.sec (saltsBlock36s second)).length := by
    unfold materialBlockReads36s
    rw [lst, salts_native_length36s]
    exact hj
  obtain ⟨e, hmem, hlab, hval⟩ := material_event39 Hs a (attemptData7 (backbone21 s).data a target).encoder
    (attemptData7 (backbone21 s).data a target).witness _ q.sec q.nextStore (saltsBlock36s second) (2*i+1) ib
  obtain ⟨j0, ib0, eq0⟩ := labelled_material_slot36s Hs a (attemptData7 (backbone21 s).data a target).encoder
    (attemptData7 (backbone21 s).data a target).witness _ q.sec q.nextStore e hmem
  have inc := material_in_guarded39 Hs s store G.precheck a target reached q e hmem
  rw [labelled38 s store sigma (DR ρ) G.g G.hg] at inc
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp inc
  have slot : (materialBlockReads36s Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target)
      s.publicInput q) q.sec (saltsBlock36s second))[2*i+1]? = some
      ((saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput q)
        q.sec.saltSeed (treeTag36s (saltsTree36s second)) i).address,
       answer Hs (saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput q)
        q.sec.saltSeed (treeTag36s (saltsTree36s second)) i)) := by
    unfold materialBlockReads36s
    rw [lst, salts_native_slot36s _ _ _ _ _ hj]
    have e1 : ¬ (2*i+1) % 2 = 0 := by omega
    have e2 : (2*i+1)/2 = i := by omega
    rw [if_neg e1, e2]
  have lab' : ev.ra.1 = (a, saltsBlock36s second, 2*i+1) := hlab
  have jj : j0 = 2*i+1 := by
    have := congrArg (fun x => x.1.1.2.2) eq0
    simp only at this
    rw [lab'] at this
    exact this.symm
  subst jj
  have hg := List.getElem?_eq_getElem ib0
  have hb : ev.ra.1.2.1 = saltsBlock36s second := by rw [lab']
  have slot' : (materialBlockReads36s Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target)
      s.publicInput q) q.sec ev.ra.1.2.1)[2*i+1]? = some
      ((saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput q)
        q.sec.saltSeed (treeTag36s (saltsTree36s second)) i).address,
       answer Hs (saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput q)
        q.sec.saltSeed (treeTag36s (saltsTree36s second)) i)) := by
    rw [hb]; exact slot
  have sl2 := Option.some.inj (hg.symm.trans slot')
  have addr : ev.ra.2 = (saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target) s.publicInput q)
        q.sec.saltSeed (treeTag36s (saltsTree36s second)) i).address := by
    have := congrArg (fun x => x.1.2) eq0
    simp only at this
    rw [this, sl2]
  have sh : Shape35 s.publicInput.pubBytes.length .salt ev.ra.2 := by
    rw [addr]
    exact extra_shape35 s.publicInput G.guard _ trivial
  have hs' : site33 ev.ra.1.2.1 ev.ra.1.2.2 = Site33.salt (if second then 1 else 0) i := by
    rw [lab']
    cases second <;> simp only [saltsBlock36s, site33, saltSite33] <;> simp <;> omega
  have h1 : site33 ev.ra.1.2.1 ev.ra.1.2.2 ≠ .statement := by rw [hs']; simp
  have h2 : site33 ev.ra.1.2.1 ev.ra.1.2.2 ≠ .precommit := by rw [hs']; simp
  have uniq : ∀ e0 ∈ G.g.evs, site33 e0.ra.1.2.1 e0.ra.1.2.2 = site33 ev.ra.1.2.1 ev.ra.1.2.2 →
      e0.ra.1.2 = ev.ra.1.2 := by
    intro e0 _ h
    rw [lab'] at h ⊢
    obtain ⟨c1, c2⟩ := site_salts_inj47 _ _ second i hi h
    exact Prod.ext c1 c2
  have ft := (tc_first40 G ev hev .salt sh (by decide) h1 h2 uniq).2
  rw [lab'] at ft
  have v1 : ev.val = answer Hs (saltFrame Hs (entryContext35 Hs (attemptData7 (backbone21 s).data a target)
      s.publicInput q) q.sec.saltSeed (treeTag36s (saltsTree36s second)) i) := by
    have := congrArg (fun x => x.2) eq0
    simp only at this
    rw [this, sl2]
  exact v1.symm.trans ft

#print axioms salt_answer_value47

theorem ready_salt_value47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {ρ : Occurrence33 → State}
    (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (i : Nat) (hi : i < 2^18) :
    q.ready.c1Salt i = ρ (k, .c1Salts, 2*i+1) ∧ q.ready.c2Salt i = ρ (k, .c2Salts, 2*i+1) := by
  have accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted q.ready :=
    q.accepted
  obtain ⟨ps⟩ := prelude_source35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptData7 (backbone21 s).data k st) s.publicInput q.ready accepted
  have r := retained_salts35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptData7 (backbone21 s).data k st) s.publicInput q.ready ps i hi
  have v1 := salt_answer_value47 G k st reached q.ready ps false i hi
  have v2 := salt_answer_value47 G k st reached q.ready ps true i hi
  exact ⟨r.1.trans v1, r.2.trans v2⟩

#print axioms ready_salt_value47

end Values47

/-! ### (3) bridge: the structured events of the prior call -/
section Events47

theorem semantic_events_prefix47 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    prior <+: (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.events := by
  simp only [semanticCode,eval_bind,stepCode3_eval]
  split
  · simp only [eval, List.append_assoc]; exact List.prefix_append _ _
  · split
    · simp only [eval, List.append_assoc]; exact List.prefix_append _ _
    · split
      · simp only [eval, List.append_assoc]; exact List.prefix_append _ _
      · split
        · simp only [eval, List.append_assoc]; exact List.prefix_append _ _
        · simp only [eval_bind, eval, List.append_assoc, List.append_nil]; exact List.prefix_append _ _

theorem prior_call47 {C D : Type} (H : Hash) (a4 : Arith4 C) (a5 : Arith5 D) (d : AttemptData)
    (x : AspisRR.Public) (h : AspisRR.History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (eval H (honestCode6 (fun _ : Unit => d) () x h helper padding enc mask a4 a5)).2.priorResult.priorCall =
      (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).2 := by
  rw [honestCode6_closed]
  dsimp only
  have e4 : (eval H (honestCode4 (fun _ : Unit => d) () x h helper padding enc mask a4)).2.priorCall =
      (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).2 := by
    simp only [honestCode4, eval_bind, record_eval]
    exact afterPrefix4_prior11 a4 d x H helper padding enc mask _
  rw [← e4]
  unfold closedAfter6
  split <;> rfl

#print axioms semantic_events_prefix47
#print axioms prior_call47

theorem honest3_events47 (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (ready : Ready)
    (accepted : (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
      .Accepted ready) :
    ∃ rest, ((eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).2).privateRun.events =
      (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events ++ rest := by
  simp only [honestCode3, eval_bind, record_eval, accepted]
  obtain ⟨t, ht⟩ := semantic_events_prefix47 x H (nonceId d.coins.1) d.coins
    (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.store ready
    (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2)
    ((eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
      (eval H (treeCode x (input (nonceId d.coins.1) ready) 18)).2.events.map (fun e => .structured (relocate
        (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
    helper (Semantic.applyPadding padding) enc mask
  refine ⟨t.filterMap (fun e => match e with
    | .read _ => none | .structured s => some (restore
      (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.trace.length s)), ?_⟩
  simp only [eval, call3, toCall, projected]
  rw [← ht, List.filterMap_append]
  congr 1
  rw [List.filterMap_append]
  simp only [List.filterMap_map, Function.comp_def, restore_relocate]
  have h0 : ∀ {α : Type} (l : List α), l.filterMap (fun _ => (none : Option SEvent)) = [] := by
    intro α l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filterMap_cons, ih]
  have h1 : ∀ (l : List SEvent), l.filterMap (fun x => some x) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.filterMap_cons, ih]
  rw [h0, h1, List.nil_append]

#print axioms honest3_events47

theorem leafData8_append_some47 (A B : List SEvent) (t : Tree) (i : Nat) (v : OpenedLeaf8)
    (h : leafData8 A t i = some v) : leafData8 (A ++ B) t i = some v := by
  unfold leafData8 at h ⊢
  rw [List.findSome?_append, h]
  rfl

theorem nodeData8_append_some47 (A B : List SEvent) (t : Tree) (l i : Nat) (v : State)
    (h : nodeData8 A t l i = some v) : nodeData8 (A ++ B) t l i = some v := by
  cases l with
  | zero =>
    simp only [nodeData8, Option.map_eq_some_iff] at h ⊢
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, leafData8_append_some47 A B t i w hw, rfl⟩
  | succ l =>
    simp only [nodeData8] at h ⊢
    rw [List.findSome?_append, h]
    rfl

theorem rootData8_append_some47 (A B : List SEvent) (t : Tree) (r : State)
    (h : (A.findSome? fun e => match e with
      | .treeBuilt _ t' _ _ r => if t = t' then some r else none
      | _ => none) = some r) : rootData8 (A ++ B) t = r := by
  unfold rootData8
  rw [List.findSome?_append]
  erw [h]
  rfl

theorem body_root_some47 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    ((bodyEvents3 x H d h).findSome? fun e => match e with
      | .treeBuilt _ t' _ _ r => if Tree.C1 = t' then some r else none
      | _ => none) = some (PModel.foldRow x H d h 0) := by
  simp [bodyEvents3, PModel.closed, List.findSome?_append, List.findSome?_map, findSome_flatMap9,
    Function.comp_def, PModel.leafEvent, PModel.nodeEvent]

#print axioms leafData8_append_some47
#print axioms nodeData8_append_some47
#print axioms rootData8_append_some47
#print axioms body_root_some47

theorem tree_events47 (x : AspisRR.Public) (H : Hash) (d : PModel.Input) :
    (eval H (treeCode x d 18)).2.events = bodyEvents3 x H d 18 ++
      [.ordinary (.query (.start (PModel.foldRow x H d 18 0))
         (H (AspisRR.Repaired.frameAddress x (.start (PModel.foldRow x H d 18 0)))) false true
         (PModel.foldRow x H d 18 0,[]))] := by
  rw [treeCode_eval]
  change (PModel.run x H d 18).events = _
  rw [PModel.events_exact]
  simp only [bodyEvents3, List.append_assoc, List.cons_append, List.nil_append]

theorem c1_events47 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    let es := (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    let d := input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready
    rootData8 es .C1 = PModel.foldRow s.publicInput H d 18 0 ∧
    (∀ i, i < 2^18 → leafData8 es .C1 i = some ⟨0x71, d.payload i, d.salt i, PModel.leafWord s.publicInput H d i⟩) ∧
    (∀ l i, l < 18 → i < PModel.width 18 (l+1) → nodeData8 es .C1 (l+1) i = some (PModel.foldRow s.publicInput H d (l+1) i)) := by
  intro es d
  have hp := prior_call47 H (backbone21 s).arith4 (backbone21 s).arith5 (attemptData7 (backbone21 s).data k st)
    s.publicInput s.history s.helper (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
  have hb : (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall =
      (eval H (honestCode3 (fun _ : Unit => attemptData7 (backbone21 s).data k st) () s.publicInput s.history s.helper
        (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 := hp
  have accepted : (eval H (preludeCode ⟨s.publicInput,(attemptData7 (backbone21 s).data k st).variant⟩
      (attemptData7 (backbone21 s).data k st).witness (attemptData7 (backbone21 s).data k st).coins
      (attemptData7 (backbone21 s).data k st).encoder (attemptData7 (backbone21 s).data k st).available
      (attemptData7 (backbone21 s).data k st).store)).2.outcome = .Accepted q.ready := q.accepted
  obtain ⟨rest, hr⟩ := honest3_events47 H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.ready accepted
  have hes : es = bodyEvents3 s.publicInput H d 18 ++
      ([.ordinary (.query (.start (PModel.foldRow s.publicInput H d 18 0))
         (H (AspisRR.Repaired.frameAddress s.publicInput (.start (PModel.foldRow s.publicInput H d 18 0)))) false true
         (PModel.foldRow s.publicInput H d 18 0,[]))] ++ rest ++ q.op.tree) := by
    change (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree = _
    rw [hb, hr, tree_events47]
    simp only [List.append_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hes]
    exact rootData8_append_some47 _ _ _ _ (body_root_some47 _ _ _ _)
  · intro i hi
    rw [hes]
    exact leafData8_append_some47 _ _ _ _ _ (body_leaf_readback8 _ _ _ 18 i (by simpa [PModel.width] using hi))
  · intro l i hl hi
    rw [hes]
    exact nodeData8_append_some47 _ _ _ _ _ _ (body_node_readback9 _ _ _ 18 l i hl hi)

#print axioms tree_events47
#print axioms c1_events47

end Events47

/-! ### (4) opened queries and sibling indices as functions of the decoded query positions -/
section Queries47

theorem pub_queries47 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    pub.queries = q.received.queries := by
  have := congrArg Publication.queries q.publication
  exact this

theorem pub_openings47 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st) pub) :
    pub.openings = q.received.queries.map (fun q0 =>
      let es := (body27 H (attemptInput27 H s k st) (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++
        q.op.tree
      QueryOpening8.mk q0 (openingData8 es .C1 q0) (openingData8 es .C2 q0) (openingData8 es .folded (q0/4))) := by
  have := congrArg Publication.openings q.publication
  rw [this]
  exact assemble8_openings _ _ _

/-- The opened positions of the publication are the decoded query positions of the TC slice of attempt k. -/
theorem pub_queries_decoded47 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    pub.queries = (decodePublic40 (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)).queries := by
  rw [pub_queries47, received_eq_decodeTC40 t G k st reached pub q]

theorem sibling_fn47 (qpos l : Nat) : siblingIndex8 (qpos / 2^l) = if (qpos / 2^l) % 2 = 0 then qpos / 2^l + 1 else qpos / 2^l - 1 := rfl

#print axioms pub_queries47
#print axioms pub_openings47
#print axioms pub_queries_decoded47

end Queries47

#print axioms semantic_success_reads47
#print axioms site_c2_inj47
#print axioms salt_site47
#print axioms callLaw_const47
#print axioms push_const47
#print axioms attemptLaw_env47

end PTOP.ComposeReadback47P
end
