import R2LRepairHelperModel
import AspisPrivacyCertificate62n1

/-! Single-attempt and retry-call divergence lemmas between the corrected all-slots helper
(`helperAllSlots23`) and the old weighted-slots helper (`helper23`), plus the `quickProviderAllSlots`
provider definition and its simulated-world and row-input alignment theorems. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick.AllSlots

open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Asm3 PTOP.Satisfier
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeFinal52P
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.ComposeChallenge40P PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeObligations26P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PTOP.EarlyRows PTOP.LinkModel PTOP.ComposeArithmetic18P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Quick
open ManySpend.MsFinal ManySpend.MfFix ManySpend.AdaptivePublic ManySpend.PublicProvider
open V1Close
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open HonestCall HonestCall.Rev2

local infix:25 " ≃ₑ " => _root_.Equiv
local notation "Wire" => ManySpend.AttSampler.Wire

attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-! ## 1. Trace-Level All-Slots Pole Predicate -/

/-- Pure trace predicate on `Trace62 × CallResult21` detecting whether any attempt `k < 8`
recorded the two prefix-transcript challenge squeezes (`sqPrefix40 0`, `sqPrefix40 1`, with
`challengeInput` address shape) at a pair `(lambda, chi)` violating `helperClearAllSlots23`. -/
def hasAllSlotsPoleTrace {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (rep : Q4 ≃ₑ F) (tr : Trace62 × CallResult21) : Bool :=
  decide (∃ k : Fin 8, ∃ e0 ∈ tr.1, ∃ e1 ∈ tr.1,
    e0.1.1 = (k.val, .prefixTranscript, sqPrefix40 0) ∧
    e1.1.1 = (k.val, .prefixTranscript, sqPrefix40 1) ∧
    (∃ u, e0.1.2 = challengeInput u) ∧
    (∃ u, e1.1.2 = challengeInput u) ∧
    ¬ helperClearAllSlots23 pre index variant
      (rep (Semantic.sample e0.2)) (rep (Semantic.sample e1.2)))

/-! ## 2. Single-Attempt and Call-Level Divergence → `hasAllSlotsPoleTrace` -/

theorem semantic_allSlots_eq_or_slots {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    eval H (semanticCode x attempt coins store r state prior
        (helperAllSlots23 pivot g layout rep pre index variant) pad enc mask) =
      eval H (semanticCode x attempt coins store r state prior
        (helper23 pivot g layout rep pre index variant) pad enc mask) ∨
    (∃ a v a' v',
      semSlot40 x H attempt coins store r state prior
        (helper23 pivot g layout rep pre index variant) pad enc mask 1 = some (a, v) ∧
      semSlot40 x H attempt coins store r state prior
        (helper23 pivot g layout rep pre index variant) pad enc mask 4 = some (a', v') ∧
      (∃ u, a = challengeInput u) ∧ (∃ u, a' = challengeInput u) ∧
      ¬ helperClearAllSlots23 pre index variant (rep (Semantic.sample v)) (rep (Semantic.sample v'))) := by
  obtain ⟨a0, a1, a2, hr0, hv0, hs0, hsh0⟩ := step_reads40 x H state 0 0 []
  obtain ⟨b0, b1, b2, hr1, hv1, hs1, hsh1⟩ := step_reads40 x H (eval H (stepCode3 x state 0 0 [])).2.state 1 0 []
  rw [hs0] at hr1 hv1 hs1
  by_cases hclear : helperClearAllSlots23 pre index variant
      (rep (Semantic.sample (H a1))) (rep (Semantic.sample (H b1)))
  · left
    have h1 : helperAllSlots23 pivot g layout rep pre index variant
        (Semantic.sample (H a1)) (Semantic.sample (H b1)) =
        helper23 pivot g layout rep pre index variant
          (Semantic.sample (H a1)) (Semantic.sample (H b1)) := by
      unfold helperAllSlots23 helper23
      rw [if_pos hclear, if_pos (helperClearAllSlots23_imp_helperClear23 pre index variant _ _ hclear)]
    simp only [semanticCode, eval_bind, hr0, hr1, hv0, hv1, hs0, hs1, h1]
  · right
    refine ⟨a1, H a1, b1, H b1, ?_, ?_, hsh0, hsh1, hclear⟩
    · unfold semSlot40
      simp only [semanticCode, eval_bind, hr0, hr1, hv0, hv1, hs0, hs1]
      generalize helper23 pivot g layout rep pre index variant (Semantic.sample (H a1)) (Semantic.sample (H b1)) = hres
      cases hres with
      | error why => simp [eval]
      | ok raw =>
        generalize pad raw = pres
        cases pres with
        | error e => simp [eval]
        | ok hs =>
          by_cases hlen : hs.length ≠ 1024
          · simp [hlen, eval]
          · by_cases hsum : Semantic.sum hs ≠ Semantic.zero
            · simp [hlen, hsum, eval]
            · simp [hlen, hsum, eval_bind, eval]
    · unfold semSlot40
      simp only [semanticCode, eval_bind, hr0, hr1, hv0, hv1, hs0, hs1]
      generalize helper23 pivot g layout rep pre index variant (Semantic.sample (H a1)) (Semantic.sample (H b1)) = hres
      cases hres with
      | error why => simp [eval]
      | ok raw =>
        generalize pad raw = pres
        cases pres with
        | error e => simp [eval]
        | ok hs =>
          by_cases hlen : hs.length ≠ 1024
          · simp [hlen, eval]
          · by_cases hsum : Semantic.sum hs ≠ Semantic.zero
            · simp [hlen, hsum, eval]
            · simp [hlen, hsum, eval_bind, eval]

private theorem honestCode6_congr_helper {C D : Type}
    (H : Hash) (d : AttemptData) (x : AspisRR.Public) (hist : AspisRR.History)
    (h1 h2 : Semantic.Helper) (pad : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D)
    (hpref : eval H (prefixExecution9 d x h1 pad enc mask) =
      eval H (prefixExecution9 d x h2 pad enc mask))
    (h3 : eval H (honestCode3 (fun _ : Unit => d) () x hist h1 pad enc mask) =
      eval H (honestCode3 (fun _ : Unit => d) () x hist h2 pad enc mask)) :
    eval H (honestCode6 (fun _ : Unit => d) () x hist h1 pad enc mask a4 a5) =
      eval H (honestCode6 (fun _ : Unit => d) () x hist h2 pad enc mask a4 a5) := by
  have hpr_of : ∀ {O : Type} (prog : AspisV8R19.MemoizedProgramLaw.Program Bytes State O),
      (∀ av ∈ (eval H (prefixExecution9 d x h2 pad enc mask)).1, av ∈ (eval H prog).1) →
      prefixRun7 d x (eval H prog).1 h1 pad enc mask =
        prefixRun7 d x (eval H prog).1 h2 pad enc mask := by
    intro O prog hrs
    rw [prefixRun7_as_execution9, prefixRun7_as_execution9]
    have hsub1 : ∀ av ∈ (eval H (prefixExecution9 d x h1 pad enc mask)).1, av ∈ (eval H prog).1 := by
      rw [hpref]; exact hrs
    rw [congrArg Prod.snd (received_subprogram9 H _ prog hsub1),
        congrArg Prod.snd (received_subprogram9 H _ prog hrs), hpref]
  have hmat4_of : ∀ {O : Type} (prog : AspisV8R19.MemoizedProgramLaw.Program Bytes State O),
      (∀ av ∈ (eval H (prefixExecution9 d x h2 pad enc mask)).1, av ∈ (eval H prog).1) →
      prefixMaterial4 d x (eval H prog).1 h1 pad enc mask =
        prefixMaterial4 d x (eval H prog).1 h2 pad enc mask := by
    intro O prog hrs
    have hpr := hpr_of prog hrs
    unfold prefixRun7 at hpr
    unfold prefixMaterial4
    dsimp only at hpr ⊢
    cases ho : (eval (received (eval H prog).1)
        (preludeCode { pub := x, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.outcome with
    | Rejected _ => rfl
    | Accepted r =>
      simp only [ho] at hpr ⊢
      have hv := Option.some.inj (congrArg Prod.snd hpr)
      rw [hv]
  have h4 : eval H (honestCode4 (fun _ : Unit => d) () x hist h1 pad enc mask a4) =
      eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4) := by
    simp only [honestCode4, eval_bind, record_eval]
    rw [h3]
    have hrs3 : ∀ av ∈ (eval H (prefixExecution9 d x h2 pad enc mask)).1,
        av ∈ (eval H (honestCode3 (fun _ : Unit => d) () x hist h2 pad enc mask)).1 := by
      rw [prefixExecution9_trace d x hist H h2 pad enc mask]
      exact fun _ h => h
    have hm4 := hmat4_of (honestCode3 (fun _ : Unit => d) () x hist h2 pad enc mask) hrs3
    have ha4 : eval H (afterPrefix4 a4 d x h1 pad enc mask
        (eval H (honestCode3 (fun _ : Unit => d) () x hist h2 pad enc mask))) =
      eval H (afterPrefix4 a4 d x h2 pad enc mask
        (eval H (honestCode3 (fun _ : Unit => d) () x hist h2 pad enc mask))) := by
      unfold afterPrefix4; rw [hm4]
    rw [ha4]
  simp only [honestCode6, eval_bind, record_eval]
  rw [h4]
  have hrs4 : ∀ av ∈ (eval H (prefixExecution9 d x h2 pad enc mask)).1,
      av ∈ (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4)).1 := by
    rw [prefixExecution9_trace d x hist H h2 pad enc mask]
    simp only [honestCode4, eval_bind, record_eval]
    intro av hav
    exact List.mem_append_left _ hav
  have hm6 : openingMaterial6 d x
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4)).1
      h1 pad enc mask
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4)).2 =
    openingMaterial6 d x
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4)).1
      h2 pad enc mask
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4)).2 := by
    unfold openingMaterial6
    rw [hmat4_of (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4) hrs4]
  have ha6 : eval H (afterPrefix6 a5 d x h1 pad enc mask
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4))) =
    eval H (afterPrefix6 a5 d x h2 pad enc mask
      (eval H (honestCode4 (fun _ : Unit => d) () x hist h2 pad enc mask a4))) := by
    unfold afterPrefix6; rw [hm6]
  rw [ha6]

private theorem finishAttempt21_congr_helper {C D : Type}
    (s : CallInputs21 C D) (h1 : Semantic.Helper) (d : AttemptData) (pad : Semantic.Padding)
    (rs : List (Bytes × State)) (o : Result6)
    (hpr : prefixRun7 d s.publicInput rs h1 pad (backbone21 s).encodeC2 (backbone21 s).maskSum =
      prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum) :
    finishAttempt21 { s with helper := h1 } d pad rs o = finishAttempt21 s d pad rs o := by
  unfold finishAttempt21 postQuery21
  dsimp only [backbone21] at hpr ⊢
  rw [hpr]

theorem attempt_allSlots_eq_or_slots {F E : Type} [Field F] [Field E] {C D : Type}
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (hH : s.helper = helper23 pivot g layout rep pre index variant) :
    let sAll : CallInputs21 C D := { s with helper := helperAllSlots23 pivot g layout rep pre index variant }
    eval H (attemptCode21 sAll k st) = eval H (attemptCode21 s k st) ∨
    (∃ a v a' v',
      (sourceTranscript36s H s k st).1[A40 + 1]? = some (a, v) ∧
      (sourceTranscript36s H s k st).1[A40 + 4]? = some (a', v') ∧
      (∃ u, a = challengeInput u) ∧ (∃ u, a' = challengeInput u) ∧
      ¬ helperClearAllSlots23 pre index variant (rep (Semantic.sample v)) (rep (Semantic.sample v'))) := by
  intro sAll
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H b (padding21 s) d
  let h1 := helperAllSlots23 pivot g layout rep pre index variant
  let h2 := s.helper
  have finish_of :
      eval H (prefixExecution9 d s.publicInput h1 pad b.encodeC2 b.maskSum) =
        eval H (prefixExecution9 d s.publicInput h2 pad b.encodeC2 b.maskSum) →
      eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history h1 pad b.encodeC2 b.maskSum) =
        eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history h2 pad b.encodeC2 b.maskSum) →
      eval H (attemptCode21 sAll k st) = eval H (attemptCode21 s k st) := by
    intro hpref h3
    have hb_eq := honestCode6_congr_helper H d s.publicInput s.history h1 h2 pad b.encodeC2 b.maskSum
      b.arith4 b.arith5 hpref h3
    have hpre1 := prefixRun7_identification9 d s.publicInput s.history H h1 pad b.encodeC2 b.maskSum
      b.arith4 b.arith5
    have hpre2 := prefixRun7_identification9 d s.publicInput s.history H h2 pad b.encodeC2 b.maskSum
      b.arith4 b.arith5
    have hpref_eq : prefixRun7 d s.publicInput
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h1 pad b.encodeC2 b.maskSum
          b.arith4 b.arith5)).1 h1 pad b.encodeC2 b.maskSum =
      prefixRun7 d s.publicInput
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h2 pad b.encodeC2 b.maskSum
          b.arith4 b.arith5)).1 h2 pad b.encodeC2 b.maskSum := by
      rw [hpre1, hpre2, hpref]
    have hbody1 := attempt_body26 H sAll k st
    have hbody2 := attempt_body26 H s k st
    rw [hbody1, hbody2]
    change (
      (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h1 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1,
      finishAttempt21 sAll d pad
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h1 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h1 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).2) =
      ((eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h2 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1,
      finishAttempt21 s d pad
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h2 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).1
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history h2 pad b.encodeC2 b.maskSum b.arith4 b.arith5)).2)
    rw [finishAttempt21_congr_helper s h1 d pad _ _ (by rw [← hb_eq] at hpref_eq; exact hpref_eq)]
    rw [hb_eq]
  cases ho : r.2.outcome with
  | Rejected why =>
    left
    have hr : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
        .Rejected why := ho
    apply finish_of
    · simp only [prefixExecution9, eval_bind, hr, eval]
    · simp only [honestCode3, eval_bind, record_eval, hr, eval]
  | Accepted ready =>
    have hr : (eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome =
        .Accepted ready := ho
    rcases semantic_allSlots_eq_or_slots pivot g layout rep pre index variant s.publicInput H
        (nonceId d.coins.1) d.coins r.2.store ready
        (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
        (r.2.trace.map EEvent.read ++
          (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
            (fun e => .structured (relocate r.2.trace.length e)))
        (Semantic.applyPadding pad) b.encodeC2 b.maskSum with hsem | ⟨a, v, a', v', e1, e2, s1, s2, hnot⟩
    · left
      rw [← hH] at hsem
      apply finish_of
      · simp only [prefixExecution9, eval_bind, hr, eval]
        have hsem' :
            eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
              (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.store
              ready
              (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
              ((eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
                (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
                  (fun e => .structured (relocate (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
              h1 (Semantic.applyPadding pad) b.encodeC2 b.maskSum) =
            eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
              (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.store
              ready
              (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
              ((eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
                (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
                  (fun e => .structured (relocate (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
              h2 (Semantic.applyPadding pad) b.encodeC2 b.maskSum) := hsem
        rw [hsem']
      · simp only [honestCode3, eval_bind, record_eval, hr, eval]
        have hsem' :
            eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
              (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.store
              ready
              (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
              ((eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
                (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
                  (fun e => .structured (relocate (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
              h1 (Semantic.applyPadding pad) b.encodeC2 b.maskSum) =
            eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
              (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.store
              ready
              (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
              ((eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.map EEvent.read ++
                (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
                  (fun e => .structured (relocate (eval H (preludeCode { pub := s.publicInput, variant := d.variant } d.witness d.coins d.encoder d.available d.store)).2.trace.length e)))
              h2 (Semantic.applyPadding pad) b.encodeC2 b.maskSum) := hsem
        rw [hsem']
    · right
      have h1r := prefix_accepted_reads36s H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
        r ready ho
      have cnt : (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).1.length = A40 := by
        rw [c1_full_count36s, height18_count36s, A40_eq]
      have T : (sourceTranscript36s H s k st).1 = _ := h1r
      rw [← hH] at e1 e2
      refine ⟨a, v, a', v', ?_, ?_, s1, s2, hnot⟩
      · rw [T, app_slot40 _ _ A40 1 cnt]; exact e1
      · rw [T, app_slot40 _ _ A40 4 cnt]; exact e2

/-- `sourceTranscript36s` depends only on `prelude`, `tree`, `semantic`, and `helper` — it is
unchanged when switching between `quickNDModel` and `defaultWithND`. -/
theorem sourceTranscript36s_quickND_eq {C D : Type}
    (H : Hash) (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool) (k : Nat) (st : Store) :
    sourceTranscript36s H (quickNDModel s ndCheck) k st =
      sourceTranscript36s H (defaultWithND s ndCheck) k st := rfl

/-- If `callCode21` for `{ quickNDModel s ndCheck with helper := helperAllSlots23 }` differs from
`callCode21` for `defaultWithND s ndCheck` in reads, store, or outcome (under `sufficient`), then
some reached attempt `j < k + fuel` of `defaultWithND s ndCheck` hits an all-slots pole at
`A40+1` and `A40+4`. -/
theorem callCode21_allSlots_eq_or_reached_pole {F E : Type} [Field F] [Field E] {C D : Type}
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (H : Hash) (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool)
    (hH : s.helper = helper23 pivot g layout rep pre index variant)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true) :
    ∀ (fuel k : Nat) (store : Store),
    let sAll : CallInputs21 C D := { quickNDModel s ndCheck with helper := helperAllSlots23 pivot g layout rep pre index variant }
    let sOld : CallInputs21 C D := defaultWithND s ndCheck
    let z1 := eval H (callCode21 sAll fuel k store)
    let z2 := eval H (callCode21 sOld fuel k store)
    (z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome) ∨
    (∃ j usedStore, k ≤ j ∧ j < k + fuel ∧ Reached35 H sOld fuel k store j usedStore ∧
      ∃ a v a' v',
        (sourceTranscript36s H sOld j usedStore).1[A40 + 1]? = some (a, v) ∧
        (sourceTranscript36s H sOld j usedStore).1[A40 + 4]? = some (a', v') ∧
        (∃ u, a = challengeInput u) ∧ (∃ u, a' = challengeInput u) ∧
        ¬ helperClearAllSlots23 pre index variant (rep (Semantic.sample v)) (rep (Semantic.sample v'))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k store
    left
    simp [callCode21, eval]
  | succ n ih =>
    intro k store
    dsimp only
    let sQ := quickNDModel s ndCheck
    let sAll : CallInputs21 C D := { sQ with helper := helperAllSlots23 pivot g layout rep pre index variant }
    let sOld := defaultWithND s ndCheck
    rcases attempt_allSlots_eq_or_slots pivot g layout rep pre index variant H sQ k store hH with
      heq | ⟨a, v, a', v', e1, e2, s1, s2, hnot⟩
    · have hnd := attemptCode21_quickND_eval s ndCheck sufficient H k store
      obtain ⟨hreads, hstore, hout⟩ := hnd
      simp only [callCode21, eval_bind, record_eval]
      rw [heq]
      set r1 := eval H (attemptCode21 sQ k store)
      set r2 := eval H (attemptCode21 sOld k store)
      cases ho1 : r1.2.outcome with
      | refused ref1 =>
        rw [ho1] at hout
        cases ho2 : r2.2.outcome with
        | refused ref2 =>
          simp only [eval_bind, eval, prependAttempt21]
          rcases ih (k + 1) r1.2.store with htail | ⟨j, usedStore, hkj, hjn, hreach, hslots⟩
          · left
            rw [← hstore]
            exact ⟨by rw [hreads, htail.1], htail.2.1, htail.2.2⟩
          · right
            refine ⟨j, usedStore, by omega, by omega, ?_, hslots⟩
            rw [hstore] at hreach
            exact Reached35.next n k store ref2 j usedStore ho2 hreach
        | terminal _ => rw [ho2] at hout; exact False.elim hout
        | published _ => rw [ho2] at hout; exact False.elim hout
      | terminal t1 =>
        rw [ho1] at hout
        cases ho2 : r2.2.outcome with
        | refused _ => rw [ho2] at hout; exact False.elim hout
        | terminal t2 =>
          rw [ho2] at hout
          subst hout
          left
          simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, hreads, hstore, and_self]
        | published _ => rw [ho2] at hout; exact False.elim hout
      | published p1 =>
        rw [ho1] at hout
        cases ho2 : r2.2.outcome with
        | refused _ => rw [ho2] at hout; exact False.elim hout
        | terminal _ => rw [ho2] at hout; exact False.elim hout
        | published p2 =>
          rw [ho2] at hout
          subst hout
          left
          simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, hreads, hstore, and_self]
    · right
      rw [sourceTranscript36s_quickND_eq H s ndCheck k store] at e1 e2
      exact ⟨k, store, le_rfl, by omega, Reached35.here n k store, a, v, a', v', e1, e2, s1, s2, hnot⟩

/-- Guarded-call divergence implies `hasAllSlotsPoleTrace = true` on `guarded33 (defaultWithND s ndCheck) store`. -/
theorem honestCallGuarded21_allSlots_eq_or_poleTrace {F E : Type} [Field F] [Field E] {C D : Type}
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (H : Hash) (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool) (store : Store)
    (hH : s.helper = helper23 pivot g layout rep pre index variant)
    (sufficient : ∀ c, s.traceGuard c = true → s.guard4 c = true → ndCheck c = true →
      s.publicCheck c = true) :
    let sAll : CallInputs21 C D := { quickNDModel s ndCheck with helper := helperAllSlots23 pivot g layout rep pre index variant }
    let sOld : CallInputs21 C D := defaultWithND s ndCheck
    let z1 := eval H (honestCallGuarded21 sAll store)
    let z2 := eval H (honestCallGuarded21 sOld store)
    (z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome) ∨
    hasAllSlotsPoleTrace pre index variant rep
      (eval (nativeLabelHash36s H) (guarded33 sOld store)) = true := by
  intro sAll sOld z1 z2
  have hpre_eq : publicPrecheck21 sAll = publicPrecheck21 sOld := rfl
  have hfail_eq : precheckFailure21 sAll = precheckFailure21 sOld := rfl
  by_cases hp : publicPrecheck21 sOld = true
  · have hpAll : publicPrecheck21 sAll = true := hpre_eq.trans hp
    have hz1 : z1 = eval H (callCode21 sAll 8 0 store) := by
      simp only [z1, honestCallGuarded21, honestCall21, hpAll, ↓reduceIte]
    have hz2 : z2 = eval H (callCode21 sOld 8 0 store) := by
      simp only [z2, honestCallGuarded21, honestCall21, hp, ↓reduceIte]
    rw [hz1, hz2]
    rcases callCode21_allSlots_eq_or_reached_pole pivot g layout rep pre index variant H s ndCheck hH sufficient 8 0 store with
      heq | ⟨j, usedStore, _, hj8, hreach, a, v, a', v', e1, e2, s1, s2, hnot⟩
    · exact Or.inl heq
    · right
      have hguard33 : guarded33 sOld store = call33 sOld 8 0 store := by
        unfold guarded33; rw [if_pos hp]
      have hs0 : sqPrefix40 0 = A40 + 1 := by unfold sqPrefix40; simp
      have hs1 : sqPrefix40 1 = A40 + 4 := by unfold sqPrefix40; simp
      have m1 : (((j, .prefixTranscript, A40 + 1), a), v) ∈
          (eval (nativeLabelHash36s H) (guarded33 sOld store)).1 := by
        rw [hguard33]
        apply reached_labelled39 H sOld 8 0 store j usedStore hreach
        rw [labelled_attempt_reads36s]
        exact List.mem_append_right _ (slot_event40 H sOld j usedStore .prefixTranscript (Or.inl rfl) (A40 + 1) (a, v) e1)
      have m2 : (((j, .prefixTranscript, A40 + 4), a'), v') ∈
          (eval (nativeLabelHash36s H) (guarded33 sOld store)).1 := by
        rw [hguard33]
        apply reached_labelled39 H sOld 8 0 store j usedStore hreach
        rw [labelled_attempt_reads36s]
        exact List.mem_append_right _ (slot_event40 H sOld j usedStore .prefixTranscript (Or.inl rfl) (A40 + 4) (a', v') e2)
      unfold hasAllSlotsPoleTrace
      rw [decide_eq_true_eq]
      exact ⟨⟨j, by omega⟩, _, m1, _, m2, by rw [hs0], by rw [hs1], s1, s2, hnot⟩
  · left
    have hpf : publicPrecheck21 sOld = false := Bool.eq_false_iff.mpr hp
    have hpfAll : publicPrecheck21 sAll = false := hpre_eq.trans hpf
    simp only [z1, z2, honestCallGuarded21, hpf, hpfAll, Bool.false_eq_true, ↓reduceIte, eval, hfail_eq, and_self]

/-! ## 3. Collision-Free `Glob38` Decode: `hasAllSlotsPoleTrace` → `poleTC45AllSlots` -/

theorem poleTrace_glob38_imp_poleTC45 {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (t : Fin 8 → Slice38 s store)
    (G : Glob38 s store sigma (rhoT38 s store t))
    (hpole : hasAllSlotsPoleTrace pre index variant rep
      (G.g.evs.map (fun e => (e.ra, e.val)), G.g.out) = true) :
    (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
    (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store) ∧
    ∃ k : Fin 8, poleTC45AllSlots s store rep pre index variant (t k).1 := by
  unfold hasAllSlotsPoleTrace at hpole
  rw [decide_eq_true_eq] at hpole
  obtain ⟨k, e0, he0, e1, he1, hlab0, hlab1, ⟨u0, hsh0⟩, ⟨u1, hsh1⟩, hnot⟩ := hpole
  obtain ⟨ev0, hev0, rfl⟩ := List.mem_map.mp he0
  obtain ⟨ev1, hev1, rfl⟩ := List.mem_map.mp he1
  dsimp only at hlab0 hlab1 hsh0 hsh1 hnot
  have hc0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) := by
    have h := event_cover40 G ev0 hev0
    rw [hlab0] at h
    exact h
  have hc1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store) := by
    have h := event_cover40 G ev1 hev1
    rw [hlab1] at h
    exact h
  have hs0 : sqPrefix40 0 = posPrefix40 0 1 := by unfold sqPrefix40 posPrefix40; simp
  have hs1 : sqPrefix40 1 = posPrefix40 1 1 := by unfold sqPrefix40 posPrefix40; simp
  have hval0 : ev0.val = rhoT38 s store t (k.val, .prefixTranscript, sqPrefix40 0) := by
    have site := site_prefix_pos40 0 1 (by omega) (by omega)
    have fv := (tc_first40 G ev0 hev0 .squeeze (by rw [hsh0]; exact squeeze_shape35 _ _) (by decide)
      (by rw [hlab0, hs0, site]; simp) (by rw [hlab0, hs0, site]; simp)
      (fun e' _ h => by
        rw [hlab0, hs0, site] at h
        have hr := site_prefix_row40 e'.ra.1.2.1 e'.ra.1.2.2 0 1 (by omega) h
        rw [hlab0, hs0]
        exact Prod.ext hr.1 (by rw [hr.2]; rfl))).2
    rw [hlab0] at fv
    exact fv
  have hval1 : ev1.val = rhoT38 s store t (k.val, .prefixTranscript, sqPrefix40 1) := by
    have site := site_prefix_pos40 1 1 (by omega) (by omega)
    have fv := (tc_first40 G ev1 hev1 .squeeze (by rw [hsh1]; exact squeeze_shape35 _ _) (by decide)
      (by rw [hlab1, hs1, site]; simp) (by rw [hlab1, hs1, site]; simp)
      (fun e' _ h => by
        rw [hlab1, hs1, site] at h
        have hr := site_prefix_row40 e'.ra.1.2.1 e'.ra.1.2.2 1 1 (by omega) h
        rw [hlab1, hs1]
        exact Prod.ext hr.1 (by rw [hr.2]; rfl))).2
    rw [hlab1] at fv
    exact fv
  have htc0 := tc_prefix_pos40 0 (by omega)
  have htc1 := tc_prefix_pos40 1 (by omega)
  have hkmod : (⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hlam : lambda40 (tcReader40 (guarded33 s store) (t k).1) = Semantic.sample ev0.val := by
    unfold lambda40
    rw [tcReader40_eq _ _ _ _ hc0 htc0, ← hkmod, ← rhoT38_tc40 t k.val _ _ hc0 htc0, hval0]
  have hchi : chi40 (tcReader40 (guarded33 s store) (t k).1) = Semantic.sample ev1.val := by
    unfold chi40
    rw [tcReader40_eq _ _ _ _ hc1 htc1, ← hkmod, ← rhoT38_tc40 t k.val _ _ hc1 htc1, hval1]
  refine ⟨hc0, hc1, k, ?_⟩
  unfold poleTC45AllSlots
  rw [hlam, hchi]
  exact hnot

/-! ## 4. Corrected Quick Provider (`quickProviderAllSlots`) & Row-Input Alignment -/

/-- Corrected quick model native code: uses `instance23AllSlots` (`helperAllSlots23` and
fixed `realModelEarlyGuard`) with `publicCheck := ndCheck`. -/
def quickNativeCodeAllSlots {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (_ : Nat) (_ : Unit) (_ : ManySpend.Request) (x : AspisRR.Public)
    (w : ManySpend.Witness F) (pc : PC50) (st : WalletStore)
    (_ : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Program Bytes State (Reply Wire × WalletStore) :=
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50
      (quickNDModel
        (instance23AllSlots pivot g base layout words tower (canonicalRep22 base words tower) ext
          w.pre w.index w.variant terminal w.data x st.history domain queryPoint foldPoint
          traceGuard guard4 allocateWeights allocateEvaluation)
        ndCheck) pc) st.nonces))).bind fun z =>
    .done (attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store})

/-- Corrected quick model provider: uses `quickNativeCodeAllSlots` (`helperAllSlots23` +
fixed `realModelEarlyGuard`) on the real side and `providerWithAG` with fixed `realModelEarlyGuard`,
`tg`, and `fun ch => g4 ch && ndCheck ch` on the simulated side. -/
def quickProviderAllSlots {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) :=
  let baseRP := providerWithAG attAdapter rows fallback entry side rel initial simInitial
    A realModelEarlyGuard tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
  { baseRP with
    base := { baseRP.base with
      code := fun i c r x w pc st seed =>
        let j := Multi.lookup rows fallback x
        let row := rows j
        let P := row.protocol
        quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.traceGuard g4 ndCheck P.domain row.aw row.ae serialize
          i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }

/-- Simulated-world observation equality between `quickProviderAllSlots` and `providerWithAG`
(zero loss: identical simulator). -/
theorem quickProviderAllSlots_pobservation_sim_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simSt0 : WalletStore)
    (A : Nat → Fin 16 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 simSt0 A tg g4 ndCheck
      cost charges serialize exposed
    let RPd := providerWithAG attAdapter rows fallback entry side rel st0 simSt0 A
      realModelEarlyGuard tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
    pobservation (pexecution RPq env .simulated () C d) =
    pobservation (pexecution RPd env .simulated () C d) :=
  congrArg pobservation (pexecution_simulated_congr_code _ _ env () C d)

/-- Generic real-world observation equality for `quickProviderAllSlots` against any per-row
`callFn` agreeing with `honestCallGuarded21 (withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc)`.
Direct all-slots analog of `R2LAsm3Quick.real_quickProvider_obs_eq_with_call`. -/
theorem real_quickProviderAllSlots_obs_eq_with_call
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (callFn : Fin m → AspisRR.Public → Hash → PC50 → Store → Reply Wire × Store)
    (hcallEq : ∀ (idx : Fin m) (H : Hash) (pc : PC50) (store : Store),
      sourcePublicCheck (rows idx).publicInput = true →
      callFn idx (rows idx).publicInput H pc store =
        let z := eval H (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc) store)
        (AttProvider.nativeReply serialize (rows idx).publicInput pc z.2, z.2.store))
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 simInitial
      A tg g4 ndCheck cost charges serialize exposed
    PTOP.R2L.Asm2.campaignLoopGen
      (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
      (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
      rel.relation
      (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
      env d C () st0.nonces 0 0 0 =
    pobservation (pexecution RPq env .real () C d) := by
  intro RPq
  have hinit : RPq.base.initial = st0 := rfl
  have h0 := PTOP.R2L.Asm2.pobservation_pexecution_real_eq_gen RPq WalletStore.nonces
    (fun _ _ r => r.publicInput)
    (fun _ r => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun sc => sc.realCoins)
    (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl)
    (fun d' i c r st hallow => by
      cases c
      let idx := Multi.lookup rows fallback r.publicInput
      let pc := (d'.samplerCoins i).realCoins
      let w := Multi.scheduleFamily rows entry r.note
      have hidx : idx = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
      have hx : r.publicInput = (rows idx).publicInput := by rw [hallow.2, hidx]
      have hw : w = (rows idx).witness := by
        change (rows (entry r.note)).witness = (rows idx).witness; rw [hidx]
      have hwf : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hallow.1
      have h1 := OperationalJoin.run_receipt (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Ctx := Unit)
        (honestCallGuarded21 (withCoins50
          (quickNDModel
            (instance23AllSlots pivot (rows idx).protocol.g (rows idx).protocol.base
              (protocolLayout (rows idx).protocol) (rows idx).protocol.words
              (rows idx).protocol.tower
              (canonicalRep22 (rows idx).protocol.base (rows idx).protocol.words (rows idx).protocol.tower)
              (rows idx).protocol.ext w.pre w.index w.variant (rows idx).protocol.terminal
              w.data r.publicInput st.history
              (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
              (rows idx).protocol.traceGuard g4 (rows idx).aw (rows idx).ae)
            ndCheck) pc) st.nonces)
        d'.oracle (.code i)
        (fun z => (attAdapter.nativeReply serialize r.publicInput pc z.2,
          {(retainReads st z.1) with nonces := z.2.store}))
      have hfst : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1 =
          let z := eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel
              (instance23AllSlots pivot (rows idx).protocol.g (rows idx).protocol.base
                (protocolLayout (rows idx).protocol) (rows idx).protocol.words
                (rows idx).protocol.tower
                (canonicalRep22 (rows idx).protocol.base (rows idx).protocol.words (rows idx).protocol.tower)
                (rows idx).protocol.ext w.pre w.index w.variant (rows idx).protocol.terminal
                w.data r.publicInput st.history
                (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
                (rows idx).protocol.traceGuard g4 (rows idx).aw (rows idx).ae)
              ndCheck) pc) st.nonces)
          (AttProvider.nativeReply serialize r.publicInput pc z.2,
            {(retainReads st z.1) with nonces := z.2.store}) := by
        dsimp only [RPq, quickProviderAllSlots, quickNativeCodeAllSlots]
        exact congrArg Prod.fst h1
      have hrec :
          withCoins50 (quickNDModel
            (instance23AllSlots pivot (rows idx).protocol.g (rows idx).protocol.base
              (protocolLayout (rows idx).protocol) (rows idx).protocol.words
              (rows idx).protocol.tower
              (canonicalRep22 (rows idx).protocol.base (rows idx).protocol.words (rows idx).protocol.tower)
              (rows idx).protocol.ext (rows idx).witness.pre (rows idx).witness.index (rows idx).witness.variant
              (rows idx).protocol.terminal (rows idx).witness.data (rows idx).publicInput st.history
              (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
              (rows idx).protocol.traceGuard g4 (rows idx).aw (rows idx).ae) ndCheck) pc =
          { withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc with
            history := st.history } := by
        dsimp only [withCoins50, quickNDModel, instance23AllSlots, rowQuickInputAllSlots, rowQuickInput,
          ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
      have hhist :
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel
              (instance23AllSlots pivot (rows idx).protocol.g (rows idx).protocol.base
                (protocolLayout (rows idx).protocol) (rows idx).protocol.words
                (rows idx).protocol.tower
                (canonicalRep22 (rows idx).protocol.base (rows idx).protocol.words (rows idx).protocol.tower)
                (rows idx).protocol.ext (rows idx).witness.pre (rows idx).witness.index (rows idx).witness.variant
                (rows idx).protocol.terminal (rows idx).witness.data (rows idx).publicInput st.history
                (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
                (rows idx).protocol.traceGuard g4 (rows idx).aw (rows idx).ae)
              ndCheck) pc) st.nonces)).2 =
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc) st.nonces)).2 := by
        rw [hrec]
        exact PTOP.R2L.Asm2.honestCallGuarded21_history_indep d'.oracle
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc)
          st.history st.nonces
      have hce := hcallEq idx d'.oracle pc st.nonces hwf
      change ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1.1 = _ ∧
        ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1.2.nonces = _
      rw [hfst]
      dsimp only
      rw [hx, hw, hhist, Multi.lookup_entry rows fallback distinct idx]
      change _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).1 ∧
        _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).2
      rw [hce]
      exact ⟨rfl, rfl⟩)
    env () C d
  rw [hinit] at h0
  exact h0

#print axioms honestCallGuarded21_allSlots_eq_or_poleTrace
#print axioms poleTrace_glob38_imp_poleTC45
#print axioms quickProviderAllSlots_pobservation_sim_eq
#print axioms real_quickProviderAllSlots_obs_eq_with_call

end ManySpend.Quick.AllSlots
