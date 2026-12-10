import ComposeStop46P
import R2LS57ModelDef
import R2LAsm3Quick

/-!
# Total Stage 6 Helper Model (`R2LRepairHelperModel`), HVZK pin step 3

The emitted prover builds the copy helper with `build_copy_logup_helper_total` (`0⁻¹ = 0`) and never
refuses, so the model helper is total:

1. `helperAllSlots23`: `.ok (List.ofFn helperR)` at EVERY `(lambda, chi)`; never `.error`.
   `helperAllSlots23_eq_helper23`: it is `ComposeArithmetic23P.helper23` (also total now).  Its relation to
   `R0P.HvzkModel.totalHelper` and to the emitted Rust is in `R2LRepairHelperTotalModel`.
2. `realModelEarlyGuard`: concrete round-9 early guard matching `Pin3Con.NoActivePole`
   (`ExtraFullRank ∧ early16 ∧ earlySearch`).
3. `instance23AllSlots` & `rowQuickInputAllSlots`: `instance23` / `rowQuickInput` with `helperAllSlots23` and
   `realModelEarlyGuard`.
4. `padded_helper27_allSlots` (accepting-path transport) and `helperAllSlots23_ne_publicError`.

RETIRED (they described the pole refusal that the emitted prover no longer performs):
`helperClearAllSlots23` is kept only as a NAME for a tautology (`helperClearAllSlotsLegacy23` holds the old
statement); `clear_bad_card45_allSlots`, `added_bad_poles_card_allSlots`, `bad_Q_card45_allSlots`,
`helper_pole46_allSlots`, `exec_pole_point46_allSlots` and `stop_bound_exec46_allSlots` are deleted;
`pole_mass45_allSlots` is proved by emptiness of the event (`poleTC45AllSlots_false`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttempt PTOP.SpecAttemptPivot
open PTOP.TraceModelP PTOP.TracePhysP PTOP.TraceReadDecomposeP PTOP.TraceValidityP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic27P PTOP.ComposeStop45P PTOP.ComposeStop46P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation34P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P
open PTOP.ComposeFactor39P PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P
open PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeTerminal31P PTOP.ComposeStaged32P
open PTOP.AspisPrivacyCertificate50P
open PTOP.LinkModel PTOP.LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic
open PrivacyGame PrivacyGame.Chain CallLawPivot
open PTOP.R2L PTOP.R2L.S57 PTOP.R2L.Asm3 PTOP.Satisfier PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal V1Close

local infix:25 " ≃ₑ " => _root_.Equiv
attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. Source-Faithful Helper & Concrete Round-9 Early Guard -/

/-- RETIRED (old model only): pole-freeness predicate of the removed Rust `host_semantic::no_pole`
(`host_semantic.rs:485-648`) and Lean `NoPole`: on every copy-active row `r`, `chi` differs from
all 4 static slot values (producer slots 0, 1 and consumer slots 0, 1), regardless of slot weight.
Covers unused zero slots (`chi = 0`), nonzero zero-weight slots, and overwritten slots. -/
def helperClearAllSlotsLegacy23 {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lambda chi : F) : Prop :=
  ∀ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) →
    let row := TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
      (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant
    (∀ k : Fin 2, chi ≠ row.producerValues k) ∧
    (∀ k : Fin 2, chi ≠ row.consumerValues k)

/-- HVZK pin, step 3: the emitted prover no longer tests for poles (`host_semantic::no_pole` is gone), so
`helperClearAllSlots23` is retained as a NAME for the tautology `Legacy ∨ ¬Legacy`
(`helperClearAllSlots23_true`). -/
def helperClearAllSlots23 {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lambda chi : F) : Prop :=
  helperClearAllSlotsLegacy23 pre index variant lambda chi ∨
    ¬ helperClearAllSlotsLegacy23 pre index variant lambda chi

theorem helperClearAllSlots23_true {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lambda chi : F) :
    helperClearAllSlots23 pre index variant lambda chi := Classical.em _


/-- Source-faithful Stage 6 total helper callback matching emitted Rust `build_with_material.closure_1`
under the muted-copy / total-helper pin: unconditionally returns `.ok (List.ofFn helperR)`
(never `.error .activePole`, never `.error .publicError`), where `0⁻¹ = 0` at poles. -/
def helperAllSlots23 {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) : Semantic.Helper :=
  fun lambda chi =>
    .ok (List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))))

/-- Concrete round-9 early guard matching emitted `prover::check_extra_mask_challenges`
(`prover.rs:1429-1436`, `Pin3Con.NoActivePole`: `ExtraFullRank ∧ early16 ∧ earlySearch`). -/
def realModelEarlyGuard (alpha : List Q4) : Bool :=
  open Classical in
  decide (Pin3Con.NoActivePole (PTOP.R2L.S57.q4ListToArray10 alpha))

/-- Source-faithful successor to `ComposeArithmetic23P.instance23`: replaces `helper23` with
`helperAllSlots23` and fixes `earlyGuard` to `realModelEarlyGuard`. All other callbacks
(`encoderC123`, `padding23`, `encodeC223`, `maskSum23`, `arithmetic423`, `arithmetic523`,
`traceGuard`, `guard4`, `publicCheck`) are unchanged. -/
def instance23AllSlots {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool) :
    CallInputs21 (ArithmeticColumns23 F) (Columns F 10) :=
  { instance23 pivot g base layout words tower rep ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint
      realModelEarlyGuard traceGuard guard4 allocateWeights allocateEvaluation with
    helper := helperAllSlots23 pivot g layout rep pre index variant }

/-- Source-faithful per-row quick input for a compiled payment schedule: identical to
`PTOP.R2L.Asm3.rowQuickInput` except `helper := helperAllSlots23` and
`earlyGuard := realModelEarlyGuard`. -/
def rowQuickInputAllSlots {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → ManySpend.Multi.Row pivot F E)
    (g4 : PublicChallenges7 → Bool) (j : Fin m) :
    CallInputs21 (ArithmeticColumns23 F) (Columns F 10) :=
  let row := rows j
  let P := row.protocol
  let baseInput := rowQuickInput rows g4 j
  { baseInput with
    helper := helperAllSlots23 pivot P.g (protocolLayout P)
      (canonicalRep22 P.base P.words P.tower)
      row.witness.pre row.witness.index row.witness.variant
    arith4 := arithmetic423 pivot P.g P.base (protocolLayout P)
      P.words P.tower (canonicalRep22 P.base P.words P.tower)
      row.witness.pre row.witness.index row.witness.variant P.terminal realModelEarlyGuard }

theorem rowQuickInputAllSlots_publicPrecheck21 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → ManySpend.Multi.Row pivot F E)
    (g4 ndCheck : PublicChallenges7 → Bool) (j : Fin m)
    (hwf : sourcePublicCheck (rows j).publicInput = true) (pc : PC50) :
    publicPrecheck21 (withCoins50 { rowQuickInputAllSlots rows g4 j with publicCheck := ndCheck } pc) = true := by
  simp only [publicPrecheck21, withCoins50, rowQuickInputAllSlots, rowQuickInput,
    ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23,
    hwf, decide_true, Bool.true_and]

theorem liftArith421_realModelEarlyGuard_eq (r : Nat) (alpha : List Q4)
    {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) :
    (liftArith421 (arithmetic423 pivot g base layout words tower rep pre index variant
      terminal realModelEarlyGuard)).extraMaskOk r alpha =
    if r = 9 then decide (Pin3Con.NoActivePole (PTOP.R2L.S57.q4ListToArray10 alpha)) else true :=
  rfl

/-! ## 2. Monotonicity & Accepting-Path Downstream Transport -/

/-- `helperClearAllSlots23` strictly strengthens `helperClear23`: every all-slots-clear pair
`(lambda, chi)` is weighted-slots-clear. -/
theorem helperClearAllSlots23_imp_helperClear23 {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lambda chi : F)
    (h : helperClearAllSlots23 pre index variant lambda chi) :
    helperClear23 pre index variant lambda chi :=
  helperClear23_true pre index variant lambda chi

/-- HVZK pin, step 3: the "all-slots" model helper IS the base model helper (both are total). -/
theorem helperAllSlots23_eq_helper23 {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) :
    helperAllSlots23 pivot g layout rep pre index variant =
      helper23 pivot g layout rep pre index variant := rfl

/-- `helperAllSlots23` never returns `.error .publicError` (it is total and always returns `.ok`). -/
theorem helperAllSlots23_ne_publicError {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (lambda chi : Semantic.Q) :
    helperAllSlots23 pivot g layout rep pre index variant lambda chi ≠ .error .publicError := by
  unfold helperAllSlots23
  intro h; cases h

/-- Direct proof of `ComposeArithmetic27P.padded_helper27` for the total helper `helperAllSlots23`
(no pole-avoidance hypothesis needed). -/
theorem padded_helper27_allSlots {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base)
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminalShape : TraceReadsP.TerminalShape pivot g)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (r : Ready21) (lambda chi : Q4) (raw hs : List Q4)
    (helper : helperAllSlots23 pivot g layout rep pre index variant lambda chi = .ok raw)
    (padded : Semantic.applyPadding (padding23 pivot g base layout words tower rep r) raw = .ok hs) :
    ∀ row : TraceRows, rep (hs.getD (layout.phys.symm row).val Semantic.zero) =
      columnsAt23 pivot g base layout words tower pre index variant r (rep lambda) (rep chi) 26 row := by
  have hraw : raw = List.ofFn (fun k => rep.symm
      (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))) :=
    (Except.ok.inj helper).symm
  have hp := padded
  rw [hraw] at hp
  unfold Semantic.applyPadding at hp
  split at hp
  · cases hp
  · have hhs : hs = List.ofFn (fun k => Semantic.add
        (rep.symm (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k)))
        ((padding23 pivot g base layout words tower rep r).values k)) := by
      have he := (Except.ok.inj hp).symm
      rw [← List.ofFn_eq_map, zip_ofFn27] at he
      exact he
    intro row
    rw [hhs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [dite_eq_left (layout.phys.symm row).isLt, Option.getD_some, addLaw,
      rep.apply_symm_apply, padding23, Equiv.apply_symm_apply]
    have hc := congrFun (helper_column27 pivot g base words layout tower pre index variant terminalShape
      r (rep lambda) (rep chi)) row
    change TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys (layout.phys.symm row)) +
      balanceColumnsAt pivot g.inactive (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)
        (readyPair23 pivot g base layout words tower r).2) 26 (layout.phys (layout.phys.symm row)) = _
    rw [Equiv.apply_symm_apply]
    exact hc.symm

/-! ## 3. (RETIRED pole-mass bounds; the pole event is empty) -/

/-- Pole event on the TC slice for `helperClearAllSlots23`. -/
def poleTC45AllSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) : Prop :=
  ¬ helperClearAllSlots23 pre index variant (rep (lambda40 (tcReader40 (guarded33 s store) x)))
    (rep (chi40 (tcReader40 (guarded33 s store) x)))

theorem poleTC45AllSlots_false {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) :
    ¬ poleTC45AllSlots s store rep pre index variant x :=
  fun h => h (helperClearAllSlots23_true _ _ _ _ _)

/-- The TC-slice refusal event is empty, so its mass is at most the old constant `4096 * fibre45 / 2^256`
(and in fact `0`). -/
theorem pole_mass45_allSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)) :
    mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ)
      (fun t => poleTC45AllSlots s store rep pre index variant t.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by
  have h0' : mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ)
      (fun t => poleTC45AllSlots s store rep pre index variant t.1) = 0 := by
    unfold mass
    apply Finset.sum_eq_zero
    intro x _
    simp [poleTC45AllSlots_false s store rep pre index variant]
  rw [h0']
  positivity

#print axioms helperClearAllSlots23_imp_helperClear23
#print axioms helperAllSlots23_eq_helper23
#print axioms helperAllSlots23_ne_publicError
#print axioms padded_helper27_allSlots
#print axioms poleTC45AllSlots_false
#print axioms pole_mass45_allSlots

end PTOP.R2L.Repair
end
