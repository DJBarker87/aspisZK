import ComposeStop46P
import R2LS57ModelDef
import R2LAsm3Quick

/-!
# Source-Faithful Stage 6 Helper Model & Refusal-Bound Transport (`R2LRepairHelperModel`)

Defines the explicitly named source-faithful successor to `ComposeArithmetic23P.helperClear23` /
`helper23`, matching emitted Rust `host_semantic::no_pole` (`crates/aspis-r1-cost-probe/src/host_semantic.rs:485-648`):

1. `helperClearAllSlots23`: checks `chi ≠ row.producerValues k` and `chi ≠ row.consumerValues k`
   for ALL 4 static slots (`k : Fin 2`, producer and consumer) on every copy-active row, ignoring
   slot weights. Because `TraceReadDecomposeP.accumulated` (via `R0P.copyAccumulateEndpoint`)
   already places every registry link into its static slot ignoring weights and leaves unused
   slots at `0`, this captures:
   - unused zero slots (`chi = 0`),
   - nonzero zero-weight slots (variant- or append-inactive endpoints), and
   - overwritten slots (where `pool_v1_pair_forest_copy_rows_v1` overwrites a zero-weight slot).
2. `helperAllSlots23`: returns `.ok (List.ofFn helperR)` when `helperClearAllSlots23` holds and
   `.error .activePole` otherwise (never `.error .publicError`).
3. `realModelEarlyGuard`: concrete round-9 early guard matching `Pin3Con.NoActivePole`
   (`ExtraFullRank ∧ early16 ∧ earlySearch`).
4. `instance23AllSlots` & `rowQuickInputAllSlots`: `instance23` / `rowQuickInput` updated with
   `helperAllSlots23` and `realModelEarlyGuard` (preserving `ComposeArithmetic23P.helper23` and
   `R2LJoinNoPoleCounterexample` untouched).
5. Downstream transport & explicit bad-pole refusal bound:
   - `helperClearAllSlots23_imp_helperClear23`, `helperAllSlots23_ok_imp_helper23_ok`,
     `padded_helper27_allSlots` (every accepting-path consumer transports verbatim);
   - `clear_bad_card45_allSlots`, `added_bad_poles_card_allSlots`, `bad_Q_card45_allSlots`,
     `pole_mass45_allSlots`, and `stop_bound_exec46_allSlots` proving the exact refusal-mass bound
     `≤ 4096 * fibre45 / 2^256` directly for `helperClearAllSlots23` without silently reusing
     the old `helperClear23` theorem.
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

/-- Source-faithful copy-helper pole-freeness predicate matching Rust `host_semantic::no_pole`
(`host_semantic.rs:485-648`) and Lean `NoPole`: on every copy-active row `r`, `chi` differs from
all 4 static slot values (producer slots 0, 1 and consumer slots 0, 1), regardless of slot weight.
Covers unused zero slots (`chi = 0`), nonzero zero-weight slots, and overwritten slots. -/
def helperClearAllSlots23 {F : Type} [Field F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lambda chi : F) : Prop :=
  ∀ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) →
    let row := TraceReadDecomposeP.accumulated (fun l => pre ⟨l.val, by omega⟩ r)
      (R0P.copySelectors (R0P.rowSel (R0P.rowOf r))) lambda index variant
    (∀ k : Fin 2, chi ≠ row.producerValues k) ∧
    (∀ k : Fin 2, chi ≠ row.consumerValues k)

/-- Source-faithful Stage 6 helper callback matching emitted Rust `build_with_material.closure_1`
on a valid compiled payment: returns `.ok (List.ofFn helperR)` iff `helperClearAllSlots23` holds,
and `.error .activePole` otherwise (never `.error .publicError`). -/
def helperAllSlots23 {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) : Semantic.Helper :=
  fun lambda chi =>
    if helperClearAllSlots23 pre index variant (rep lambda) (rep chi) then
      .ok (List.ofFn (fun k => rep.symm
        (TraceValidityP.helperR pre index variant (rep lambda) (rep chi) (layout.phys k))))
    else .error .activePole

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
    helperClear23 pre index variant lambda chi := by
  intro r hr
  obtain ⟨hp, hc⟩ := h r hr
  exact ⟨fun k _ => hp k, fun k _ => hc k⟩

/-- Whenever `helperAllSlots23` succeeds with `.ok raw`, old `helper23` succeeds with the exact
same `raw`. Thus every downstream consumer conditioned on `.ok raw` transports directly. -/
theorem helperAllSlots23_ok_imp_helper23_ok {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (lambda chi : Semantic.Q) (raw : List Q4)
    (h : helperAllSlots23 pivot g layout rep pre index variant lambda chi = .ok raw) :
    helper23 pivot g layout rep pre index variant lambda chi = .ok raw := by
  unfold helperAllSlots23 at h
  split_ifs at h with hclear
  · unfold helper23
    rw [if_pos (helperClearAllSlots23_imp_helperClear23 pre index variant _ _ hclear)]
    exact h

/-- `helperAllSlots23` never returns `.error .publicError`. -/
theorem helperAllSlots23_ne_publicError {F E : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Semantic.Q ≃ₑ F)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (lambda chi : Semantic.Q) :
    helperAllSlots23 pivot g layout rep pre index variant lambda chi ≠ .error .publicError := by
  unfold helperAllSlots23
  split_ifs <;> intro h <;> cases h

/-- Direct transport of `ComposeArithmetic27P.padded_helper27` to `helperAllSlots23`. -/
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
      columnsAt23 pivot g base layout words tower pre index variant r (rep lambda) (rep chi) 26 row :=
  padded_helper27 (pivot := pivot) (g := g) (base := base) (layout := layout) (words := words)
    (tower := tower) (rep := rep) (pre := pre) (index := index) (variant := variant)
    terminalShape addLaw r lambda chi raw hs
    (helperAllSlots23_ok_imp_helper23_ok pivot g layout rep pre index variant lambda chi raw helper)
    padded

/-! ## 3. Bad-Pole Sets, Added Refusal Contribution & `ComposeStop45P`/`46P` Bound Transport -/

/-- Exact bad-pole set for `helperClearAllSlots23` at challenge `lam`: cardinality is at most
`4096` (`1024` rows × `4` static slots), proved directly without silently reusing `clear_bad_card45`. -/
theorem clear_bad_card45_allSlots {F : Type} [Field F] [Fintype F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lam : F) :
    (Finset.univ.filter (fun chi : F => ¬ helperClearAllSlots23 pre index variant lam chi)).card ≤ 4096 := by
  have hsub :
      (Finset.univ.filter (fun chi : F => ¬ helperClearAllSlots23 pre index variant lam chi)) ⊆
      Finset.univ.image (poleValue45 pre index variant lam) := by
    intro chi hchi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hchi
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_contra hno
    apply hchi
    intro r _
    refine ⟨?_, ?_⟩
    · intro k heq
      exact hno ⟨(r, k, true), by simp [poleValue45, row45, heq]⟩
    · intro k heq
      exact hno ⟨(r, k, false), by simp [poleValue45, row45, heq]⟩
  calc _ ≤ (Finset.univ.image (poleValue45 pre index variant lam)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (TraceRows × Fin 2 × Bool)).card := Finset.card_image_le
    _ = 4096 := by simp [TraceRows]

/-- Explicit decomposition of the added refusal set `NewBad(lam) \ OldBad(lam)` (every `chi`
matching a zero-weight, unused-zero, or overwritten static slot on a copy-active row):
`OldBad(lam) ⊆ NewBad(lam)` and the combined bad-pole set `NewBad(lam)` (hence also the added
refusal set) has cardinality `≤ 4096`. -/
theorem added_bad_poles_card_allSlots {F : Type} [Field F] [Fintype F]
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant) (lam : F) :
    let oldBad := Finset.univ.filter (fun chi : F => ¬ helperClear23 pre index variant lam chi)
    let newBad := Finset.univ.filter (fun chi : F => ¬ helperClearAllSlots23 pre index variant lam chi)
    oldBad ⊆ newBad ∧
    (newBad \ oldBad).card ≤ 4096 ∧
    newBad.card ≤ 4096 ∧
    (∀ chi ∈ newBad \ oldBad,
      ∃ r : TraceRows, R0P.CopyActiveRow (R0P.rowOf r) ∧
        let row := row45 pre index variant lam r
        (∃ k : Fin 2, row.producerWeights k = 0 ∧ chi = row.producerValues k) ∨
        (∃ k : Fin 2, row.consumerWeights k = 0 ∧ chi = row.consumerValues k)) := by
  intro oldBad newBad
  have hsub : oldBad ⊆ newBad := by
    intro chi hchi
    simp only [oldBad, newBad, Finset.mem_filter, Finset.mem_univ, true_and] at hchi ⊢
    intro hall
    exact hchi (helperClearAllSlots23_imp_helperClear23 pre index variant lam chi hall)
  have hnew : newBad.card ≤ 4096 := clear_bad_card45_allSlots pre index variant lam
  have hdiff : (newBad \ oldBad).card ≤ 4096 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) hnew
  refine ⟨hsub, hdiff, hnew, ?_⟩
  intro chi hchi
  rw [Finset.mem_sdiff] at hchi
  have hnot_all : ¬ helperClearAllSlots23 pre index variant lam chi :=
    (Finset.mem_filter.mp hchi.1).2
  have hold : helperClear23 pre index variant lam chi := by
    by_contra h
    exact hchi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  by_contra hnone
  apply hnot_all
  intro r hr
  obtain ⟨hp_old, hc_old⟩ := hold r hr
  refine ⟨fun k heq => ?_, fun k heq => ?_⟩
  · by_cases hw : (row45 pre index variant lam r).producerWeights k = 0
    · exact hnone ⟨r, hr, Or.inl ⟨k, hw, heq⟩⟩
    · exact hp_old k hw heq
  · by_cases hw : (row45 pre index variant lam r).consumerWeights k = 0
    · exact hnone ⟨r, hr, Or.inr ⟨k, hw, heq⟩⟩
    · exact hc_old k hw heq

/-- Bad `Semantic.Q` cardinality bound (`≤ 4096`) for `helperClearAllSlots23`. -/
theorem bad_Q_card45_allSlots {F : Type} [Field F] [Fintype F]
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (lam : PVSim.Semantic.Q) :
    (Finset.univ.filter (fun chi : PVSim.Semantic.Q =>
      ¬ helperClearAllSlots23 pre index variant (rep lam) (rep chi))).card ≤ 4096 := by
  refine le_trans (Finset.card_le_card_of_injOn rep ?_ (fun a _ b _ h => rep.injective h))
    (clear_bad_card45_allSlots pre index variant (rep lam))
  intro chi hchi
  rw [Finset.mem_coe, Finset.mem_filter] at hchi ⊢
  exact ⟨Finset.mem_univ _, hchi.2⟩

/-- Pole event on the TC slice for `helperClearAllSlots23`. -/
def poleTC45AllSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (x : TCIndex33 (guarded33 s store) → State) : Prop :=
  ¬ helperClearAllSlots23 pre index variant (rep (lambda40 (tcReader40 (guarded33 s store) x)))
    (rep (chi40 (tcReader40 (guarded33 s store) x)))

/-- Exact TC-slice refusal mass bound for `helperClearAllSlots23`: at most
`4096 * fibre45 / 2^256` (proved directly via `mass_pole45` + `bad_Q_card45_allSlots`). -/
theorem pole_mass45_allSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (h0 : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store))
    (h1 : (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)) :
    mass (uniform : JointTape22 (TCs42 s store) (JIndex33 (guarded33 s store) → State)
        (TRIndex33 (guarded33 s store) → State) → ℚ)
      (fun t => poleTC45AllSlots s store rep pre index variant t.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by
  rw [mass_fst45 (A := TCs42 s store)
    (B := (JIndex33 (guarded33 s store) → State) × (TRIndex33 (guarded33 s store) → State))
    (fun x => poleTC45AllSlots s store rep pre index variant x)]
  let a : TCIndex33 (guarded33 s store) :=
    ⟨⟨(Block33.prefixTranscript, sqPrefix40 0), h0⟩, tc_prefix_pos40 0 (by omega)⟩
  let b : TCIndex33 (guarded33 s store) :=
    ⟨⟨(Block33.prefixTranscript, sqPrefix40 1), h1⟩, tc_prefix_pos40 1 (by omega)⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg (fun z : TCIndex33 (guarded33 s store) => z.val.val.2) h
    exact sqPrefix_ne45 this
  have hev : ∀ x : TCs42 s store, poleTC45AllSlots s store rep pre index variant x ↔
      (¬ helperClearAllSlots23 pre index variant
        (rep (PVSim.Semantic.sample (x a))) (rep (PVSim.Semantic.sample (x b)))) := by
    intro x
    unfold poleTC45AllSlots lambda40 chi40
    rw [tcReader40_eq _ _ _ _ h0 (tc_prefix_pos40 0 (by omega)),
      tcReader40_eq _ _ _ _ h1 (tc_prefix_pos40 1 (by omega))]
  have := mass_pole45 (ι := TCIndex33 (guarded33 s store)) a b hab
    (fun lam chi => ¬ helperClearAllSlots23 pre index variant (rep lam) (rep chi)) 4096
    (fun lam => by convert bad_Q_card45_allSlots rep pre index variant lam)
  have hc : (Fintype.card State45 : ℕ) = 256^32 := card_state45
  rw [hc] at this
  have e : (fun x : TCs42 s store => poleTC45AllSlots s store rep pre index variant x) =
      (fun x : TCIndex33 (guarded33 s store) → State45 =>
        ¬ helperClearAllSlots23 pre index variant
          (rep (PVSim.Semantic.sample (x a))) (rep (PVSim.Semantic.sample (x b)))) := by
    funext x; exact propext (hev x)
  rw [e]; exact this

/-- `helperAllSlots23` refuses with `.activePole` only when `¬ helperClearAllSlots23`. -/
theorem helper_pole46_allSlots {F E : Type} [Field F] [Field E] {C D : Type}
    (pivot : Fin 10 → Bool) (s : CallInputs21 C D)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (hH : s.helper = helperAllSlots23 pivot g layout rep pre index variant) :
    ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClearAllSlots23 pre index variant (rep lam) (rep chi) := by
  intro lam chi h hc
  rw [hH] at h
  unfold helperAllSlots23 at h
  rw [if_pos hc] at h
  cases h

/-- Pointwise executed-stop classification for `helperAllSlots23`. -/
theorem exec_pole_point46_allSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClearAllSlots23 pre index variant (rep lam) (rep chi))
    (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (j : Fin 8) (t : Fin 8 → Slice38 s store) (nb : ¬ BadT38 s store sigma t)
    (hx : ExecStop46 s store sigma publish0 j t) :
    poleTC45AllSlots s store rep pre index variant (t j).1 ∨ CheckedCut45 s store sigma j.val (t j) := by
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

/-- Executed stop-bound transport (`StopBoundExec46`) for `helperAllSlots23`:
proves the exact `4096 * fibre45 / 2^256 + epsChk` bound directly without reusing `helperClear23`. -/
theorem stop_bound_exec46_allSlots {F : Type} [Field F] [Fintype F] {C D : Type}
    (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (rep : PVSim.Causal.Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (hhelper : ∀ lam chi, s.helper lam chi = .error .activePole →
      ¬ helperClearAllSlots23 pre index variant (rep lam) (rep chi))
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
  have hp : mass (uniform : Slice38 s store → ℚ) (fun x => poleTC45AllSlots s store rep pre index variant x.1) ≤
      ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) :=
    pole_mass45_allSlots s store rep pre index variant h0 h1
  have hk : mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) ≤ epsChk := hChk j
  calc mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => ¬ BadT38 s store sigma t ∧ ExecStop46 s store sigma publish0 j t)
      ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
        (fun t => poleTC45AllSlots s store rep pre index variant (t j).1 ∨ CheckedCut45 s store sigma j.val (t j)) :=
        mass_mono _ hw (fun t ht => exec_pole_point46_allSlots s store sigma publish0 rep pre index variant
          hhelper guard precheck c2width j t ht.1 ht.2)
    _ ≤ mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => poleTC45AllSlots s store rep pre index variant (t j).1) +
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ) (fun t => CheckedCut45 s store sigma j.val (t j)) :=
        mass_union _ hw _ _
    _ = mass (uniform : Slice38 s store → ℚ) (fun x => poleTC45AllSlots s store rep pre index variant x.1) +
        mass (uniform : Slice38 s store → ℚ) (fun x => CheckedCut45 s store sigma j.val x) := by
        rw [mass_coord46 (S := Slice38 s store) j (fun x => poleTC45AllSlots s store rep pre index variant x.1),
          mass_coord46 (S := Slice38 s store) j (fun x => CheckedCut45 s store sigma j.val x)]
    _ ≤ _ := add_le_add hp hk

#print axioms helperClearAllSlots23_imp_helperClear23
#print axioms helperAllSlots23_ok_imp_helper23_ok
#print axioms helperAllSlots23_ne_publicError
#print axioms padded_helper27_allSlots
#print axioms clear_bad_card45_allSlots
#print axioms added_bad_poles_card_allSlots
#print axioms bad_Q_card45_allSlots
#print axioms pole_mass45_allSlots
#print axioms stop_bound_exec46_allSlots

end PTOP.R2L.Repair
end
