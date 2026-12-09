import PlatformWord
import CpLinkPole
import CpLinkRefusalCore2
import R2LModelPrelude

/-!
# Deliverable (2a): Compiled-Payment Refusal Link (`CpLinkRefusal`)

Instantiates `CpLinkRefusalCore.attemptCode21_refused_iff_generic` on the corrected all-slots model
for a compiled payment `c : CompiledPayment` (`attemptInput c pc`), connecting all 9 `Refusal21`
exits directly to G34/G35's `Refused fallback (realPole c)` plus 4 explicit rare events:

1. `MaskExhaustedRun` (`.maskExhausted` — Mismatch 1)
2. `DExhaustedRun` (`.dExhausted` — Mismatch 2)
3. `QueryExhaustedRun` (`.queryExhausted` — Mismatch 3)
4. `CircleRejectionRun` (`circle.isSome ∧ (t0.im = 0 ∨ t1.im = 0)` — Mismatch 4)

Plus `TerminalRun` (`.entropyOS`, `.entropyZero`, `.reservation`, allocation/defensive terminals),
explicitly separated from `ModelRefusedRun` (`entropy_and_reservation_not_refused`).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin
open PVSim.Semantic PVSim.Causal PVSim.SourceGuard
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.S57 PTOP.R2L.X8 PTOP.R2L.Model
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open AspisG33.Generic AspisG34.Pin3
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal
  CpLink.realPole ManySpend.Quick.realModelGuard4
  ManySpend.Quick.realModelTraceGuard ManySpend.Quick.realModelNonDegenerateCheck

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-! ## 1. Real-Circle Early-Guard Bridge -/

theorem issuedEarlyRecord_eq_realIssued (x : AttemptChallenge) :
    issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i)))) =
      realIssued (toRealPublicChallenges7 x) := by
  have horder : (issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).order =
      (realIssued (toRealPublicChallenges7 x)).order := rfl
  have hfirst : (issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).first =
      (realIssued (toRealPublicChallenges7 x)).first := rfl
  have hinact : (issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).inactive =
      (realIssued (toRealPublicChallenges7 x)).inactive := PTOP.QuickPin3.earlyInactive_eq_template
  have hshift : (issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).shift =
      (realIssued (toRealPublicChallenges7 x)).shift := PTOP.QuickPin3.earlyShift_eq_native
  have halpha : (issuedEarlyRecord (realIssued (toRealPublicChallenges7 x))
        (q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))))).alpha =
      (realIssued (toRealPublicChallenges7 x)).alpha := by
    funext i
    have h1 := q4ListToArray10_ofFn_getElem! x.alpha i
    have h2 : (realIssued (toRealPublicChallenges7 x)).alpha i = x.alpha i := by
      change realRep ((List.ofFn (fun j : Fin 10 => realRep.symm (x.alpha j))).getD i.val Semantic.zero) = x.alpha i
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [i.isLt, ↓reduceDIte, Option.getD_some, Equiv.apply_symm_apply]
    rw [h2]
    exact h1
  unfold issuedEarlyRecord at horder hfirst hinact hshift halpha ⊢
  cases h : realIssued (toRealPublicChallenges7 x)
  simp only [h] at horder hfirst hinact hshift halpha
  simp only [horder, hfirst, hinact, hshift, halpha]

theorem realModelEarlyGuard_false_iff_real
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (x : AttemptChallenge) :
    realModelEarlyGuard (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
      ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
      ¬ PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∨
      ¬ PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)) := by
  let pt := q4ListToArray10 (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i)))
  have hno := noActivePole_iff_model_early_guard R hAny hactive_masks
    (realIssued (toRealPublicChallenges7 x)) pt (q4ListToArray10_canonical _)
  rw [issuedEarlyRecord_eq_realIssued x] at hno
  have h8 : iota (absQM31 pt.val[8]!) = x.alpha 8 :=
    q4ListToArray10_ofFn_getElem! x.alpha ⟨8, by decide⟩
  have h9 : iota (absQM31 pt.val[9]!) = x.alpha 9 :=
    q4ListToArray10_ofFn_getElem! x.alpha ⟨9, by decide⟩
  rw [h8, h9] at hno
  unfold realModelEarlyGuard
  change decide (Pin3Con.NoActivePole pt) = false ↔ _
  rw [decide_eq_false_iff_not, hno]
  tauto


/-! ## 5. Instantiation on Compiled Payment `c : CompiledPayment` -/

/-- The corrected all-slots `CallInputs21` used by `attempt_outcome_target_quick_allSlots`. -/
def attemptInput (c : CompiledPayment) (pc : PC50) :=
  withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc

private theorem attemptInput_helper (c : CompiledPayment) (pc : PC50) :
    (attemptInput c pc).helper = (rowOf c realModelGuard4).helper := rfl

private theorem attemptInput_extraMaskOk (c : CompiledPayment) (pc : PC50) :
    (attemptInput c pc).arith4.extraMaskOk = realModelEarlyGuard := rfl

private theorem attemptInput_traceGuard (c : CompiledPayment) (pc : PC50) :
    (attemptInput c pc).traceGuard = c.effects.traceGuard := rfl

private theorem attemptInput_guard4 (c : CompiledPayment) (pc : PC50) :
    (attemptInput c pc).guard4 = realModelGuard4 := rfl

private theorem attemptInput_publicCheck (c : CompiledPayment) (pc : PC50) :
    (attemptInput c pc).publicCheck = realModelNonDegenerateCheck := rfl

/-- Full evaluation result of one attempt of `attemptCode21` on `(c, pc, H, store, k)`. -/
def attemptRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) :
    AttemptResult21 :=
  (eval H (attemptCode21 (attemptInput c pc) k.val store)).2

/-- Explicit map from one attempt run `(c, pc, H, store, k)` to `AspisG34.Pin3.AttemptChallenge`. -/
def challengeOfRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) :
    AttemptChallenge :=
  challengeOfRunGen (attemptInput c pc) H store k.val

/-- Rare Event 1 (Mismatch 1): mask-material stream sampler exhausted (`.maskExhausted`). -/
def MaskExhaustedRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  (attemptRun c pc H store k).outcome = .refused .maskExhausted

/-- Rare Event 2 (Mismatch 2): zero-factor `d` stream sampler exhausted (`.dExhausted`). -/
def DExhaustedRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  (attemptRun c pc H store k).outcome = .refused .dExhausted

/-- Rare Event 3 (Mismatch 3): row-31 query sampler exhausted (`.queryExhausted`). -/
def QueryExhaustedRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  (attemptRun c pc H store k).outcome = .refused .queryExhausted

/-- Rare Event 4 (Mismatch 4): circle sampling reached AND at least one raw parameter has `t.im = 0`
(covering both rejection reasons `1 + t^2 = 0` and `t.im = 0` of `circleTry4`). -/
def CircleRejectionRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  (runResult6Gen (attemptInput c pc) H store k.val).priorResult.circle.isSome = true ∧
  let t01 := runCircleParamsGen (attemptInput c pc) H store k.val
  t01.1.im = 0 ∨ t01.2.im = 0

/-- Non-refusal terminal exits (`.entropyOS`, `.entropyZero`, `.reservation`, allocation /
defensive terminals): distinct from all 9 `Refusal21` exits. -/
def TerminalRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  ∃ why : Terminal21, (attemptRun c pc H store k).outcome = .terminal why

/-- Model attempt refused (one of the 9 `Refusal21` exits). -/
def ModelRefusedRun (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) : Prop :=
  ∃ why : Refusal21, (attemptRun c pc H store k).outcome = .refused why

/-- **Core Refusal Link (Real Circle Map)**: on every non-terminal run of `attemptCode21`
on a compiled payment `c` with `c.effects.traceGuard = realModelTraceGuard`, `attemptCode21`
refuses **IF AND ONLY IF** one of the three sampler exhaustion events holds OR
`RefusedReal (realPole c) (challengeOfRun c pc H store k)` holds. -/
theorem attemptCode21_refused_iff_real
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8)
    (hnt : ¬ TerminalRun c pc H store k) :
    ModelRefusedRun c pc H store k ↔
      MaskExhaustedRun c pc H store k ∨
      DExhaustedRun c pc H store k ∨
      QueryExhaustedRun c pc H store k ∨
      RefusedReal (realPole c) (challengeOfRun c pc H store k) := by
  have h1 : ∀ l ch, (attemptInput c pc).helper l ch = .error .activePole →
      realRep ch ∈ realPole c (realRep l) := by
    intro l ch h
    have h' : (rowOf c realModelGuard4).helper l ch = .error .activePole := by
      simpa only [attemptInput_helper] using h
    exact (rowOf_helper_activePole_iff c realModelGuard4 l ch).mp h'
  have h2 : ∀ l ch raw, (attemptInput c pc).helper l ch = .ok raw →
      realRep ch ∉ realPole c (realRep l) := by
    intro l ch raw h
    have h' : (rowOf c realModelGuard4).helper l ch = .ok raw := by
      simpa only [attemptInput_helper] using h
    exact (rowOf_helper_ok_iff c realModelGuard4 l ch).mp ⟨raw, h'⟩
  have h3 : ∀ x : AttemptChallenge,
      (attemptInput c pc).arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
        ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
        ¬ PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∨
        ¬ PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)) := by
    intro x
    rw [attemptInput_extraMaskOk]
    exact realModelEarlyGuard_false_iff_real R hAny hactive_masks x
  exact attemptCode21_refused_iff_generic (attemptInput c pc) (realPole c)
    h1 h2 h3 ((attemptInput_traceGuard c pc).trans htg)
    (attemptInput_guard4 c pc) (attemptInput_publicCheck c pc)
    H store k.val hnt

/-- **Exact Refusal Link Against G34's `Refused fallback (realPole c)` Off `CircleRejectionRun`**:
on every non-terminal run outside `CircleRejectionRun`, `attemptCode21` refuses **IF AND ONLY IF**
`MaskExhaustedRun ∨ DExhaustedRun ∨ QueryExhaustedRun ∨ Refused fallback (realPole c) (challengeOfRun ...)`. -/
theorem attemptCode21_refused_iff_g34_off_circleRejection
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8)
    (hnt : ¬ TerminalRun c pc H store k)
    (hnc : ¬ CircleRejectionRun c pc H store k) :
    ModelRefusedRun c pc H store k ↔
      MaskExhaustedRun c pc H store k ∨
      DExhaustedRun c pc H store k ∨
      QueryExhaustedRun c pc H store k ∨
      Refused fallback (realPole c) (challengeOfRun c pc H store k) := by
  have hreal := attemptCode21_refused_iff_real R hAny hactive_masks c htg pc H store k hnt
  by_cases hcirc : (runResult6Gen (attemptInput c pc) H store k.val).priorResult.circle.isSome = true
  · have hgood : (challengeOfRun c pc H store k).t0.im ≠ 0 ∧ (challengeOfRun c pc H store k).t1.im ≠ 0 := by
      constructor <;> intro hz
      · exact hnc ⟨hcirc, Or.inl hz⟩
      · exact hnc ⟨hcirc, Or.inr hz⟩
    rw [hreal, refusedReal_iff_refused_of_good fallback (realPole c) _ hgood.1 hgood.2]
  · have hcirc_none : (runResult6Gen (attemptInput c pc) H store k.val).priorResult.circle = none := by
      cases hc : (runResult6Gen (attemptInput c pc) H store k.val).priorResult.circle
      · rfl
      · rw [hc] at hcirc; simp at hcirc
    have href : ModelRefusedRun c pc H store k := by
      cases ho : (attemptRun c pc H store k).outcome with
      | refused why => exact ⟨why, ho⟩
      | terminal why => exact absurd ⟨why, ho⟩ hnt
      | published p =>
          exact absurd (published_requires_circle_some (attemptInput c pc) H store k.val p ho) hcirc
    have ht01 : (challengeOfRun c pc H store k).t0 = (challengeOfRun c pc H store k).t1 := by
      change (runCircleParamsGen (attemptInput c pc) H store k.val).1 =
        (runCircleParamsGen (attemptInput c pc) H store k.val).2
      unfold runCircleParamsGen; rw [hcirc_none]
    have hRef : Refused fallback (realPole c) (challengeOfRun c pc H store k) :=
      Or.inr (Or.inl (by rw [ht01]))
    exact ⟨fun _ => Or.inr (Or.inr (Or.inr hRef)), fun _ => href⟩

/-- **Unconditional Refusal Inclusion**: for EVERY run `(c, pc, H, store, k)` (without assuming
`¬ TerminalRun` or `¬ CircleRejectionRun`), if `attemptCode21` refuses, then either G34's
`Refused fallback (realPole c)` holds of `challengeOfRun` OR one of the 4 explicit rare events holds. -/
theorem attemptCode21_refused_imp_g34_or_rare
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31)
    (pc : PC50) (H : Hash) (store : Store) (k : Fin 8)
    (href : ModelRefusedRun c pc H store k) :
    Refused fallback (realPole c) (challengeOfRun c pc H store k) ∨
    MaskExhaustedRun c pc H store k ∨
    DExhaustedRun c pc H store k ∨
    QueryExhaustedRun c pc H store k ∨
    CircleRejectionRun c pc H store k := by
  have hnt : ¬ TerminalRun c pc H store k := by
    rintro ⟨wt, ht⟩
    rcases href with ⟨wr, hr⟩
    rw [hr] at ht; cases ht
  by_cases hcr : CircleRejectionRun c pc H store k
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcr)))
  · have hiff := attemptCode21_refused_iff_g34_off_circleRejection R hAny hactive_masks
      c htg fallback pc H store k hnt hcr
    rcases hiff.mp href with hm | hd | hq | hr
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr (Or.inl hd))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    · exact Or.inl hr

/-! ## 6. Treatment of Entropy Failure and Reservation Refusal (NOT `Refusal21`) -/

/-- Entropy failures (`.entropyOS`, `.entropyZero`) and mask-nonce reservation failures
(`.reservation`) are terminal exits (`Terminal21`), NOT `Refusal21` exits. -/
theorem entropy_and_reservation_not_refused
    (c : CompiledPayment) (pc : PC50) (H : Hash) (store : Store) (k : Fin 8) :
    (∀ b : Bool, getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .error b →
      TerminalRun c pc H store k ∧ ¬ ModelRefusedRun c pc H store k) ∧
    (∀ sec : Secrets,
      getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec →
      PVSim.Prelude.reserve (answer H (ExtraFrame.statement (attemptInput c pc).publicInput.pubBytes))
        sec.nonce store = none →
      (attemptRun c pc H store k).outcome = .terminal .reservation ∧
      TerminalRun c pc H store k ∧ ¬ ModelRefusedRun c pc H store k) := by
  have hcoins : ((attemptInput c pc).data k.val).coins = coinsOf50 pc k := by
    simp [attemptInput, withCoins50, k.isLt]
  have havail : ((attemptInput c pc).data k.val).available = (c.effects.data k.val).available := by
    simp only [attemptInput, withCoins50, k.isLt, ↓reduceDIte]
    exact rowOf_available c realModelGuard4 k.val
  refine ⟨?_, ?_⟩
  · intro b herr
    have herr' : getSecrets ((attemptInput c pc).data k.val).coins
        ((attemptInput c pc).data k.val).available = .error b := by
      rw [hcoins, havail]; exact herr
    have h := (attemptCode21_exit_entropy (attemptInput c pc) H store k.val b herr').2
    have ho : (attemptRun c pc H store k).outcome = .terminal (if b then .entropyOS else .entropyZero) := by
      have h' := congrArg AttemptResult21.outcome h
      cases b <;> simpa [attemptRun] using h'
    refine ⟨⟨if b then .entropyOS else .entropyZero, ho⟩, ?_⟩
    rintro ⟨_, hr⟩; rw [ho] at hr; cases hr
  · intro sec hsec hres
    have hsec' : getSecrets ((attemptInput c pc).data k.val).coins
        ((attemptInput c pc).data k.val).available = .ok sec := by
      rw [hcoins, havail]; exact hsec
    have h := (attemptCode21_exit_reservation (attemptInput c pc) H store k.val sec hsec' hres).2
    have ho : (attemptRun c pc H store k).outcome = .terminal .reservation := by
      simpa [attemptRun] using congrArg AttemptResult21.outcome h
    refine ⟨ho, ⟨.reservation, ho⟩, ?_⟩
    rintro ⟨_, hr⟩; rw [ho] at hr; cases hr

#print axioms attemptCode21_refused_iff_real
#print axioms attemptCode21_refused_iff_g34_off_circleRejection
#print axioms attemptCode21_refused_imp_g34_or_rare
#print axioms entropy_and_reservation_not_refused

end CpLink
end
