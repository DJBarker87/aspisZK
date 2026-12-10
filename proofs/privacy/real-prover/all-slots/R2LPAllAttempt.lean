import R2LRepairHelperModel
import AspisPrivacyCertificate62n1

/-! Equality of the corrected all-slots prover (`helperAllSlots23`) and the base prover model (`helper23`) at
the attempt, call and guarded-call level (HVZK pin, step 3: both helpers are total and equal, so the
pole-trace divergence alternative of the earlier statements, `hasAllSlotsPoleTrace`, is RETIRED), plus the
`quickProviderAllSlots` provider definition and its simulated-world and row-input alignment theorems. -/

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

/-! ## 1b. RETIRED pole-trace predicate (compat shim)

`hasAllSlotsPoleTrace` was the event that a reached attempt squeezed a `(lambda, chi)` that the old pole-refusing
helper rejected.  The emitted prover never refuses, so the event is empty: it is the constant `false`.  The
declaration is kept only so that the redirect-resistance modules that still name it compile; no privacy
headline depends on it. -/

def hasAllSlotsPoleTrace {F : Type} [Field F]
    (_pre : Columns F 10) (_index : Nat) (_variant : R0P.Variant)
    (_rep : Q4 ≃ₑ F) (_tr : Trace62 × CallResult21) : Bool := false

/-! ## 1. Attempt-, call- and guarded-call-level equality (no pole alternative) -/

theorem semantic_allSlots_eq {F E : Type} [Field F] [Field E]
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
        (helper23 pivot g layout rep pre index variant) pad enc mask) := by
  rw [helperAllSlots23_eq_helper23]

theorem attempt_allSlots_eq {F E : Type} [Field F] [Field E] {C D : Type}
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (hH : s.helper = helper23 pivot g layout rep pre index variant) :
    let sAll : CallInputs21 C D := { s with helper := helperAllSlots23 pivot g layout rep pre index variant }
    eval H (attemptCode21 sAll k st) = eval H (attemptCode21 s k st) := by
  intro sAll
  have h : sAll = s := by
    show ({ s with helper := helperAllSlots23 pivot g layout rep pre index variant } : CallInputs21 C D) = s
    rw [helperAllSlots23_eq_helper23, ← hH]
  rw [h]

theorem sourceTranscript36s_quickND_eq {C D : Type}
    (H : Hash) (s : CallInputs21 C D) (ndCheck : PublicChallenges7 → Bool) (k : Nat) (st : Store) :
    sourceTranscript36s H (quickNDModel s ndCheck) k st =
      sourceTranscript36s H (defaultWithND s ndCheck) k st := rfl

/-- `callCode21` for `{ quickNDModel s ndCheck with helper := helperAllSlots23 }` equals `callCode21` for
`defaultWithND s ndCheck` in reads, store and outcome (under `sufficient`). -/
theorem callCode21_allSlots_eq {F E : Type} [Field F] [Field E] {C D : Type}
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
    (z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k store
    simp [callCode21, eval]
  | succ n ih =>
    intro k store
    dsimp only
    let sQ := quickNDModel s ndCheck
    let sAll : CallInputs21 C D := { sQ with helper := helperAllSlots23 pivot g layout rep pre index variant }
    let sOld := defaultWithND s ndCheck
    have heq := attempt_allSlots_eq pivot g layout rep pre index variant H sQ k store hH
    have hnd := attemptCode21_quickND_eval s ndCheck sufficient H k store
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
        have htail := ih (k + 1) r1.2.store
        rw [← hstore]
        exact ⟨by rw [hreads, htail.1], htail.2.1, htail.2.2⟩
      | terminal _ => rw [ho2] at hout; exact False.elim hout
      | published _ => rw [ho2] at hout; exact False.elim hout
    | terminal t1 =>
      rw [ho1] at hout
      cases ho2 : r2.2.outcome with
      | refused _ => rw [ho2] at hout; exact False.elim hout
      | terminal t2 =>
        rw [ho2] at hout
        subst hout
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
        simp only [eval, terminalCall21, terminalOutcome21, ho1, ho2, hreads, hstore, and_self]

/-- Guarded-call equality of the all-slots and base models (under `sufficient`). -/
theorem honestCallGuarded21_allSlots_eq {F E : Type} [Field F] [Field E] {C D : Type}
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
    (z1.1 = z2.1 ∧ z1.2.store = z2.2.store ∧ z1.2.outcome = z2.2.outcome) := by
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
    exact callCode21_allSlots_eq pivot g layout rep pre index variant H s ndCheck hH sufficient 8 0 store
  · have hpf : publicPrecheck21 sOld = false := Bool.eq_false_iff.mpr hp
    have hpfAll : publicPrecheck21 sAll = false := hpre_eq.trans hpf
    simp only [z1, z2, honestCallGuarded21, hpf, hpfAll, Bool.false_eq_true, ↓reduceIte, eval, hfail_eq, and_self]

/-- Compat form of `honestCallGuarded21_allSlots_eq`: the pole-trace alternative is the constant `false`. -/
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
      (eval (nativeLabelHash36s H) (guarded33 sOld store)) = true :=
  Or.inl (honestCallGuarded21_allSlots_eq pivot g layout rep pre index variant H s ndCheck store hH sufficient)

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

#print axioms callCode21_allSlots_eq
#print axioms honestCallGuarded21_allSlots_eq
#print axioms honestCallGuarded21_allSlots_eq_or_poleTrace
#print axioms quickProviderAllSlots_pobservation_sim_eq
#print axioms real_quickProviderAllSlots_obs_eq_with_call

end ManySpend.Quick.AllSlots
