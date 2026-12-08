import R2LAsm3PerCall
import R2LAsm2Campaign
import QuickProvider

/-! # R2LAsm3Quick — Emitted Quick-Prover Campaign Alignment against `ManySpend.Quick.quickProvider`

Note on `client-default` vs `client-quick`:
The published demo package (`client-quick`) differs from this package (`client-default`) ONLY
in which `AttemptCheck` instance the publication entry passes (`NonDegenerateCheck` instead of
`CoreCheck`). The core retry entry `prover.prove_masked_retrying_from_timed_with_digest` is
identical and polymorphic in `(chk : prover.AttemptCheck C)`. Accordingly, this module defines
`nonDegenerateCheckInst : prover.AttemptCheck Unit` with the exact emitted body of
`prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` (checking
`challenges.kappa.c1 != 0 && challenges.alpha0.c1 != 0`) and proves real-world campaign
observation equality for the core retry entry with that instance against
`ManySpend.Quick.quickProvider` (with `dec := realModelNonDegenerateCheck`,
`traceGuard := realModelTraceGuard`, `guard4 := realModelGuard4`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm3

open Aeneas Aeneas.Std ProverAspis Classical
open PTOP.R2L PTOP.Satisfier PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L.Asm PTOP.R2L.Asm2

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## `NonDegenerateCheck` Instance for the Core Retry Entry -/

/-- Exact body of `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck.accepted`
from the `client-quick` emission (`crates/aspis-r1-cost-probe/src/prover.rs:774-780`), using
`Unit` (`prover.NonDegenerateCheck := Unit`). -/
def nonDegenerateCheckAccepted
    (self : Unit)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges) :
    Result (Bool × Unit) := do
  let q ← aspis_core.field.wide_exact.WideExact.impl.c1 challenges.kappa
  let b ←
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q
      aspis_core.field.QM31.ZERO
  if b then
    let q1 ← aspis_core.field.wide_exact.WideExact.impl.c1 challenges.alpha0
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q1
        aspis_core.field.QM31.ZERO
    Result.ok (b1, self)
  else
    Result.ok (false, self)

/-- `AttemptCheck Unit` instance for `prover.NonDegenerateCheck` passed to the core retry entry
`prover.prove_masked_retrying_from_timed_with_digest`. The published demo package (`client-quick`)
differs from this package (`client-default`) only in which check instance the publication entry
passes, so the quick privacy statement is about the core retry entry with this instance. -/
@[reducible]
def nonDegenerateCheckInst : prover.AttemptCheck Unit :=
  { accepted := nonDegenerateCheckAccepted }

/-! ## Per-Row Quick Input and Generic `quickProvider` Observation Alignment -/

/-- Canonical per-row call input for the quick prover: uses the row's own witness, public input,
wallet history, `earlyGuard`, and `traceGuard`, together with the explicit `g4` guard (before
folding `ndCheck` into `guard4`). -/
def rowQuickInput {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (g4 : PublicChallenges7 → Bool) (j : Fin m) :=
  let row := rows j
  let P := row.protocol
  ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4 row.aw row.ae
    row.witness row.publicInput row.wallet.history

theorem rowQuickInput_publicPrecheck21 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (g4 ndCheck : PublicChallenges7 → Bool) (j : Fin m)
    (hwf : sourcePublicCheck (rows j).publicInput = true) (pc : PC50) :
    publicPrecheck21 (withCoins50 { rowQuickInput rows g4 j with publicCheck := ndCheck } pc) = true := by
  simp only [publicPrecheck21, withCoins50, rowQuickInput,
    ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23,
    hwf, decide_true, Bool.true_and]

private theorem rowQuickInput_available (U' : List CompiledPayment)
    (g4 : PublicChallenges7 → Bool) (idx : Fin (anyTable U').length) (k : Nat) :
    ((rowQuickInput (compiledRows (anyTable U')) g4 idx).data k).available =
      ((anyTable U')[idx].effects.data k).available :=
  rfl

private theorem quickNDModel_eq_update {C D : Type} (s : CallInputs21 C D)
    (ndCheck : PublicChallenges7 → Bool) :
    quickNDModel s ndCheck = { s with publicCheck := ndCheck } :=
  rfl

/-- Generic real-world observation equality for `quickProvider` against any per-row `callFn`
agreeing with `honestCallGuarded21 (withCoins50 (quickNDModel (rowQuickInput rows g4 idx) ndCheck) pc)`. -/
theorem real_quickProvider_obs_eq_with_call
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (callFn : Fin m → AspisRR.Public → Hash → PC50 → Store → Reply Wire × Store)
    (hcallEq : ∀ (idx : Fin m) (H : Hash) (pc : PC50) (store : Store),
      sourcePublicCheck (rows idx).publicInput = true →
      callFn idx (rows idx).publicInput H pc store =
        let z := eval H (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInput rows g4 idx) ndCheck) pc) store)
        (AttProvider.nativeReply serialize (rows idx).publicInput pc z.2, z.2.store))
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    let RPq := quickProvider rows fallback entry side rel st0 simInitial
      A eg tg g4 ndCheck cost charges serialize exposed
    campaignLoopGen
      (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
      (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
      rel.relation
      (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
      env d C () st0.nonces 0 0 0 =
    pobservation (pexecution RPq env .real () C d) := by
  intro RPq
  have hinit : RPq.base.initial = st0 := rfl
  have h0 := pobservation_pexecution_real_eq_gen RPq WalletStore.nonces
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
      have hx : r.publicInput = (rows idx).publicInput := by
        rw [hallow.2, hidx]
      have hw : w = (rows idx).witness := by
        change (rows (entry r.note)).witness = (rows idx).witness
        rw [hidx]
      have hwf : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hallow.1
      have h1 := OperationalJoin.run_receipt (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Ctx := Unit)
        (honestCallGuarded21 (withCoins50
          (quickNDModel
            (ManySpend.input pivot (rows idx).protocol.g (rows idx).protocol.base
              (protocolLayout (rows idx).protocol) (rows idx).protocol.words
              (rows idx).protocol.tower (rows idx).protocol.ext (rows idx).protocol.terminal
              (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
              (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard g4
              (rows idx).aw (rows idx).ae w r.publicInput st.history)
            ndCheck) pc) st.nonces)
        d'.oracle (.code i)
        (fun z => (attAdapter.nativeReply serialize r.publicInput pc z.2,
          {(retainReads st z.1) with nonces := z.2.store}))
      have hfst : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1 =
          let z := eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel
              (ManySpend.input pivot (rows idx).protocol.g (rows idx).protocol.base
                (protocolLayout (rows idx).protocol) (rows idx).protocol.words
                (rows idx).protocol.tower (rows idx).protocol.ext (rows idx).protocol.terminal
                (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
                (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard g4
                (rows idx).aw (rows idx).ae w r.publicInput st.history)
              ndCheck) pc) st.nonces)
          (AttProvider.nativeReply serialize r.publicInput pc z.2,
            {(retainReads st z.1) with nonces := z.2.store}) := by
        dsimp only [RPq, quickProvider, quickNativeCode]
        exact congrArg Prod.fst h1
      have hhist :
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel
              (ManySpend.input pivot (rows idx).protocol.g (rows idx).protocol.base
                (protocolLayout (rows idx).protocol) (rows idx).protocol.words
                (rows idx).protocol.tower (rows idx).protocol.ext (rows idx).protocol.terminal
                (rows idx).protocol.domain (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
                (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard g4
                (rows idx).aw (rows idx).ae (rows idx).witness (rows idx).publicInput st.history)
              ndCheck) pc) st.nonces)).2 =
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel (rowQuickInput rows g4 idx) ndCheck) pc) st.nonces)).2 :=
        honestCallGuarded21_history_indep d'.oracle
          (withCoins50 (quickNDModel (rowQuickInput rows g4 idx) ndCheck) pc)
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

/-! ## Emitted Quick Campaign Observation and Real-World Alignment -/

/-- Top-level quick campaign observation when the emitted core retry entry
`prover.prove_masked_retrying_from_timed_with_digest` with `nonDegenerateCheckInst` answers
every honest call for the compiled payment table `anyTable U'`, sending its own `rp.proof`
bytes on the wire (no decoding), starting from `st0.nonces`. -/
def emittedQuickCampaignObs
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 : WalletStore)
    (stStore : StateOnlyMaskNonceStore Store)
    (A : Nat → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopGen
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      emittedRetryReplyAndStore stStore nonDegenerateCheckInst
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H sc.realCoins store)
    env d C () st0.nonces 0 0 0

attribute [local irreducible] rowQuickInput

/-- Real-world campaign observation equality for the quick emitted core retry entry
(`nonDegenerateCheckInst` with `dec := ndCheck`) against `ManySpend.Quick.quickProvider`.
The published demo package (`client-quick`) differs from `client-default` only in which check
instance the publication entry passes, so this theorem is about the core retry entry with
`nonDegenerateCheckInst`. Uses `R2LAsm3PerCall.emittedRetryReplyAndStore_eq_model` per row. -/
theorem emitted_quick_campaign_obs_eq_real
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U')) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t)
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    (stStore : StateOnlyMaskNonceStore Store)
    (platform : I1.PlatformWord64)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (proofBytes : PVSim.Causal.Publication → alloc.vec.Vec U8)
    (audit : Fin (anyTable U').length → Nat → PVSim.Causal.Publication → prover.MaskedFixtureAudit)
    (fatal : Terminal21 → verifier.Error)
    (hatt : ∀ j : Fin (anyTable U').length,
      sourcePublicCheck (compiledRows (anyTable U') j).publicInput = true →
      let s := rowQuickInput (compiledRows (anyTable U')) g4 j
      AttemptOutcomeTarget s stStore nonDegenerateCheckInst ndCheck
        (compiledPubOf U' j) (compiledOfTable U' j) (fun k : Fin 8 => A k.val)
        (Asm.tapeSecret wrap32 (fun k : Fin 8 => A k.val) failure)
        (fun k p => (proofBytes p, audit j k p)) fatal)
    (hfatalNotRejected : ∀ why, fatal why ≠ .Rejected)
    (hfatalOS : fatal .entropyOS = .Entropy)
    (hfatalZero : fatal .entropyZero = .Entropy)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    let rows := compiledRows (anyTable U')
    let RPq := quickProvider rows fallback entry side rel st0 simInitial
      A eg tg g4 ndCheck cost charges (payloadSerializer proofBytes) exposed
    emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d =
    pobservation (pexecution RPq env .real () C d) :=
  let rows := compiledRows (anyTable U')
  real_quickProvider_obs_eq_with_call rows fallback entry (anyTable_distinct U') side rel
    st0 simInitial A eg tg g4 ndCheck cost charges (payloadSerializer proofBytes) exposed
    (fun idx x H pc store =>
      emittedRetryReplyAndStore stStore nonDegenerateCheckInst
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H pc store)
    (fun idx H pc store hwf => by
      dsimp only
      rw [quickNDModel_eq_update]
      exact emittedRetryReplyAndStore_eq_model
        (rowQuickInput rows g4 idx) stStore nonDegenerateCheckInst ndCheck
        (compiledPubOf U' idx) (compiledOfTable U' idx) platform
        (fun k : Fin 8 => A k.val) failure wrap32 wrap64 row32 row64
        proofBytes (audit idx) fatal
        (rows idx).publicInput H pc store
        (hatt idx hwf)
        (fun k => (rowQuickInput_available U' g4 idx k.val).trans (hA' _ (anyTable_mem U' idx) k.val))
        (fun pc' => rowQuickInput_publicPrecheck21 rows g4 ndCheck idx hwf pc')
        hfatalNotRejected hfatalOS hfatalZero)
    env C d

end PTOP.R2L.Asm3
end
