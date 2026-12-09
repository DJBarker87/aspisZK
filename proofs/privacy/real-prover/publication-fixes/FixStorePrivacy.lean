import FixStoreCampaign
import R2LFinalProviderEq
import R2LPAllCampaign

/-!
# FixStorePrivacy — Headline Privacy Theorem for the Emitted Rust Prover with General Nonce Stores & Per-Call Liveness

Resolves Audit 28 HIGH-3, MED-1 (per-call liveness `callLive : Nat → Bool`), and MED-2
(optional intra-call duplicate-key abort `dupAbort : Bool`) while preserving the exact
headline bound `((q + k + n + p : Nat) : ℚ) / 2^100` and ZERO `hres_agree`:

1. `privacy_many_payments_quick_real_allSlots_with_emit_core`: polymorphic privacy theorem
   over abstract `(F, E, pivot, rows, side, rel, env, emitObs, B, effLive)` combining:
   - `FixStoreLaw.multiCampaign_not_campaignFresh_le` (freshness failure mass `≤ (8*n*B.card + 56*n^2)/2^190`),
   - `FixStoreLaw.multiCampaign_law_mass_perm` (reindexing the `n` draws by `livePerm effLive n`),
   - `R2LPAllCampaign`'s `PoleAt` + `multiOwn_unrounded_on_randCarrier` bound on `C_live := skipDeadCalls effLive C 0`
     starting from `blankStore`, and
   - `FixStoreContract.arithmetic_allSlots_with_store` (`≤ ((q + k + n + p : Nat) : ℚ) / 2^100`).

2. `privacy_many_payments_emitted_rust_general_store`: main headline theorem for the emitted
   Rust campaign `emittedQuickCampaignObsStore` over ANY store `(S, s0, stStore, seen, ioOk)`
   satisfying `WalletStoreContract stStore seen ioOk` with `(seen s0).card ≤ 2^80`, ANY
   per-call liveness `callLive : Nat → Bool` (varying per call independently of secrets),
   and optional MED-2 `dupAbort : Bool` (modeling `upload.rs:66`).

3. `privacy_many_payments_emitted_rust_general_store_all_live`: specialization to
   `ioOk = true` and `callLive = fun _ => true`, where `skipDeadCalls` and `reinsertDeadCalls`
   collapse to the identity and the simulated side is literally
   `pobservation (pexecution RPq env .simulated () C d)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixStore

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Repair PTOP.R2L.Final
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.CampaignSplice
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

private abbrev Wire := ManySpend.AttSampler.Wire
local notation "Pw" => ManySpend.Capacity.providerReadCap

private theorem manyPaymentBound_zero_le_L (q k n p L : Nat) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (0 + 0)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
      ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) ≤
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
      ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) := by
  rw [ManySpend.CampOwn.exact_bound, ManySpend.CampOwn.exact_bound]
  unfold ManySpend.CampOwn.bound
  have hmul : (0 : ℚ) ≤ 96 * (n : ℚ) * (L : ℚ) / 2^190 := by positivity
  linarith

/-- Polymorphic core privacy theorem bridging any emitted observation `emitObs` that agrees
with `reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .real () C_live (permDraw ... d)))`
on every `CampaignFresh B n d` draw to the simulated side, keeping the exact `((q+k+n+p):ℚ)/2^100` bound. -/
theorem privacy_many_payments_quick_real_allSlots_with_emit_core
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (A : Nat → Fin 16 → Bool)
    (hReady : ∀ i : Fin m, (rows i).ready = fun _ t => A t)
    (hEG : ∀ i : Fin m, (rows i).protocol.earlyGuard = realModelEarlyGuard)
    (hTG : ∀ i : Fin m, (rows i).protocol.traceGuard = realModelTraceGuard)
    (hG4 : ∀ i : Fin m, (rows i).protocol.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hSuf : ∀ (i : Fin m) (w : ManySpend.Witness F) (x : AspisRR.Public)
      (hist : AspisRR.History) (ch : PublicChallenges7),
      (rows i).protocol.traceGuard ch = true →
      realModelGuard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (ManySpend.input pivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck ch = true)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (B : Finset State) (hBcap : B.card ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed rows)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (effLive : Nat → Bool)
    (ownLaw : HonestCall.Law (Fin p → PC50))
    (emitObs : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit))
    (hemit : ∀ d, CampaignFresh B n d →
      let baseRP := providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
        realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
        cost charges serialize exposed
      let RPq := { baseRP with
        base := { baseRP.base with
          code := fun i c r x w pc st seed =>
            let j := Multi.lookup rows fallback x
            let row := rows j
            let P := row.protocol
            ManySpend.Quick.AllSlots.quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
              P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
              row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
      emitObs d = reinsertDeadCalls C effLive 0
        (pobservation (pexecution RPq env .real () (skipDeadCalls effLive C 0)
          (permDraw n (livePerm effLive n) d))))
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let baseRP := providerWithAG attAdapter rows fallback entry side rel blankStore blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed
    let RPq := { baseRP with
      base := { baseRP.base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          ManySpend.Quick.AllSlots.quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
    let C_live := skipDeadCalls effLive C 0
    let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (emitObs d)))
      (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro RPdAG RPq C_live L
  let RPd := MsFinal.provider attAdapter rows fallback entry side rel blankStore blankStore cost charges serialize exposed
  have hclass_live : ManySpend.CampOwn.Class C_live q k n p :=
    skipDeadCalls_cbounded effLive C 0 q k n p hclass
  have hRPd_eq : RPdAG = RPd :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel blankStore blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed hReady hEG hTG hG4
  have hsim_eq : ∀ d, pobservation (pexecution RPq env .simulated () C_live d) =
      pobservation (pexecution RPd env .simulated () C_live d) := by
    intro d
    rw [← hRPd_eq]
    exact congrArg pobservation (pexecution_simulated_congr_code RPdAG _ env () C_live d)
  have hB : ManySpend.CampaignBound.CBounded C_live (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C_live q k n p (q + p * Pw) k n p hclass_live
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have hdiv_imp : ∀ d,
      pobservation (pexecution RPq env .real () C_live d) ≠ pobservation (pexecution RPd env .real () C_live d) →
      ∃ kF : Fin n, PoleAt attAdapter rows fallback entry side rel blankStore blankStore cost charges serialize exposed env C_live kF d := by
    intro d hne
    rw [← hRPd_eq] at hne
    have hgame_ne :
        (HonestCall.game { RPdAG.base with code := RPq.base.code } env .real d C_live () blankStore blankStore 0 0 0).run d.oracle ≠
        (HonestCall.game RPdAG.base env .real d C_live () blankStore blankStore 0 0 0).run d.oracle := by
      intro heq
      apply hne
      unfold pobservation
      have hr1 := pexecution_real RPq env () C_live d
      have hr2 := pexecution_real RPdAG env () C_live d
      rw [hr1.1, hr1.2.1, hr2.1, hr2.2.1]
      have hex : HonestCall.execution RPq.base env .real () C_live d =
          HonestCall.execution RPdAG.base env .real () C_live d := heq
      rw [hex]
      rfl
    obtain ⟨m0, c', r, deliver, next, st', ss', j', o', _, hselAG, hall, hcode_ne⟩ :=
      game_real_run_eq_or_first_diverge RPdAG RPq.base.code env d C_live () blankStore blankStore 0 0 0
        OracleState.empty rfl hgame_ne
    cases c'
    have hsel : ((seek RPd env (fun _ => .real) m0 d C_live () blankStore blankStore 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := by
      rw [← hRPd_eq]; exact hselAG
    have hsel' : ((seek RPd env (fun _ => .real) m0 d C_live () RPd.base.initial RPd.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := hsel
    have hmem := seek_selected_request_mem RPd env d C_live () () r deliver next st' ss' m0 j' o' hsel'
    have hlt : m0 < n := by
      let _ : DecidableEq State := Classical.decEq State
      exact ManySpend.CampaignBound.bounded_horizon RPd env (fun _ => .real) () C_live d (q + p * Pw) k n p hB m0 r
        (RPd.base.publicOf d.family () r) hmem
    refine ⟨⟨m0, hlt⟩, r, deliver, next, st', ss', j', o', hsel, hall, ?_⟩
    set idx := Multi.lookup rows fallback r.publicInput
    have hdich := quickNativeCodeAllSlots_run_eq_or_pole pivot
      (rows idx).protocol.g (rows idx).protocol.base (rows idx).protocol.words
      (protocolLayout (rows idx).protocol) (rows idx).protocol.tower (rows idx).protocol.ext
      (rows idx).protocol.terminal (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
      (rows idx).protocol.traceGuard realModelGuard4 realModelNonDegenerateCheck
      (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
      m0 r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
      (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)) d.oracle
      (hSuf idx (Multi.scheduleFamily rows entry r.note) r.publicInput st'.history)
    rcases hdich with hcode_eq | hpole
    · exfalso
      apply hcode_ne
      have heq_rhs :
          (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.code m0)
            (RPdAG.base.code m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note)
              (d.samplerCoins m0).realCoins st' (d.codeCoins m0))).run d.oracle =
          (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.code m0)
            (WireMulti.nativeCode attAdapter pivot (rows idx).protocol.g (rows idx).protocol.base
              (rows idx).protocol.words (protocolLayout (rows idx).protocol) (rows idx).protocol.tower
              (rows idx).protocol.ext (rows idx).protocol.terminal (rows idx).protocol.queryPoint
              (rows idx).protocol.foldPoint realModelEarlyGuard (rows idx).protocol.traceGuard
              (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
              (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
              m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
              (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)))).run d.oracle := by
        show (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code m0)
          (WireMulti.nativeCode attAdapter pivot (rows idx).protocol.g (rows idx).protocol.base
            (rows idx).protocol.words (protocolLayout (rows idx).protocol) (rows idx).protocol.tower
            (rows idx).protocol.ext (rows idx).protocol.terminal (rows idx).protocol.queryPoint
            (rows idx).protocol.foldPoint (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard
            (rows idx).protocol.guard4 (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
            m0 () r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins m0).realCoins st'
            (Multi.projectSeed (WireMulti.protocols rows) idx (d.codeCoins m0)))).run d.oracle = _
        rw [hEG idx, hG4 idx]
      exact hcode_eq.trans heq_rhs.symm
    · dsimp only [MsFinal.Candidates.dataAt, candidateData]
      rw [hEG idx, hG4 idx]
      exact hpole
  -- Split randCampaignLaw over ownCoins ∈ support ownLaw
  change distributionDistance
    ((Own3.randLaw (WireMulti.protocols rows) _ n p outside tailSeed
      (PublicCampaign.walletLaw mu nu side.keys) ownLaw).mass _)
    ((Own3.randLaw (WireMulti.protocols rows) _ n p outside tailSeed
      (PublicCampaign.walletLaw mu nu side.keys) ownLaw).mass _) ≤ _
  rw [Own3.randLaw_mass, Own3.randLaw_mass]
  apply Own3.expectation_dist_le
  intro ownCoins hown
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let rest := Own3.restOf (WireMulti.protocols rows) outside tailSeed ownCoins
  let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
    env n p outside tailSeed C_live side rel ownLaw
  let L_own := MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet
  let π := livePerm effLive n
  let test' : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop :=
    fun obs => test (reinsertDeadCalls C effLive 0 obs)
  let f_real_perm : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
    fun d => reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .real () C_live (permDraw n π d)))
  let f_sim_perm : Draw Unit Bytes State (WireMulti.Seed rows) →
      Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :=
    fun d => reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live (permDraw n π d)))
  have hperm_sim : L_own.mass (fun d => test (f_sim_perm d)) =
      L_own.mass (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d))) :=
    multiCampaign_law_mass_perm (WireMulti.protocols rows) Dbig n rest wallet π
      (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d)))
  have hperm_real : L_own.mass (fun d => test (f_real_perm d)) =
      L_own.mass (fun d => test' (pobservation (pexecution RPq env .real () C_live d))) :=
    multiCampaign_law_mass_perm (WireMulti.protocols rows) Dbig n rest wallet π
      (fun d => test' (pobservation (pexecution RPq env .real () C_live d)))
  have htri_emit := distributionDistance_le_diff_add L_own emitObs f_real_perm f_sim_perm test
  have hfresh_mass :
      L_own.mass (fun d => emitObs d ≠ f_real_perm d) ≤
      (8 * (n : ℚ) * (B.card : ℚ) + 56 * (n : ℚ) * (n : ℚ)) / 2^190 := by
    have hsub : L_own.mass (fun d => emitObs d ≠ f_real_perm d) ≤ L_own.mass (fun d => ¬ CampaignFresh B n d) :=
      law_mass_mono L_own _ _ (fun d hne hf => hne (hemit d hf))
    have hcf := multiCampaign_not_campaignFresh_le (WireMulti.protocols rows) Dbig n rest side.keys B
    have hcast : (((8 * n * B.card + 56 * n * n : Nat) : ℚ) / (2 ^ 190 : ℚ)) =
        (8 * (n : ℚ) * (B.card : ℚ) + 56 * (n : ℚ) * (n : ℚ)) / 2^190 := by push_cast; ring
    exact hsub.trans (hcast ▸ hcf)
  have hsim_m : L_own.mass (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d))) =
      L_own.mass (fun d => test' (pobservation (pexecution RPd env .simulated () C_live d))) :=
    congrArg L_own.mass (funext fun d => congrArg test' (hsim_eq d))
  have htri_rp := distributionDistance_le_diff_add L_own
    (fun d => pobservation (pexecution RPq env .real () C_live d))
    (fun d => pobservation (pexecution RPd env .real () C_live d))
    (fun d => pobservation (pexecution RPd env .simulated () C_live d)) test'
  have hbase := multiOwn_unrounded_on_randCarrier attAdapter rows fallback entry blankStore blankStore
    cost charges serialize exposed env q k n p outside tailSeed C_live side rel distinct rfl
    hV hO ownLaw hclass_live ownCoins hown test'
  have hdiv_mass :
      L_own.mass (fun d => pobservation (pexecution RPq env .real () C_live d) ≠
        pobservation (pexecution RPd env .real () C_live d)) ≤
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
    calc L_own.mass (fun d => pobservation (pexecution RPq env .real () C_live d) ≠
            pobservation (pexecution RPd env .real () C_live d))
        ≤ L_own.mass (fun d => ∃ kF : Fin n,
            PoleAt attAdapter rows fallback entry side rel blankStore blankStore cost charges serialize exposed env C_live kF d) :=
            law_mass_mono L_own _ _ hdiv_imp
      _ ≤ ∑ kF : Fin n, L_own.mass
            (PoleAt attAdapter rows fallback entry side rel blankStore blankStore cost charges serialize exposed env C_live kF) :=
            law_mass_exists_fin_le L_own _
      _ ≤ ∑ _kF : Fin n, allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) :=
            Finset.sum_le_sum (fun kF _ =>
              one_call_poleAt_mass_le attAdapter rows fallback entry distinct side rel blankStore blankStore
                cost charges serialize exposed env q k n p rest C_live hV hO hclass_live Dbig kF
                (randCarrier_covers_candU attAdapter rows fallback entry blankStore blankStore cost charges
                  serialize exposed env n p outside tailSeed C_live side rel ownLaw ownCoins hown kF))
      _ = (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hzero_le := manyPaymentBound_zero_le_L q k n p B.card
  have harith := arithmetic_allSlots_with_store q k n p B.card hn1 hn hBcap
  have hdist_rp :
      distributionDistance
        (L_own.mass (fun d => test' (pobservation (pexecution RPq env .real () C_live d))))
        (L_own.mass (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d)))) ≤
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) +
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (B.card + B.card)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) := by
    rw [hsim_m]
    have hblank_len : blankStore.nonces.length = 0 := rfl
    rw [hblank_len] at hbase
    exact htri_rp.trans (add_le_add hdiv_mass (hbase.trans hzero_le))
  calc distributionDistance
        (L_own.mass (fun d => test (emitObs d)))
        (L_own.mass (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d))))
      = distributionDistance
        (L_own.mass (fun d => test (emitObs d)))
        (L_own.mass (fun d => test (f_sim_perm d))) := by rw [hperm_sim]
    _ ≤ L_own.mass (fun d => emitObs d ≠ f_real_perm d) +
        distributionDistance
          (L_own.mass (fun d => test (f_real_perm d)))
          (L_own.mass (fun d => test (f_sim_perm d))) := htri_emit
    _ = L_own.mass (fun d => emitObs d ≠ f_real_perm d) +
        distributionDistance
          (L_own.mass (fun d => test' (pobservation (pexecution RPq env .real () C_live d))))
          (L_own.mass (fun d => test' (pobservation (pexecution RPq env .simulated () C_live d)))) := by
          rw [hperm_real, hperm_sim]
    _ ≤ ((q + k + n + p : Nat) : ℚ) / 2^100 := by
          linarith [hfresh_mass, hdist_rp, harith]

section ConcreteModel

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private theorem compiledRow_withCombinedGuard4_publicCheck_eq_fs
    (c1 : CompiledPayment)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (hist : AspisRR.History) :
    let r := compiledRow (withCombinedGuard4 realModelNonDegenerateCheck c1)
    let P := AllPay.protocol c1.effects c1.payment c1.compiled
    (ManySpend.input Compile.maskPivot r.protocol.g r.protocol.base (protocolLayout r.protocol)
      r.protocol.words r.protocol.tower r.protocol.ext r.protocol.terminal
      r.protocol.domain r.protocol.queryPoint r.protocol.foldPoint
      realModelEarlyGuard r.protocol.traceGuard realModelGuard4
      r.aw r.ae w x hist).publicCheck =
    (ManySpend.input Compile.maskPivot P.g P.base (protocolLayout P)
      P.words P.tower P.ext P.terminal P.domain P.queryPoint P.foldPoint
      P.earlyGuard P.traceGuard realModelGuard4
      c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
  dsimp only [compiledRow, withCombinedGuard4, AllPay.protocol, AllPayModel.protocol,
    Compile.compiledSourceModel, CompileB.terminalModel, Compile.sourceInputs,
    ManySpend.input, PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication
  PTOP.R2L.FixStore.emittedQuickCampaignObsStore

/-- **Headline Privacy Theorem for the Emitted Rust Prover (`pin3` `141b8f6681f`) with
General Nonce Store (`WalletStoreContract`, NO `hres_agree`), Per-Call Liveness
(`callLive : Nat → Bool`, MED-1), and Optional Duplicate-Key Abort (`dupAbort : Bool`, MED-2)**.

Preserves the exact headline bound `((q + k + n + p : Nat) : ℚ) / 2^100` for any
initial store state `s0 : S` with `(seen s0).card ≤ 2^80` and any `1 ≤ n ≤ 2^20`. -/
theorem privacy_many_payments_emitted_rust_general_store
    -- Payment universe & distinct public data
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    -- Platform (1)
    (platform : I1.PlatformWord64)
    -- Adopted Rust stdlib rows (11)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    -- New monomorphic Rust stdlib & `zeroize` rows (16 + wrap32/wrap64)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- General wallet nonce store & contract (REPLACES false `hres_agree` and `st0 : WalletStore`)
    (S : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (hseen0 : (seen s0).card ≤ 2^80)
    -- Finite host allocation success & model allocation totality
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    -- Per-payment compilation & fixed real-model guards / availability
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    -- Per-call liveness / availability schedule (MED-1) & duplicate-key abort (MED-2)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun k : Fin 8 => A k.val)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Wallet coin law (`KeysProduct55`)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    -- Campaign, environment, bounds, and distinguisher
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform
      (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let effLive : Nat → Bool := fun i => callLive i && ioOk
    let C_live := skipDeadCalls effLive C 0
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d)))
      (L.mass (fun d => test (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  have _ := anyTable_length_eq (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
    (List.pairwise_map.mpr (hdistinct.imp fun h => h))
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel effLive C_live RPq env ownLaw L
  have hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t := by
    intro c hc t; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact hA c1 hc1 t
  have heg' : ∀ c ∈ U', c.effects.earlyGuard = realModelEarlyGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact heg c1 hc1
  have htg' : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard := by
    intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact htg c1 hc1
  have hg4' : ∀ c ∈ U', c.effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch := by
    intro c hc
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
    show (fun ch => c1.effects.guard4 ch && realModelNonDegenerateCheck ch) =
      fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch
    rw [hg4 c1 hc1]
  have hreturned' : ∀ c' ∈ U', I3.CompileReturn32 c'.payment c'.compiled :=
    returned_withCombinedGuard4 U realModelNonDegenerateCheck returned
  have haw' : ∀ c' ∈ U', ∀ m k, c'.effects.allocateWeights m k = true :=
    weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total
  have hae' : ∀ c' ∈ U', ∀ q', c'.effects.allocateEvaluation q' = true :=
    evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total
  have hSuf : ∀ (i : Fin schedule.length) (w : ManySpend.Witness F) (x : AspisRR.Public)
      (hist : AspisRR.History) (ch : PublicChallenges7),
      (rows i).protocol.traceGuard ch = true →
      realModelGuard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck ch = true := by
    intro i w x hist ch htc hgc hndc
    obtain ⟨c1, hc1, hcj⟩ := List.mem_map.mp (anyTable_mem U' i)
    have htg_i : (rows i).protocol.traceGuard = realModelTraceGuard := by
      show schedule[i].effects.traceGuard = realModelTraceGuard
      rw [← hcj]; exact htg c1 hc1
    rw [htg_i] at htc
    have hs := quickSufficient_real_uncond U c1 hc1 w x hist ch htc hgc hndc
    have hEqP : (ManySpend.input Compile.maskPivot (rows i).protocol.g (rows i).protocol.base
        (protocolLayout (rows i).protocol) (rows i).protocol.words (rows i).protocol.tower
        (rows i).protocol.ext (rows i).protocol.terminal (rows i).protocol.domain
        (rows i).protocol.queryPoint (rows i).protocol.foldPoint
        realModelEarlyGuard (rows i).protocol.traceGuard realModelGuard4
        (rows i).aw (rows i).ae w x hist).publicCheck =
      (ManySpend.input Compile.maskPivot (AllPay.protocol c1.effects c1.payment c1.compiled).g
        (AllPay.protocol c1.effects c1.payment c1.compiled).base
        (protocolLayout (AllPay.protocol c1.effects c1.payment c1.compiled))
        (AllPay.protocol c1.effects c1.payment c1.compiled).words
        (AllPay.protocol c1.effects c1.payment c1.compiled).tower
        (AllPay.protocol c1.effects c1.payment c1.compiled).ext
        (AllPay.protocol c1.effects c1.payment c1.compiled).terminal
        (AllPay.protocol c1.effects c1.payment c1.compiled).domain
        (AllPay.protocol c1.effects c1.payment c1.compiled).queryPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).foldPoint
        (AllPay.protocol c1.effects c1.payment c1.compiled).earlyGuard
        (AllPay.protocol c1.effects c1.payment c1.compiled).traceGuard realModelGuard4
        c1.effects.allocateWeights c1.effects.allocateEvaluation w x hist).publicCheck := by
      change (ManySpend.input Compile.maskPivot (compiledRow schedule[i]).protocol.g
        (compiledRow schedule[i]).protocol.base (protocolLayout (compiledRow schedule[i]).protocol)
        (compiledRow schedule[i]).protocol.words (compiledRow schedule[i]).protocol.tower
        (compiledRow schedule[i]).protocol.ext (compiledRow schedule[i]).protocol.terminal
        (compiledRow schedule[i]).protocol.domain (compiledRow schedule[i]).protocol.queryPoint
        (compiledRow schedule[i]).protocol.foldPoint realModelEarlyGuard
        (compiledRow schedule[i]).protocol.traceGuard realModelGuard4
        (compiledRow schedule[i]).aw (compiledRow schedule[i]).ae w x hist).publicCheck = _
      rw [← hcj]
      exact compiledRow_withCombinedGuard4_publicCheck_eq_fs c1 w x hist
    rw [hEqP]
    exact hs
  have hemit : ∀ d, CampaignFresh (seen s0) n d →
      emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d =
        reinsertDeadCalls C effLive 0
          (pobservation (pexecution RPq env .real () C_live (permDraw n (livePerm effLive n) d))) := by
    intro d hfresh
    have hcamp := emittedQuickCampaignObsStore_eq_reinsert_of_fresh
      U' fallback entry side rel A hA' realModelEarlyGuard realModelTraceGuard
      cost charges exposed s0 stStore seen ioOk wc callLive avail havLive havDead failure dupAbort
      platform mapRow (contents_exact_of_tryReserve tryReserveContents)
      reserve72 hco htz hrange hpair
      sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter mt1 mt2 mt3 zRow (hrev_of_revBits revBits) htry_arr
      hmap hclone hopt64 hunwrap
      (mkGuardLibraryRows2 platform tryReserveContents hmap sortAdopted dedupAdopted optBranch revBits)
      hmapQ (hRevSpec_of_revBits revBits)
      wrap32 wrap64 row32 row64 hasref32
      hAlloc57 halloc havail8 hreturned' htg' haw' hae'
      env q k n p C hclass d hfresh
    have hprov := quickProviderAllSlots_pobservation_real_eq rows fallback entry side rel
      blankStore blankStore A cost charges exposed env C_live (permDraw n (livePerm effLive n) d)
    exact hcamp.trans (congrArg (reinsertDeadCalls C effLive 0) hprov)
  exact privacy_many_payments_quick_real_allSlots_with_emit_core rows fallback entry distinct side rel A
    (anyReady_const U' A hA')
    (anyEarlyGuard_const U' realModelEarlyGuard heg')
    (anyTraceGuard_const U' realModelTraceGuard htg')
    (anyGuard4_const U' (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) hg4')
    hSuf cost charges serialize exposed env
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    q k n p hn1 hn (seen s0) hseen0 outside tailSeed C hclass effLive ownLaw
    (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C)
    hemit test

/-- **All-Live Corollary (`ioOk = true`, `callLive = fun _ => true`)**:
When the store is healthy (`ioOk = true`) and all calls have availability `A`, `skipDeadCalls`
and `reinsertDeadCalls` collapse to the identity so the simulated side is literally
`pobservation (pexecution RPq env .simulated () C d)` — directly superseding
`PTOP.R2L.Final.privacy_many_payments_emitted_rust` with ZERO `hres_agree`! -/
theorem privacy_many_payments_emitted_rust_general_store_all_live
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (S : Type) (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen true)
    (hseen0 : (seen s0).card ≤ 2^80)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform
      (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore
        (fun _ k => A k.val) failure dupAbort env C d)))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct serialize side rel RPq env ownLaw L
  have hmain := privacy_many_payments_emitted_rust_general_store
    U c0 h0 hdistinct platform mapRow reserve72 hco htz
    hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    S s0 stStore seen true wc hseen0
    hAlloc57 halloc havail8 weights_total evaluation_total returned A hA heg htg hg4
    (fun _ => true) (fun _ k => A k.val) (fun _ _ => rfl) (fun _ h => absurd h (by decide))
    failure dupAbort mu nu hmu hnu walletKeys
    ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed C hclass test
  dsimp only at hmain
  have heff : (fun _ : Nat => true && true) = (fun _ : Nat => true) := rfl
  have hskip : skipDeadCalls (fun _ => true) C 0 = C := skipDeadCalls_true C 0
  rw [heff, hskip] at hmain
  have hre : (fun d => test (reinsertDeadCalls C (fun _ => true) 0
      (pobservation (pexecution RPq env .simulated () C d)))) =
      (fun d => test (pobservation (pexecution RPq env .simulated () C d))) := by
    funext d
    exact congrArg test (reinsertDeadCalls_true_pexecution_sim RPq env () C d)
  rw [hre] at hmain
  exact hmain

end ConcreteModel

#print axioms privacy_many_payments_quick_real_allSlots_with_emit_core
#print axioms privacy_many_payments_emitted_rust_general_store
#print axioms privacy_many_payments_emitted_rust_general_store_all_live

end PTOP.R2L.FixStore
end
