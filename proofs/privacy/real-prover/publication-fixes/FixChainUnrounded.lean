import FixChainArith
import FixChainPost
import R2LPAllCampaign

/-!
# FixChainUnrounded — Unrounded All-Slots Privacy Bound & Model-Level Post-Processing

Exposes the exact **unrounded** bound `unroundedAllSlotsBound q k n p st0.nonces.length`
already proved inside `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots_core`
(`R2LPAllCampaign.lean:237-251`), without the final rounding step to `((q+k+n+p) : ℚ) / 2^100`.

Then combines `FixChainPost` (Part 1) and `FixChainArith` (Part 2) at the concrete model level:
for any post-processing function `f(public data, wire, H)` making at most `Qf ≤ 28430896`
oracle queries (in particular `Qf = 136` for `one_tx::pack` + 688-byte prefix), the
post-processed observer's advantage against `quickProviderAllSlots` is still at most
`((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20`, `st0.nonces.length ≤ 2^80`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

namespace PTOP.R2L.FixChain

open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.CampaignSplice
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

private abbrev Wire := ManySpend.AttSampler.Wire
local notation "Pw" => ManySpend.Capacity.providerReadCap

/-- Polymorphic unrounded many-payments privacy theorem for `quickProviderAllSlots`:
identical to `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots_core`
(`R2LPAllCampaign.lean:45`), stopping at the exact unrounded rational bound
`unroundedAllSlotsBound q k n p st0.nonces.length` (hence needing neither `n ≤ 2^20`
nor `st0.nonces.length ≤ 2^80`). -/
theorem privacy_many_payments_quick_real_allSlots_core_unrounded
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 : WalletStore)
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
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed rows)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (ownLaw : HonestCall.Law (Fin p → PC50))
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let baseRP := providerWithAG attAdapter rows fallback entry side rel st0 blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed
    let RPq := { baseRP with
      base := { baseRP.base with
        code := fun i c r x w pc st seed =>
          let j := Multi.lookup rows fallback x
          let row := rows j
          let P := row.protocol
          quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.traceGuard realModelGuard4 realModelNonDegenerateCheck P.domain
            row.aw row.ae serialize i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      unroundedAllSlotsBound q k n p st0.nonces.length := by
  intro RPdAG RPq L
  let RPd := MsFinal.provider attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed
  have hRPd_eq : RPdAG = RPd :=
    providerWithAG_eq_provider attAdapter rows fallback entry side rel st0 blankStore A
      realModelEarlyGuard realModelTraceGuard (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
      cost charges serialize exposed hReady hEG hTG hG4
  have hsim_eq : ∀ d, pobservation (pexecution RPq env .simulated () C d) =
      pobservation (pexecution RPd env .simulated () C d) := by
    intro d
    rw [← hRPd_eq]
    exact congrArg pobservation (pexecution_simulated_congr_code RPdAG _ env () C d)
  have hB : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have hdiv_imp : ∀ d,
      pobservation (pexecution RPq env .real () C d) ≠ pobservation (pexecution RPd env .real () C d) →
      ∃ kF : Fin n, PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF d := by
    intro d hne
    rw [← hRPd_eq] at hne
    have hgame_ne :
        (HonestCall.game { RPdAG.base with code := RPq.base.code } env .real d C () st0 blankStore 0 0 0).run d.oracle ≠
        (HonestCall.game RPdAG.base env .real d C () st0 blankStore 0 0 0).run d.oracle := by
      intro heq
      apply hne
      unfold pobservation
      have hr1 := pexecution_real RPq env () C d
      have hr2 := pexecution_real RPdAG env () C d
      rw [hr1.1, hr1.2.1, hr2.1, hr2.2.1]
      have hex : HonestCall.execution RPq.base env .real () C d =
          HonestCall.execution RPdAG.base env .real () C d := heq
      rw [hex]
      rfl
    obtain ⟨m0, c', r, deliver, next, st', ss', j', o', _, hselAG, hall, hcode_ne⟩ :=
      game_real_run_eq_or_first_diverge RPdAG RPq.base.code env d C () st0 blankStore 0 0 0
        OracleState.empty rfl hgame_ne
    cases c'
    have hsel : ((seek RPd env (fun _ => .real) m0 d C () st0 blankStore 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := by
      rw [← hRPd_eq]; exact hselAG
    have hsel' : ((seek RPd env (fun _ => .real) m0 d C () RPd.base.initial RPd.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected () r deliver next st' ss' m0 j' o' := hsel
    have hmem := seek_selected_request_mem RPd env d C () () r deliver next st' ss' m0 j' o' hsel'
    have hlt : m0 < n := by
      letI : DecidableEq State := Classical.decEq State
      exact ManySpend.CampaignBound.bounded_horizon RPd env (fun _ => .real) () C d (q + p * Pw) k n p hB m0 r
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
  let Dbig := randCarrier attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
    env n p outside tailSeed C side rel ownLaw
  let L_own := MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet
  have hsim_m : L_own.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d))) =
      L_own.mass (fun d => test (pobservation (pexecution RPd env .simulated () C d))) :=
    congrArg L_own.mass (funext fun d => congrArg test (hsim_eq d))
  rw [hsim_m]
  have htri := distributionDistance_le_diff_add L_own
    (fun d => pobservation (pexecution RPq env .real () C d))
    (fun d => pobservation (pexecution RPd env .real () C d))
    (fun d => pobservation (pexecution RPd env .simulated () C d)) test
  have hbase := multiOwn_unrounded_on_randCarrier attAdapter rows fallback entry st0 blankStore
    cost charges serialize exposed env q k n p outside tailSeed C side rel distinct rfl
    hV hO ownLaw hclass ownCoins hown test
  have hdiv_mass :
      L_own.mass (fun d => pobservation (pexecution RPq env .real () C d) ≠
        pobservation (pexecution RPd env .real () C d)) ≤
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
    calc L_own.mass (fun d => pobservation (pexecution RPq env .real () C d) ≠
            pobservation (pexecution RPd env .real () C d))
        ≤ L_own.mass (fun d => ∃ kF : Fin n,
            PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF d) :=
            law_mass_mono L_own _ _ hdiv_imp
      _ ≤ ∑ kF : Fin n, L_own.mass
            (PoleAt attAdapter rows fallback entry side rel st0 blankStore cost charges serialize exposed env C kF) :=
            law_mass_exists_fin_le L_own _
      _ ≤ ∑ _kF : Fin n, allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) :=
            Finset.sum_le_sum (fun kF _ =>
              one_call_poleAt_mass_le attAdapter rows fallback entry distinct side rel st0 blankStore
                cost charges serialize exposed env q k n p rest C hV hO hclass Dbig kF
                (randCarrier_covers_candU attAdapter rows fallback entry st0 blankStore cost charges
                  serialize exposed env n p outside tailSeed C side rel ownLaw ownCoins hown kF))
      _ = (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  unfold unroundedAllSlotsBound
  calc distributionDistance
        (L_own.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
        (L_own.mass (fun d => test (pobservation (pexecution RPd env .simulated () C d))))
      ≤ L_own.mass (fun d => pobservation (pexecution RPq env .real () C d) ≠
          pobservation (pexecution RPd env .real () C d)) +
        distributionDistance
          (L_own.mass (fun d => test (pobservation (pexecution RPd env .real () C d))))
          (L_own.mass (fun d => test (pobservation (pexecution RPd env .simulated () C d)))) := htri
    _ ≤ (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) +
        ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
          (st0.nonces.length + st0.nonces.length)
          (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
          ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
          (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) :=
        add_le_add hdiv_mass hbase
    _ = ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
          (st0.nonces.length + st0.nonces.length)
          (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
          ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
          (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) +
        (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := add_comm _ _

section ConcreteModel

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private theorem compiledRow_withCombinedGuard4_publicCheck_eq_fc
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
  ManySpend.Join2.statementEnv

/-- Unrounded concrete-model many-payments privacy theorem for `quickProviderAllSlots`. -/
theorem privacy_many_payments_quick_real_allSlots_unrounded
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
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
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      unroundedAllSlotsBound q k n p st0.nonces.length := by
  have _ := anyTable_length_eq (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
    (List.pairwise_map.mpr (hdistinct.imp fun h => h))
  intro U' c0' h0' schedule fallback entry rows distinct side rel RPq env ownLaw L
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
      exact compiledRow_withCombinedGuard4_publicCheck_eq_fc c1 w x hist
    rw [hEqP]
    exact hs
  exact privacy_many_payments_quick_real_allSlots_core_unrounded rows fallback entry distinct side rel st0 A
    (anyReady_const U' A hA')
    (anyEarlyGuard_const U' realModelEarlyGuard heg')
    (anyTraceGuard_const U' realModelTraceGuard htg')
    (anyGuard4_const U' (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) hg4')
    hSuf cost charges serialize exposed env
    (statementEnv_verifyReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    (statementEnv_ownReads attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount)
    q k n p outside tailSeed C hclass ownLaw test

/-- Model-level post-processed many-payments privacy theorem: for any post-processing function
`f(public data, wire, H)` making at most `Qf ≤ 28430896` oracle queries (in particular
`Qf = 136` for `one_tx::pack` + 688-byte prefix), the advantage against `quickProviderAllSlots`
remains at most `((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20`, `st0.nonces.length ≤ 2^80`. -/
theorem privacy_many_payments_quick_real_allSlots_post {PubOut : Type}
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p Qf : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80) (hQf : Qf ≤ 28430896)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (f : AspisRR.Public → Wire → Program Bytes State (Reply PubOut))
    (hf : ∀ x w H, ManySpend.FiniteTree.queries H (f x w) ≤ Qf)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire PubOut Bytes State Unit)
    (hclass : CBoundedPost C' q k n p)
    (testPost : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire PubOut Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let C := compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep f Qf C' ()
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .real () C' d)))
      (L.mass (fun d => testPost (postPExecutionObs RPq env (fun _ r => r.publicInput) f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  intro U' c0' h0' schedule fallback entry rows distinct side rel RPq env ownLaw C L
  have ⟨hCcls, heq⟩ := post_advantage_eq_wire RPq env (fun _ r => r.publicInput) f Qf hf L () q k n p C' hclass testPost
  rw [heq]
  have hunr := privacy_many_payments_quick_real_allSlots_unrounded
    U c0 h0 hdistinct platform reserve trailing
    returned weights_total evaluation_total A hA heg htg hg4
    mu nu hmu hnu walletKeys st0 ownWallet ownEffects cost charges serialize exposed
    D (q + n * Qf) k n p outside tailSeed C hCcls
    (fun obs => testPost (projectObs (fun _ r => r.publicInput) f Qf () obs))
  exact hunr.trans (arithmetic_allSlots_post q k n p st0.nonces.length Qf hn1 hn hstore hQf)

end ConcreteModel

#print axioms privacy_many_payments_quick_real_allSlots_core_unrounded
#print axioms privacy_many_payments_quick_real_allSlots_unrounded
#print axioms privacy_many_payments_quick_real_allSlots_post

end PTOP.R2L.FixChain
end
