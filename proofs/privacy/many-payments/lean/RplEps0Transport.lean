import RplTransport
import CoverSimFinal
import AspisManyPaymentFootprint

/-! Transport premise (`VisibleTransportFor`) of the redirect theorem
`rr_delivered_generic_final_mergeA_of_withheld` (archive `aspis/blitz-split-20261202`
at `762a2d6dfaf`, `lean/refine/AspisRRMergeAFinal.lean:159`, premise at `:179`,
definition in `lean/refine/AspisRRRealAssemble.lean:340`), proved for
`RP := PublicProvider.provider` at the decoupled law `law := PublicCampaign.lawInd`
with `coverSim` and `prefixFootprint` discharged. -/

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

namespace ManySpend.RplEps0
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.PublicCut

/-- Identical copy of `VisibleTransportFor` from archive `aspis/blitz-split-20261202`
at commit `762a2d6dfaf`, `lean/refine/AspisRRRealAssemble.lean:340`
(consumed by `rr_delivered_generic_final_mergeA_of_withheld` at
`lean/refine/AspisRRMergeAFinal.lean:179`). -/
noncomputable def VisibleTransportFor
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q]
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx)
    (law : Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (eps0 : ℚ) : Prop :=
  ∀ test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    distributionDistance (law.mass (fun d => test (observation (execution RP.base E .real ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d)))) ≤ eps0

/-- Explicit unrounded transport bound `eps0` as one formula in the budget `b`
(with horizon `n`, verifier read bound `V`, own-prover read bound `Pw`,
own-prover call bound `Np`, initial nonce-list length `initLen`, and self-check
tolerance `epsChk`). -/
def eps0Unrounded (n V Pw Np initLen : Nat) (epsChk : ℚ) (b : Budget) : ℚ :=
  ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K initLen
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    epsChk ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
    (ManySpend.CampaignBound.footprintT V Pw Np b)

theorem pobservation_pexecution_real
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    pobservation (pexecution RP E .real ctx C d) = observation (execution RP.base E .real ctx C d) := by
  unfold pobservation observation
  have h := pexecution_real RP E ctx C d
  rw [h.1, h.2.1]

theorem mem_push_fst {T Z : Type} (L : Law T) (f : T → Z) {y : Z} :
    y ∈ (push L f).weights.map Prod.fst ↔ ∃ x ∈ L.weights.map Prod.fst, f x = y := by
  change y ∈ (L.weights.map (fun z => (f z.1, z.2))).map Prod.fst ↔ _
  rw [List.map_map]
  simp only [List.mem_map, Function.comp_def, Prod.exists]
  constructor
  · rintro ⟨x, wx, hx, rfl⟩
    exact ⟨x, ⟨x, wx, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, wx, hx, rfl⟩, hEq⟩
    exact ⟨x, wx, hx, hEq⟩

theorem mem_bind_fst {T Z : Type} (L : Law T) (f : T → Law Z) {y : Z} :
    y ∈ (bind L f).weights.map Prod.fst ↔ ∃ x ∈ L.weights.map Prod.fst, y ∈ (f x).weights.map Prod.fst := by
  change y ∈ (L.weights.flatMap (fun z => (f z.1).weights.map (fun y => (y.1, z.2 * y.2)))).map Prod.fst ↔ _
  simp only [List.mem_map, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨_, w, ⟨x, wx, hx, y', wy, hy, hEq⟩, rfl⟩
    injection hEq with h1 _
    subst h1
    exact ⟨x, ⟨x, wx, hx, rfl⟩, y', wy, hy, rfl⟩
  · rintro ⟨_, ⟨x, wx, hx, rfl⟩, y', wy, hy, hEq⟩
    exact ⟨y', wx * wy, ⟨x, wx, hx, y', wy, hy, rfl⟩, hEq⟩

section Transport
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP

local notation "Wire" => ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (reference : Start F) (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns P.base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower
      P.terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added aw ae)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes) (fallback : Start F)

set_option hygiene false in
local notation "RP" => PublicProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
  (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x)
  family policy familyTyped familyValid allocation initial simInitial cost charges exposed

set_option hygiene false in
local notation "Seed" => PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint

variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : PublicCampaign.Rest pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

set_option hygiene false in
local notation "MC" => ManySpend.CampaignBound.monitorC b.work b.submissions b.calls Np (ManySpend.CampaignBound.inline C)

/-- Every draw in the support of `PublicCampaign.law` lies in the diagonal of
`PublicCampaign.lawInd` (`real = sim`). -/
theorem law_mem_lawInd (D : Finset Bytes) (wallet : Law PC50)
    (d : Draw Unit Bytes State Seed)
    (hd : d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint D n rest wallet).weights.map Prod.fst) :
    d ∈ (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint D n rest wallet).weights.map Prod.fst := by
  unfold PublicCampaign.law at hd
  rw [mem_bind_fst] at hd
  rcases hd with ⟨table, htable, hpush⟩
  rw [mem_push_fst] at hpush
  rcases hpush with ⟨tape, htape, rfl⟩
  unfold PublicCampaign.lawInd
  rw [mem_bind_fst]
  refine ⟨table, htable, ?_⟩
  rw [mem_bind_fst]
  refine ⟨tape, htape, ?_⟩
  rw [mem_push_fst]
  exact ⟨tape, htape, rfl⟩

/-- Unrounded `VisibleTransportFor` for `RP := PublicProvider.provider` at the
decoupled law `lawInd` on `C`'s own carrier, with `coverSim` and `prefixFootprint`
both discharged. -/
theorem visibleTransport_lawInd_unrounded
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (realBudget : CampaignBudget (RP).base env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (simBudget : PCampaignBudget RP env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)) b .simulated C)
    (proveBudget : ∀ (world : World), ∀ d ∈
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np) :
    VisibleTransportFor RP env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys))
      C (eps0Unrounded n V Pw Np (initial.nonces.length + simInitial.nonces.length) epsChk b) := by
  intro test
  let wallet := PublicCampaign.walletLaw mu nu keys
  let U := candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C
  let UM := candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC
  let DC := PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet U C
  let DM := PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet UM MC
  let LC := PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet
  let LM := PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DM n rest wallet
  have hobs : (fun d => test (observation (execution (RP).base env .real () C d))) =
      (fun d => test (pobservation (pexecution RP env .real () C d))) := by
    funext d
    rw [pobservation_pexecution_real]
  have hRealMass :
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass
        (fun d => test (observation (execution (RP).base env .real () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env .real () C d))) := by
    rw [hobs]
    exact PublicCampaign.lawInd_execution_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint RP env (fun _ => .real) DC n rest C wallet ()
      (fun z => test (pobservation z))
  have hSimMass :
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass
        (fun d => test (pobservation (pexecution RP env .simulated () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env .simulated () C d))) :=
    PublicCampaign.lawInd_execution_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint RP env (fun _ => .simulated) DC n rest C wallet ()
      (fun z => test (pobservation z))
  change distributionDistance
    ((PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass _)
    ((PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass _) ≤ _
  rw [hRealMass, hSimMass]
  have realBudgetL : CampaignBudget (RP).base env () LC b .real C :=
    fun d hd => realBudget d (law_mem_lawInd P n rest DC wallet d hd)
  have simBudgetL : PCampaignBudget RP env () LC b .simulated C :=
    fun d hd => simBudget d (law_mem_lawInd P n rest DC wallet d hd)
  have proveBudgetL : ∀ (world : World), ∀ d ∈ LC.weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np :=
    fun world d hd => proveBudget world d (law_mem_lawInd P n rest DC wallet d hd)
  have hB : ManySpend.CampaignBound.CBounded MC b.work b.submissions b.calls Np :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  have exactW : ∀ world : World, (∀ d ∈ LC.weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env world () C d).journal)) →
      ∀ d ∈ LC.weights.map Prod.fst, pexecution RP env world () MC d = pexecution RP env world () C d := by
    intro world hb d hd
    obtain ⟨h1, h2, h3⟩ := ManySpend.CampaignBound.budgeted_counts b _ (hb d hd)
    exact ManySpend.CampaignBound.endpoint_exact RP env world () C d _ _ _ _ h1 h2 h3
      (by rw [ManySpend.CampaignBound.prove_count]; exact proveBudgetL world d hd)
  have realE : ∀ d ∈ LC.weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .real () C d).journal) := by
    intro d hd
    rw [(pexecution_real RP env () C d).2.1]
    exact realBudgetL d hd
  have realBudget' : CampaignBudget (RP).base env () LC b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, exactW .real realE d hd]
    exact realE d hd
  have high : ∀ d : Draw Unit Bytes State Seed,
      pscheduledExecution RP env (cutoff n) () MC d = pexecution RP env .real () MC d :=
    fun d => ManySpend.Cover.bounded_high RP env MC b.work b.submissions b.calls Np n hB horizon () d
  have ownBudget : ∀ d ∈ ManySpend.FiniteLaw.support LC,
      Budgeted b (entries (pscheduledExecution RP env (cutoff n) () MC d).journal) := by
    intro d hd
    rw [high, (pexecution_real RP env () MC d).2.1]
    exact realBudget' d (List.mem_toFinset.mp hd)
  have transported := PublicCampaign.monitor_property_carrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
    RP env n rest wallet U C b.work b.submissions b.calls Np DM ⟨n, Nat.lt_succ_self n⟩
    (fun z => Budgeted b (entries z.journal)) ownBudget
  have realBudgetM : CampaignBudget (RP).base env () LM b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, ← high d]
    exact transported d (List.mem_toFinset.mpr hd)
  have massEq : ∀ world : World,
      LC.mass (fun d => test (pobservation (pexecution RP env world () MC d))) =
      LM.mass (fun d => test (pobservation (pexecution RP env world () MC d))) := by
    intro world
    cases world with
    | real =>
      have e := PublicCampaign.law_monitor_own_carrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        RP env n rest wallet U C b.work b.submissions b.calls Np UM ⟨n, Nat.lt_succ_self n⟩
        (fun z => test (pobservation z))
      simpa only [high] using e
    | simulated =>
      have e := PublicCampaign.law_monitor_own_carrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        RP env n rest wallet U C b.work b.submissions b.calls Np UM ⟨0, Nat.zero_lt_succ n⟩
        (fun z => test (pobservation z))
      simpa only [HonestCall.hybrid_low_endpoint, pexecution] using e
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () MC d).journal →
        j < n :=
    fun mode d j r x hm => Nat.lt_of_lt_of_le
      (ManySpend.CampaignBound.bounded_horizon RP env mode () MC d _ _ _ _ hB j r x hm) horizon
  have pf : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (PublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC (cutoff m) j d).final).length : ℚ) + 1 ≤ ManySpend.CampaignBound.footprintT V Pw Np b := by
    intro m j d
    have h := PublicCampaign.front_footprint pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC V Pw verifyReads ownReads b.work b.submissions b.calls Np hB (cutoff m) j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampaignBound.footprintT
    exact_mod_cast h1
  have key := aspis_manypayment_bound_bounded P aw ae serialize reference ready family policy familyTyped
    familyValid allocation initial simInitial cost charges exposed fallback env n rest MC mu nu keys epsChk
    stmtAllowed stmtFallback familyReady
    (fun kF _ other outside _ _ _ _ _ _ _ _ _ σ tape e he =>
      ManySpend.Cover.coverSim_of_startRA P aw ae policy RP env kF.val
        (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
          P.terminal P.queryPoint P.foldPoint n rest other rest.outside)
        MC () family fallback (fun _ _ ha => ha) epsChk stmtAllowed stmtFallback
        _ σ _ tape e he)
    b horizon V Pw Np verifyReads ownReads hB realBudgetM logH
    (ManySpend.CampaignBound.footprintT V Pw Np b) pf test
  have original : ∀ world : World,
      LC.mass (fun d => test (pobservation (pexecution RP env world () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env world () MC d))) := by
    intro world
    apply ManySpend.CampaignBound.mass_congr
    intro d hd
    cases world with
    | real => simp only [exactW .real realE d hd]
    | simulated => simp only [exactW .simulated simBudgetL d hd]
  rw [original .real, original .simulated, massEq .real, massEq .simulated]
  exact key

/-- Rounded contract form of `VisibleTransportFor` for `RP := PublicProvider.provider`
at the decoupled law `lawInd` on `C`'s own carrier, with `eps0 = W / 2^100`. -/
theorem visibleTransport_lawInd
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (realBudget : CampaignBudget (RP).base env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (simBudget : PCampaignBudget RP env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)) b .simulated C)
    (proveBudget : ∀ (world : World), ∀ d ∈
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (workCovers : b.work + b.submissions * V + Np * Pw ≤ W)
    (arith : 8 * b.calls * epsChk + 3 * b.calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) +
      ManySpend.Arithmetic.progTerm b.calls n (ManySpend.CampaignBound.footprintT V Pw Np b) ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved ≤ (W : ℚ)/2^101) :
    VisibleTransportFor RP env ()
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
          RP env n rest (PublicCampaign.walletLaw mu nu keys)
          (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu keys))
      C ((W : ℚ) / 2^100) := by
  intro test
  let wallet := PublicCampaign.walletLaw mu nu keys
  let U := candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C
  let DC := PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet U C
  let LC := PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet
  have hobs : (fun d => test (observation (execution (RP).base env .real () C d))) =
      (fun d => test (pobservation (pexecution RP env .real () C d))) := by
    funext d
    rw [pobservation_pexecution_real]
  have hRealMass :
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass
        (fun d => test (observation (execution (RP).base env .real () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env .real () C d))) := by
    rw [hobs]
    exact PublicCampaign.lawInd_execution_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint RP env (fun _ => .real) DC n rest C wallet ()
      (fun z => test (pobservation z))
  have hSimMass :
      (PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass
        (fun d => test (pobservation (pexecution RP env .simulated () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env .simulated () C d))) :=
    PublicCampaign.lawInd_execution_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint RP env (fun _ => .simulated) DC n rest C wallet ()
      (fun z => test (pobservation z))
  change distributionDistance
    ((PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass _)
    ((PublicCampaign.lawInd pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet).mass _) ≤ _
  rw [hRealMass, hSimMass]
  have hB : ManySpend.CampaignBound.CBounded MC b.work b.submissions b.calls Np :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  have pf : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (PublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC (cutoff m) j d).final).length : ℚ) + 1 ≤ ManySpend.CampaignBound.footprintT V Pw Np b := by
    intro m j d
    have h := PublicCampaign.front_footprint pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC V Pw verifyReads ownReads b.work b.submissions b.calls Np hB (cutoff m) j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampaignBound.footprintT
    exact_mod_cast h1
  exact aspis_manypayment_prog_budgeted_own_carrier_covered P aw ae serialize reference ready family policy
    familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C
    mu nu keys epsChk b horizon V Pw Np verifyReads ownReads stmtAllowed stmtFallback familyReady
    (fun d hd => realBudget d (law_mem_lawInd P n rest DC wallet d hd))
    (fun d hd => simBudget d (law_mem_lawInd P n rest DC wallet d hd))
    (fun world d hd => proveBudget world d (law_mem_lawInd P n rest DC wallet d hd))
    W callsCeiling countedCalls workCovers
    (ManySpend.CampaignBound.footprintT V Pw Np b) pf arith test

end Transport
end ManySpend.RplEps0
end

#print axioms ManySpend.RplEps0.pobservation_pexecution_real
#print axioms ManySpend.RplEps0.law_mem_lawInd
#print axioms ManySpend.RplEps0.visibleTransport_lawInd_unrounded
#print axioms ManySpend.RplEps0.visibleTransport_lawInd
