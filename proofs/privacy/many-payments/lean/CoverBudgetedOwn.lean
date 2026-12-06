import AspisManyPaymentBudgeted
import CoverMonitorCarrier
import CoverSchedule

/-! The budgeted theorem with every endpoint budget and the conclusion under
C's own common carrier. The monitor's candidate union remains internal to the
hybrid proof. Original statement-validity and coverSim premises are unchanged.
This file is new; the original generated theorem is not modified. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.PublicCut
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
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
local notation "d0" => PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint n rest other rest.outside
set_option hygiene false in
local notation "MC" => ManySpend.CampaignBound.monitorC b.work b.submissions b.calls Np (ManySpend.CampaignBound.inline C)
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 MC ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 MC () family fallback
set_option hygiene false in
local notation "a" => fun i : Candidate p => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => FullPublication.reply P a serialize r.publicInput



theorem aspis_manypayment_prog_budgeted_own_carrier (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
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
    (coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (FullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (simBudget : ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .simulated () C d).journal))
    (proveBudget : ∀ (world : World), ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (workCovers : b.work + b.submissions * V + Np * Pw ≤ W)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (PublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (arith : 8 * b.calls * epsChk + 3 * b.calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) + ManySpend.Arithmetic.progTerm b.calls n T ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100  := by
  have hB : ManySpend.CampaignBound.CBounded MC b.work b.submissions b.calls Np :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  have exactW : ∀ world : World, (∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env world () C d).journal)) →
      ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst, pexecution RP env world () MC d = pexecution RP env world () C d := by
    intro world hb d hd
    obtain ⟨h1, h2, h3⟩ := ManySpend.CampaignBound.budgeted_counts b _ (hb d hd)
    exact ManySpend.CampaignBound.endpoint_exact RP env world () C d _ _ _ _ h1 h2 h3
      (by rw [ManySpend.CampaignBound.prove_count]; exact proveBudget world d hd)
  have realE : ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .real () C d).journal) := by
    intro d hd
    rw [(pexecution_real RP env () C d).2.1]
    exact realBudget d hd
  have realBudget' : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, exactW .real realE d hd]
    exact realE d hd

  let wallet := PublicCampaign.walletLaw mu nu keys
  let U := candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C
  let UM := candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC
  let DC := PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet U C
  let DM := PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet UM MC
  let LC := PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DC n rest wallet
  let LM := PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint DM n rest wallet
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
        RP env n rest wallet U C b.work b.submissions b.calls Np UM ⟨n,Nat.lt_succ_self n⟩
        (fun z => test (pobservation z))
      simpa only [high] using e
    | simulated =>
      have e := PublicCampaign.law_monitor_own_carrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
        RP env n rest wallet U C b.work b.submissions b.calls Np UM ⟨0,Nat.zero_lt_succ n⟩
        (fun z => test (pobservation z))
      simpa only [HonestCall.hybrid_low_endpoint, pexecution] using e
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () MC d).journal →
        j < n :=
    fun mode d j r x hm => Nat.lt_of_lt_of_le
      (ManySpend.CampaignBound.bounded_horizon RP env mode () MC d _ _ _ _ hB j r x hm) horizon
  have key := aspis_manypayment_prog_bounded P aw ae serialize reference ready family policy familyTyped
    familyValid allocation initial simInitial cost charges exposed fallback env n rest MC mu nu keys epsChk
    stmtAllowed stmtFallback familyReady coverSim b horizon V Pw Np verifyReads ownReads hB realBudgetM W
    callsCeiling countedCalls workCovers logH T prefixFootprint arith test
  have original : ∀ world : World,
      LC.mass (fun d => test (pobservation (pexecution RP env world () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env world () MC d))) := by
    intro world
    apply ManySpend.CampaignBound.mass_congr
    intro d hd
    cases world with
    | real => simp only [exactW .real realE d hd]
    | simulated => simp only [exactW .simulated simBudget d hd]
  change distributionDistance (LC.mass _) (LC.mass _) ≤ _
  rw [original .real, original .simulated, massEq .real, massEq .simulated]
  exact key

end ManySpend.PublicCut
end
#print axioms ManySpend.PublicCut.aspis_manypayment_prog_budgeted_own_carrier
