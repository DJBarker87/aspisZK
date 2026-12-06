import AspisManyPaymentBounded
import CampaignHorizon

/-! Item D, transfer: a campaign budgeted in BOTH endpoint worlds (the interface
Budgeted metric: requester + own-prover reads, submissions, calls) and with at
most Np own proofs on its endpoint runs is indistinguishable from its monitored
version on the law's support; the monitored version is CBounded on every path,
so the bounded final theorem applies to it. Route: lead ruling fallback (see the
report): the own-prover's reads cannot be seen by a campaign-level monitor, so
the per-proof envelope Pw and the endpoint proof count Np are named premises. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.CampaignBound
open HonestCall HonestCall.Rev2

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

theorem mass_congr {T : Type} (law : Law T) (ev ev' : T → Prop)
    (h : ∀ z ∈ law.weights.map Prod.fst, (ev z ↔ ev' z)) : law.mass ev = law.mass ev' := by
  unfold Law.mass
  congr 1
  apply List.map_congr_left
  intro z hz
  have hz' := h z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)
  by_cases e : ev z.1
  · rw [if_pos e, if_pos (hz'.mp e)]
  · rw [if_neg e, if_neg (fun e' => e (hz'.mpr e'))]

def isOwnReply : Event Public Request Publication Ctx → Bool
  | .ownReply _ _ => true
  | _ => false

theorem prove_count (log : List (Entry Public Request Publication Q A Ctx)) :
    cnt fProve log = (positions log isOwnReply).length :=
  cnt_event fProve eProve isOwnReply (fun _ _ _ => rfl) (fun _ => rfl)
    (fun e => by cases e <;> rfl) log

/-- The monitored inlined campaign has the same endpoint execution as the
campaign whenever the campaign's endpoint run fits the counters. -/
theorem endpoint_exact {dq : DecidableEq Q}
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (world : World) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (d : Draw Secrets Q A Seed) (r s cc p : Nat)
    (h1 : cnt fReq (entries (pexecution RP E world c C d).journal) ≤ r)
    (h2 : cnt fSub (entries (pexecution RP E world c C d).journal) ≤ s)
    (h3 : cnt fCall (entries (pexecution RP E world c C d).journal) ≤ cc)
    (h4 : cnt fProve (entries (pexecution RP E world c C d).journal) ≤ p) :
    pexecution RP E world c (monitorC r s cc p (inline C)) d = pexecution RP E world c C d := by
  unfold pexecution pscheduledExecution at *
  have e := pscheduled_inline RP E (fun _ => world) d C c RP.base.initial RP.base.simInitial 0 0 0
  rw [monitor_exact RP E (fun _ => world) d d.oracle (inline C) r s cc p c _ _ 0 0 0 OracleState.empty
    (by rw [e]; exact h1) (by rw [e]; exact h2) (by rw [e]; exact h3) (by rw [e]; exact h4), e]

end ManySpend.CampaignBound
end

/-! Final form with the ProgrammingBad charge BOUND (item A) and the unrounded
bound named (item B). progAllocation is replaced by two one-call properties of
the public draw (SimPatchFresh, SimPatchConsistent), a footprint path bound T
and an arithmetic condition. The duplicate `test` binder is dropped. -/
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



/-- Item D, transfer (rounded): many-payment privacy, distance <= W/2^100, for a campaign C
budgeted in BOTH worlds (realBudget, simBudget) with at most Np own proofs on its endpoint runs
(proveBudget), a verifier envelope V and an own-prover envelope Pw. capacity, afterNative,
afterSim, both query sums and logHorizon are derived. The law is built on the carrier of the
monitored campaign MC; coverSim and prefixFootprint are stated for MC. -/
theorem aspis_manypayment_prog_budgeted (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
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
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (simBudget : ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .simulated () C d).journal))
    (proveBudget : ∀ (world : World), ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (workCovers : b.work + b.submissions * V + Np * Pw ≤ W)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (PublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env MC (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (arith : 8 * b.calls * epsChk + 3 * b.calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) + ManySpend.Arithmetic.progTerm b.calls n T ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100  := by
  have hB : ManySpend.CampaignBound.CBounded MC b.work b.submissions b.calls Np :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  have exactW : ∀ world : World, (∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env world () C d).journal)) →
      ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst, pexecution RP env world () MC d = pexecution RP env world () C d := by
    intro world hb d hd
    obtain ⟨h1, h2, h3⟩ := ManySpend.CampaignBound.budgeted_counts b _ (hb d hd)
    exact ManySpend.CampaignBound.endpoint_exact RP env world () C d _ _ _ _ h1 h2 h3
      (by rw [ManySpend.CampaignBound.prove_count]; exact proveBudget world d hd)
  have realE : ∀ d ∈ (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)).weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .real () C d).journal) := by
    intro d hd
    rw [(pexecution_real RP env () C d).2.1]
    exact realBudget d hd
  have realBudget' : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu keys)) b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, exactW .real realE d hd]
    exact realE d hd
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () MC d).journal →
        j < n :=
    fun mode d j r x hm => Nat.lt_of_lt_of_le
      (ManySpend.CampaignBound.bounded_horizon RP env mode () MC d _ _ _ _ hB j r x hm) horizon
  have key := aspis_manypayment_prog_bounded P aw ae serialize reference ready family policy familyTyped
    familyValid allocation initial simInitial cost charges exposed fallback env n rest MC mu nu keys epsChk
    stmtAllowed stmtFallback familyReady coverSim b horizon V Pw Np verifyReads ownReads hB realBudget' W
    callsCeiling countedCalls workCovers logH T prefixFootprint arith test
  convert key using 2
  · exact ManySpend.CampaignBound.mass_congr _ _ _ (fun d hd => by simp only [exactW .real realE d hd])
  · exact ManySpend.CampaignBound.mass_congr _ _ _ (fun d hd => by simp only [exactW .simulated simBudget d hd])

end ManySpend.PublicCut
end
#print axioms ManySpend.CampaignBound.endpoint_exact
#print axioms ManySpend.PublicCut.aspis_manypayment_prog_budgeted
