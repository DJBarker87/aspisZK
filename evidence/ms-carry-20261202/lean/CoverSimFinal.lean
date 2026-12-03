import CoverOpeningPayloads
import CoverOpenedLeaves
import CoverReplayParts
import CoverDrawHeads
import CoverPublishedSample
import CoverPublicMaskReplay
import CoverBudgetedOwn

/-! Complete pointwise discharge of coverSim: every oracle address in the public
simulator's output reads lies in the native address union addressUnion a,
using only the original StatementHypotheses of each candidate. Also discharges
the coverSim premise of aspis_manypayment_prog_budgeted_own_carrier directly. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.PrefixCandidates ManySpend.LocalReservation ManySpend.CampaignSplice
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeReadback50P PTOP.ComposeReplayX
open PTOP.ComposeArithmetic25P PTOP.ComposeFinal53 AspisRR.Repaired
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.T1AssemblyPivot PTOP.CallLawPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2 ManySpend.FiniteTree ManySpend.TraceFold
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] publicIssued issued42 valueT supportT sE sMT guarded33
  publicJoint fieldDraw publicPublication publicTCReader List.ofFn decodeReceived40
  Finset.univ callDraw

theorem call31_some_step {X O : Type} (f : Nat → X → O) (retry : O → Prop) :
    ∀ (n k : Nat) (t : Fin n → X) (idx : Fin n) (o : O),
      call31 f retry n k t = some (idx, o) →
      f (k + idx.val) (t idx) = o
  | 0, _, _, idx, _, _ => Fin.elim0 idx
  | n + 1, k, t, idx, o, h => by
      unfold call31 at h
      split_ifs at h with hr
      · rcases Option.map_eq_some_iff.mp h with ⟨⟨j, o'⟩, hj, heq⟩
        cases heq
        have ih := call31_some_step f retry n (k + 1) (Fin.tail t) j o' hj
        simpa only [Fin.tail, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using ih
      · cases h
        simp only [Fin.val_zero, Nat.add_zero]

theorem runRetry_outputReads {S Pi : Type}
    (step : Nat → S → Outcome31 (Pi × List (Bytes × State)))
    (tape : Fin CallLawPivot.K → S) (e : Bytes × State)
    (he : e ∈ outputReads62 (modelOutput31 (runRetry step retry31 CallLawPivot.K 0 tape))) :
    ∃ (k : Fin CallLawPivot.K) (out : Pi × List (Bytes × State)),
      step k.val (tape k) = .inr (some out) ∧ e ∈ out.2 := by
  cases hr : runRetry step retry31 CallLawPivot.K 0 tape with
  | none => simp only [hr, modelOutput31, outputReads62, List.not_mem_nil] at he
  | some z =>
    rcases z with ⟨k, o⟩
    cases o with
    | inl tag => simp only [hr, modelOutput31, outputReads62, List.not_mem_nil] at he
    | inr op =>
      cases op with
      | none => simp only [hr, modelOutput31, outputReads62, List.not_mem_nil] at he
      | some out =>
        have hstep := call31_some_step step retry31 CallLawPivot.K 0 tape k (.inr (some out)) hr
        rw [Nat.zero_add] at hstep
        exact ⟨k, out, hstep, by simpa only [hr, modelOutput31, outputReads62] using he⟩

theorem fieldDraw_some_spec {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E] [Fintype A] [Fintype B]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (g : SpecAttempt.Public F E Ch n m nq)
    (y : ↥(supportT pivot base terminal g))
    (fields : URecord F nq × V F E n m nq)
    (h : fieldDraw pivot base aSource bSource terminal bTyped g y = some fields) :
    specPassT pivot base aSource bSource g bTyped ∧ fields = (y.val.1.val, y.val.2) := by
  unfold fieldDraw at h
  split_ifs at h with hp
  exact ⟨hp, (Option.some.inj h).symm⟩

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Pointwise AD57 coverage for every simulator tape of a single candidate
satisfying the original StatementHypotheses. -/
theorem candidate_draw_AD57 (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (st : WalletStore) (epsChk : ℚ)
    (h : StatementHypotheses (candidateData P aw ae w x st) epsChk)
    (pc : PC50) (pv : State) {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (tape : FullPublication.PublicTape P) (e : Bytes × State)
    (he : e ∈ outputReads62 (callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (pubView (candidateData P aw ae w x st).s (candidateData P aw ae w x st).store) pc pv publish0 tape)) :
    e.1 ∈ AD57 (candidateData P aw ae w x st).s (candidateData P aw ae w x st).store := by
  let a := candidateData P aw ae w x st
  have entry : publicEntry (pubView a.s a.store) pc :=
    draw_has_entry P (pubView a.s a.store) pc pv publish0 tape e he
  have he_retry : e ∈ outputReads62 (modelOutput31 (runRetry
      (attemptDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (pubView a.s a.store) pc pv publish0)
      retry31 CallLawPivot.K 0 tape)) := by
    unfold callDraw callOutcome at he
    exact he
  obtain ⟨k, out, hpub, he_out⟩ := runRetry_outputReads _ tape e he_retry
  obtain ⟨hn, hfresh⟩ := published_nonce_fresh P (pubView a.s a.store) pc pv publish0 k.val (tape k) out hpub
  obtain ⟨hjoint, fields, hfield, hout_eq⟩ := published_sample P (pubView a.s a.store) pc pv publish0 k.val (tape k) out hpub
  have hgate := lateControl_clear _ _ _ _ (render_sample _ _ _ _ _ _ _ _ (by unfold attemptDraw at hpub; exact hpub)).2.1
  have early : a.earlyGuard (List.ofFn (decodeReceived40 (publicTCReader (tape k).tc)).alpha) = true := hgate.1
  have hdist : (decodeReceived40 (publicTCReader (tape k).tc)).z0 ≠
      (decodeReceived40 (publicTCReader (tape k).tc)).z1 := of_decide_eq_true hgate.2.1
  obtain ⟨hpass, hfields⟩ := fieldDraw_some_spec pivot P.base (ConcreteSources.aSource P.base 10)
    (ConcreteSources2Pivot.bSource2 pivot P.g P.base (TraceModelP.elig pivot P.g) (TraceModelP.depR pivot P.g))
    P.terminal (ConcreteSources2Pivot.bTyped pivot P.g P.base (TraceModelP.elig pivot P.g) (TraceModelP.depR pivot P.g))
    (publicIssued P.g (canonicalRep22 P.base P.words P.tower) P.ext P.queryPoint P.foldPoint
      (publicTCReader (tape k).tc)) (tape k).fields fields hfield
  let y := (tape k).fields.val
  have hy := (tape k).fields.property
  let tc := publicTCReader (tape k).tc
  let qs := (decodePublic40 tc).queries
  let tr := finiteReader (publicTRPositions qs) (tape k).tr
  let pub := pubOf50 a.g (canonicalRep22 a.base a.words a.tower) a.ext qs tr (injectU y.1.val + y.2.2)
  have he_replay : e ∈ replayLogX a.s.publicInput pub a.s.variant pv (publicCoins pc k.val).1 tc tr := by
    rw [← hout_eq, hfields] at he_out
    unfold publicPublication publicPublish at he_out
    exact he_out
  apply replay_cover_of_transcript_leaves a.s a.store h.precheck_added h.guard_added pc entry
    pub pv (publicCoins pc k.val).1 hn hfresh tc tr ?_ ?_ e he_replay
  · have hopen := statement_public_opening_replay a epsChk h pc entry (tape k).tc early hdist y hy
      (tape k).joint hjoint qs tr hpass (transcriptAnswersX tc)
    apply statement_transcript_of_remaining_payloads a epsChk h pc entry
      (List.ofFn (decodeReceived40 tc).alpha) (by simp) early ⟨pub, transcriptAnswersX tc⟩
    · intro r hr1 hr2
      have hsplit : r = 14 ∨ (15 ≤ r ∧ r ≤ 24) ∨ (25 ≤ r ∧ r ≤ 26) := by omega
      rcases hsplit with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact statement_public_mask_replay a epsChk h pc entry (List.ofFn (decodeReceived40 tc).alpha)
          (by simp) early (tape k).tc y hy (tape k).joint hjoint qs tr hpass (transcriptAnswersX tc) _
      · exact statement_public_early_rows_replay a epsChk h pc entry (tape k).tc early y hy
          (tape k).joint hjoint qs tr hpass (transcriptAnswersX tc) r ha hb _
      · exact statement_public_late_rows_replay a epsChk h pc entry (tape k).tc early y hy
          (tape k).joint hjoint qs tr hpass (transcriptAnswersX tc) r ha hb _
    · intro r hr1 hr2
      exact hopen.1 r hr1 hr2 _
    · exact hopen.2.1 _
  · have hopen := statement_public_opening_replay a epsChk h pc entry (tape k).tc early hdist y hy
      (tape k).joint hjoint qs tr hpass (transcriptAnswersX tc)
    have hc12 := statement_public_c1_c2_leaves a epsChk h pc entry (tape k).tc early y hy
      (tape k).joint hjoint hpass
    intro z hz
    unfold leafReads10 openedLeaves10 at hz
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
    obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.mp hl
    change q ∈ openingsOf50 (canonicalRep22 a.base a.words a.tower) a.ext qs tr (injectU y.1.val + y.2.2) at hq
    unfold openingsOf50 at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlq
    rcases hlq with rfl | rfl | rfl
    · exact (hc12 i _).1
    · exact (hc12 i _).2
    · exact hopen.2.2 i _

/-- Discharge addressUnion coverage for any finite family of candidateData
satisfying StatementHypotheses. -/
theorem coverSim_of_statements {I : Type} [Fintype I] [Nonempty I]
    (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore) (epsChk : ℚ)
    (hstmt : ∀ i : I, StatementHypotheses (candidateData P aw ae (w i) (x i) (st i)) epsChk)
    (i : I) (pc : PC50) (pv : State) (tape : FullPublication.PublicTape P) (e : Bytes × State)
    (he : e ∈ outputReads62 (FullPublication.draw P (fun j => candidateData P aw ae (w j) (x j) (st j))
      i pc pv (FullPublication.encode P (fun j => candidateData P aw ae (w j) (x j) (st j))) tape)) :
    e.1 ∈ addressUnion (fun j => candidateData P aw ae (w j) (x j) (st j)) := by
  unfold FullPublication.draw at he
  have hmem := candidate_draw_AD57 P aw ae (w i) (x i) (st i) epsChk (hstmt i) pc pv _ tape e he
  unfold addressUnion
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩

/-- Exact discharge of the coverSim premise in aspis_manypayment_final and
aspis_manypayment_prog_budgeted_own_carrier, from stmtAllowed and stmtFallback alone. -/
theorem coverSim_of_startRA
    {Secrets Publication Ctx Seed Sample SimSample : Type}
    (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (policy : ManySpend.Request → Prop)
    (RP : ProgProvider Secrets AspisRR.Public (ManySpend.Witness F) ManySpend.Request Publication Bytes State Ctx
      WalletStore WalletStore Seed Sample SimSample)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Publication Bytes State Ctx Seed)
    (k : Nat) (d0 : Draw Secrets Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Publication Bytes State Ctx)
    (c : Ctx) (family : Nat → ManySpend.Witness F) (fallback : Start F)
    (hallow : ∀ ctx r, RP.base.allowed ctx r → Allowed policy r)
    (epsChk : ℚ)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (i : Candidate (prefixProgram RP env k d0 C c))
    (pc : PC50) (pv : State) (tape : FullPublication.PublicTape P)
    (e : Bytes × State)
    (he : e ∈ outputReads62 (FullPublication.draw P
      (fun j => candidateData P aw ae (startRA RP env k d0 C c family fallback j).witness
        (startRA RP env k d0 C c family fallback j).publicInput
        (startRA RP env k d0 C c family fallback j).wallet)
      i pc pv (FullPublication.encode P
        (fun j => candidateData P aw ae (startRA RP env k d0 C c family fallback j).witness
          (startRA RP env k d0 C c family fallback j).publicInput
          (startRA RP env k d0 C c family fallback j).wallet)) tape)) :
    e.1 ∈ addressUnion
      (fun j => candidateData P aw ae (startRA RP env k d0 C c family fallback j).witness
        (startRA RP env k d0 C c family fallback j).publicInput
        (startRA RP env k d0 C c family fallback j).wallet) := by
  apply coverSim_of_statements P aw ae
    (fun j => (startRA RP env k d0 C c family fallback j).witness)
    (fun j => (startRA RP env k d0 C c family fallback j).publicInput)
    (fun j => (startRA RP env k d0 C c family fallback j).wallet)
    epsChk ?_ i pc pv tape e he
  intro j
  rcases startRA_cases RP env k d0 C c family fallback j with hfb | ⟨ctx, r, st, ha, heq⟩
  · rw [hfb]; exact stmtFallback
  · rw [heq]; exact stmtAllowed r st (hallow ctx r ha)

end ManySpend.Cover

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
local notation "MC" => ManySpend.CampaignBound.monitorC b.work b.submissions b.calls Np (ManySpend.CampaignBound.inline C)

/-- The budgeted own-carrier many-payment theorem with the coverSim premise
completely discharged by ManySpend.Cover.coverSim_of_startRA. -/
theorem aspis_manypayment_prog_budgeted_own_carrier_covered (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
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
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (PublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100 :=
  aspis_manypayment_prog_budgeted_own_carrier P aw ae serialize reference ready family policy
    familyTyped familyValid allocation initial simInitial cost charges exposed fallback
    env n rest C mu nu keys epsChk b horizon V Pw Np verifyReads ownReads
    stmtAllowed stmtFallback familyReady
    (fun kF _ other outside _ _ _ _ _ _ _ _ _ σ tape e he =>
      ManySpend.Cover.coverSim_of_startRA P aw ae policy RP env kF.val
        (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
          P.terminal P.queryPoint P.foldPoint n rest other rest.outside)
        MC () family fallback (fun _ _ ha => ha) epsChk stmtAllowed stmtFallback
        _ σ _ tape e he)
    realBudget simBudget proveBudget W callsCeiling countedCalls workCovers T prefixFootprint arith test

end ManySpend.PublicCut
end
#print axioms ManySpend.Cover.call31_some_step
#print axioms ManySpend.Cover.runRetry_outputReads
#print axioms ManySpend.Cover.fieldDraw_some_spec
#print axioms ManySpend.Cover.candidate_draw_AD57
#print axioms ManySpend.Cover.coverSim_of_statements
#print axioms ManySpend.Cover.coverSim_of_startRA
#print axioms ManySpend.PublicCut.aspis_manypayment_prog_budgeted_own_carrier_covered
