/- Attempt-count port of AspisManyPaymentProg.lean at b9abdd62844.
Source SHA-256: caea8639af1447002017295719a20fa2011c7c5e85dc9ccbdd909c34b12cdda5.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisManyPaymentProg
import AttAspisManyPaymentFinal
import AttAspisProgBadBound
import AspisManyPaymentFinal
import AspisProgBadBound
import ManyPaymentBoundNamed

/-! Final form with the ProgrammingBad charge BOUND (item A) and the unrounded
bound named (item B). progAllocation is replaced by two one-call properties of
the public draw (SimPatchFresh, SimPatchConsistent), a footprint path bound T
and an arithmetic condition. The duplicate `test` binder is dropped. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding aspis_manypayment_bound aspis_manypayment_final aspis_manypayment_keys aspis_manypayment_prog aspis_manypayment_test aspis_oneCall candU cutBR cutBS cutJ cutK cutN cutR cutRA cutS cutSame cut_inner cut_law front_ordinal kernel_point nonra_point ofWeights_points real_point same_bad seedLaw_E3 selected_kernel_joint selected_native_joint sim_point sumCalls_const_q sumCalls_le_below walletLaw_points
open ManySpend.AttPublicCut
open V1Close  ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_reservations adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed callStore_extension expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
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
    (exposed : ManySpend.AttSampler.Wire → List Bytes) (fallback : Start F)
set_option hygiene false in
local notation "RP" => AttProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
  (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x)
  family policy familyTyped familyValid allocation initial simInitial cost charges exposed
set_option hygiene false in
local notation "Seed" => PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint
variable (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend.AttSampler.Wire Bytes State Unit Seed)
    (n : Nat) (rest : PublicCampaign.Rest pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () family fallback
set_option hygiene false in
local notation "a" => fun i : Candidate p => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
variable (Q1 Q2 : Nat)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => AttFullPublication.reply P a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test



/-- Every-test Aspis many-payment privacy, UNROUNDED: the distance is at most
the named sum `manyPaymentBound` (one-payment terms times calls, 8·calls·epsChk,
the KeyClash term and the ProgrammingBad term 3·calls·n·(T·epsP + epsC)).
The ProgrammingBad masses are bounded here, not assumed. -/
theorem aspis_manypayment_bound (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (capacity : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint),
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (epsP epsC T : ℚ)
    (simFresh : AttPublicCampaign.SimPatchFresh pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (PublicCampaign.walletLaw mu nu keys) epsP)
    (simConsistent : AttPublicCampaign.SimPatchConsistent pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (PublicCampaign.walletLaw mu nu keys) epsC)
    (epsP_nonneg : 0 ≤ epsP) (epsC_nonneg : 0 ≤ epsC)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (AttPublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) Q1 Q2 epsChk epsP epsC T  := by

  have hypD : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public)
      (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
      (other : Fin n → Seed) (outside : Bytes → State) (h : AU a → State),
      StatementHypotheses (a (stmtOf (select p) ob h)) epsChk := by
    intro kF test other outside h
    rcases startRA_cases RP env kF.val d0 C () family fallback (stmtOf (select p) ob h) with hs | ⟨ctx, r, st, ha, hs⟩
    · show StatementHypotheses (candidateData P aw ae (start (stmtOf (select p) ob h)).witness
        (start (stmtOf (select p) ob h)).publicInput (start (stmtOf (select p) ob h)).wallet) epsChk
      rw [hs]; exact stmtFallback
    · show StatementHypotheses (candidateData P aw ae (start (stmtOf (select p) ob h)).witness
        (start (stmtOf (select p) ob h)).publicInput (start (stmtOf (select p) ob h)).wallet) epsChk
      rw [hs]; exact stmtAllowed r st ha
  have walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => (PublicCampaign.walletLaw mu nu keys).mass (· = c)) 190 nu := by
    rw [walletLaw_points]; exact keys
  have one := aspis_oneCall P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C Q1 Q2 (PublicCampaign.walletLaw mu nu keys) nu epsChk hypD walletKeys familyReady capacity afterNative
    coverSim afterSim
  have composed := HonestCall.RevSum.rmanyCall_charge_test RP env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) _ _ C n one b horizon realBudget test
  have kb : ∀ k, k < n → ∀ (mode : Nat → World), (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint mode) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)) ≤ (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) := by
    intro k hk mode
    have core := AttPublicCampaign.key_union_bound pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest mu nu keys ⟨k,hk⟩ (fun _ => mode)
      initial simInitial (fun _ d => entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)
      (fun _ d j r x h => logHorizon mode d j r x h)
    refine le_trans ?_ core
    apply HonestCall.RevPublic.mass_mono
    intro d h
    exact ⟨0, h⟩
  have pb : ∀ (m k : Nat), (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff m) () C d).journal)) ≤ n * (T * epsP + epsC) := by
    intro m k
    exact AttPublicCampaign.pb_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C _ n rest (PublicCampaign.walletLaw mu nu keys) epsP epsC T simFresh simConsistent epsP_nonneg epsC_nonneg m (prefixFootprint m)
      (fun d j r x h => logHorizon (cutoff m) d j r x h) k
  have e : sumCalls (fun _ => ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) b.calls =
      ManySpend.Arithmetic.localTotal b.calls ((b.calls : ℚ) * Q1) ((b.calls : ℚ) * Q2) + 8*b.calls*epsChk := by
    rw [AttProvider.sumCalls_oneLoss (fun _ => (Q1 : ℚ)) (fun _ => (Q2 : ℚ)) epsChk b.calls,
      sumCalls_const_q, sumCalls_const_q]
  rw [e] at composed
  have kt : ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) = (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) := rfl
  refine le_trans composed ?_
  refine le_trans (add_le_add le_rfl (sumCalls_le_below _ (fun _ => 3 * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) + 3 * n * (T * epsP + epsC)) b.calls ?_)) ?_
  · intro k hk
    have hkn : k < n := Nat.lt_of_lt_of_le hk horizon
    have u1 := HonestCall.RevPublic.mass_union (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal))
    have u2 := HonestCall.RevPublic.mass_union (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal)) (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))
    have k1 := kb k hkn (cutoff (k+1))
    have k2 := kb k hkn (cutoff k)
    have p1 := pb (k+1) k
    have p2 := pb k k
    beta_reduce
    linarith
  · rw [sumCalls_const_q]
    unfold ManySpend.Arithmetic.manyPaymentBound ManySpend.Arithmetic.progTerm
    rw [kt]
    apply le_of_eq
    ring

/-- The same, rounded to the contract form W/2^100. -/
theorem aspis_manypayment_prog (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (capacity : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint),
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (prefixQuerySum : (b.calls : ℚ) * Q1 ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (continuationQuerySum : (b.calls : ℚ) * Q2 ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (epsP epsC T : ℚ)
    (simFresh : AttPublicCampaign.SimPatchFresh pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (PublicCampaign.walletLaw mu nu keys) epsP)
    (simConsistent : AttPublicCampaign.SimPatchConsistent pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (PublicCampaign.walletLaw mu nu keys) epsC)
    (epsP_nonneg : 0 ≤ epsP) (epsC_nonneg : 0 ≤ epsC)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (AttPublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (arith : 8 * b.calls * epsChk + 3 * b.calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) + ManySpend.Arithmetic.progTerm b.calls n T epsP epsC ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100  := by
  exact le_trans
    (aspis_manypayment_bound P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C Q1 Q2 mu nu keys epsChk stmtAllowed stmtFallback familyReady capacity afterNative coverSim afterSim b horizon realBudget logHorizon epsP epsC T simFresh simConsistent epsP_nonneg epsC_nonneg prefixFootprint test)
    (ManySpend.Arithmetic.manyPaymentBound_le b.calls n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) Q1 Q2 W epsChk epsP epsC T callsCeiling countedCalls prefixQuerySum continuationQuerySum arith)

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.aspis_manypayment_bound
#print axioms ManySpend.AttPublicCut.aspis_manypayment_prog
