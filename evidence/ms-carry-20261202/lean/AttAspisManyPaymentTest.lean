/- Attempt-count port of AspisManyPaymentTest.lean at b9abdd62844.
Source SHA-256: d65d92982d03c631dbdaaf73f6edc07a90f17b3ec34bd46dbf50866ac2cadb3e.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisManyPaymentTest
import AttPublicCutLaw
import AttAspisPublicSumContract
import PublicCutLaw
import HonestCallTestComposition
import AspisPublicSumContract

/-! Item 5 and many-payment privacy for the Aspis public provider and its
campaign law, for every test on the public observation, in contract form. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding aspis_manypayment_test aspis_oneCall candU cutBR cutBS cutJ cutK cutN cutR cutRA cutS cutSame cut_inner cut_law front_ordinal kernel_point nonra_point real_point same_bad seedLaw_E3 selected_kernel_joint selected_native_joint sim_point sumCalls_const_q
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

theorem sumCalls_const_q (q : ℚ) : ∀ m, sumCalls (fun _ => q) m = m * q := by
  intro m
  induction m with
  | zero => simp [sumCalls]
  | succ m ih => simp only [sumCalls, ih]; push_cast; ring

/-- ITEM 5 for the Aspis public provider and its campaign law: the one-call
obligation at every cut below the horizon, for every test on the observation,
with per-cut loss oneLoss Q1 Q2 + 8 epsChk and per-cut charge the real hybrid's
KeyClash/ProgrammingBad mass plus twice the simulated hybrid's. -/
theorem aspis_oneCall (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (hyp : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu)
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
          (CutObserver.after RP env d0 replyOf test (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    HonestCall.RevSum.OneCallChargeAt RP env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet)
      (fun _ => ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) C n := by
  intro k hk testP
  have h := cut_law P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest ⟨k,hk⟩ C Q1 Q2 (fun z => decide (testP z)) wallet nu epsChk (hyp ⟨k,hk⟩ (fun z => decide (testP z))) walletKeys familyReady (capacity ⟨k,hk⟩ (fun z => decide (testP z))) (afterNative ⟨k,hk⟩ (fun z => decide (testP z))) (coverSim ⟨k,hk⟩ (fun z => decide (testP z))) (afterSim ⟨k,hk⟩ (fun z => decide (testP z)))
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have eqL : (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190) =
      ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk := by
    unfold ManySpend.Arithmetic.oneLoss; ring
  unfold distributionDistance
  apply max_le <;> linarith

/-- Aspis many-payment privacy for EVERY test on the observation, contract
form: distance <= W/2^100. -/
theorem aspis_manypayment_test (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (hyp : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu)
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
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet) b .real C)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (prefixQuerySum : (b.calls : ℚ) * Q1 ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (continuationQuerySum : (b.calls : ℚ) * Q2 ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (reuseAllocation : sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) b.calls + 8*b.calls*epsChk ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100 := by
  have one := aspis_oneCall P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C Q1 Q2 wallet nu epsChk hyp walletKeys familyReady capacity afterNative
    coverSim afterSim
  have composed := HonestCall.RevSum.rmanyCall_charge_test RP env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet) _ _ C n one b horizon realBudget test
  have e : sumCalls (fun _ => ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) b.calls =
      ManySpend.Arithmetic.localTotal b.calls ((b.calls : ℚ) * Q1) ((b.calls : ℚ) * Q2) + 8*b.calls*epsChk := by
    rw [AttProvider.sumCalls_oneLoss (fun _ => (Q1 : ℚ)) (fun _ => (Q2 : ℚ)) epsChk b.calls,
      sumCalls_const_q, sumCalls_const_q]
  rw [e] at composed
  have numeric := ManySpend.Arithmetic.counted_work_contract b.calls W callsCeiling countedCalls
    (shared := sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest wallet (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) b.calls + 8*b.calls*epsChk) (cross := 0) (prog := 0) (keys := 0)
    prefixQuerySum continuationQuerySum (by linarith)
  unfold ManySpend.Arithmetic.total at numeric
  linarith

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.aspis_oneCall
#print axioms ManySpend.AttPublicCut.aspis_manypayment_test
