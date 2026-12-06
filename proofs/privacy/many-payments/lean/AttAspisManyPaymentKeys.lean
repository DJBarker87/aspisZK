/- Attempt-count port of AspisManyPaymentKeys.lean at b9abdd62844.
Source SHA-256: fee0b67c34f16e461867ee571139943964896d83837566bd423e96bb768f9f3b.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisManyPaymentKeys
import AttAspisManyPaymentTest
import AttPublicCampaignKeyCharge
import AspisManyPaymentTest
import PublicCampaignKeyCharge

/-! The KeyClash part of the charge discharged for the actual wallet law
(constructed from the KeysProduct55 coordinate law): only the
ProgrammingBad masses remain as a charge premise. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding aspis_manypayment_keys aspis_manypayment_test aspis_oneCall candU cutBR cutBS cutJ cutK cutN cutR cutRA cutS cutSame cut_inner cut_law front_ordinal kernel_point nonra_point ofWeights_points real_point same_bad seedLaw_E3 selected_kernel_joint selected_native_joint sim_point sumCalls_const_q sumCalls_le_below walletLaw_points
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


theorem ofWeights_points {T : Type} {inst : Fintype T} (w : T → ℚ) (nonneg : ∀ t, 0 ≤ w t)
    (total : ∑ t, w t = 1) : (fun c => (ManySpend.FiniteLaw.ofWeights w nonneg total).mass (· = c)) = w := by
  funext c
  rw [ManySpend.FiniteLaw.mass_ofWeights]
  exact (Fintype.sum_eq_single c (fun t ht => if_neg ht)).trans (if_pos rfl)

theorem walletLaw_points (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    (fun c => (PublicCampaign.walletLaw mu nu keys).mass (· = c)) = mu := by
  unfold PublicCampaign.walletLaw
  exact ofWeights_points _ _ _

theorem sumCalls_le_below (f g : Nat → ℚ) : ∀ m, (∀ k, k < m → f k ≤ g k) → sumCalls f m ≤ sumCalls g m := by
  intro m
  induction m with
  | zero => intro _; simp [sumCalls]
  | succ m ih =>
    intro h
    simp only [sumCalls]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    linarith

/-- Every-test Aspis many-payment privacy, contract form, with the KeyClash
charge DISCHARGED from the wallet coordinate law; remaining charge premise:
the ProgrammingBad masses only. -/
theorem aspis_manypayment_keys (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (hyp : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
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
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (progAllocation : sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) b.calls + 3 * b.calls * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) + 8*b.calls*epsChk ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100 := by
  have walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => (PublicCampaign.walletLaw mu nu keys).mass (· = c)) 190 nu := by
    rw [walletLaw_points]; exact keys
  have kb : ∀ k, k < n → ∀ (mode : Nat → World),
      (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint mode)
        (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d
        (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)) ≤ (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) := by
    intro k hk mode
    have core := AttPublicCampaign.key_union_bound pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest mu nu keys ⟨k,hk⟩ (fun _ => mode)
      initial simInitial (fun _ d => entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)
      (fun _ d j r x h => logHorizon mode d j r x h)
    refine le_trans ?_ core
    apply HonestCall.RevPublic.mass_mono
    intro d h
    exact ⟨0, h⟩
  have chargeLe : sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) b.calls ≤ sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) b.calls + 3 * b.calls * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) := by
    have termwise := sumCalls_le_below (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) (fun k => (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) k + 3 * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190)) b.calls (by
      intro k hk
      have hkn : k < n := Nat.lt_of_lt_of_le hk horizon
      have u1 := HonestCall.RevPublic.mass_union (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (k+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal))
      have u2 := HonestCall.RevPublic.mass_union (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) (fun d => HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff k)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal)) (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))
      have k1 := kb k hkn (cutoff (k+1))
      have k2 := kb k hkn (cutoff k)
      dsimp only
      linarith)
    have split : ∀ m, sumCalls (fun k => (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) k + 3 * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190)) m = sumCalls (fun k => (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) m + 3 * m * (((2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K + 2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) : ℚ) / (2 : ℚ)^190) := by
      intro m
      induction m with
      | zero => simp [sumCalls]
      | succ m ih => simp only [sumCalls, ih]; push_cast; ring
    rw [split] at termwise
    exact termwise
  exact aspis_manypayment_test P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C Q1 Q2 (PublicCampaign.walletLaw mu nu keys) nu epsChk hyp walletKeys familyReady capacity afterNative
    coverSim afterSim b horizon realBudget W callsCeiling countedCalls prefixQuerySum continuationQuerySum
    (by linarith) test

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.aspis_manypayment_keys
