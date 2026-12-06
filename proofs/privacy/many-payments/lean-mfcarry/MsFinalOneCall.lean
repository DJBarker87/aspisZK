import MsFinalCutLaw
import AspisManyPaymentKeys
import WireMultiPrefixPrivacy

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.MsFinal.Cut
open ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
set_option hygiene false in
local notation "Wire" => W.Wire
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => WireMulti.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => MsFinal.Candidates.dataAt rows fallback (start i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => MsFinal.Candidates.protocolAt rows fallback (start i)
set_option hygiene false in
local notation "aws" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).aw
set_option hygiene false in
local notation "aes" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).ae
variable (Q1 Q2 : Nat)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

/-- One common carrier and one independent ordinal law for the campaign. -/
def campaignLaw (wallet : HonestCall.Law PC50) : Law (Draw Unit Bytes State Seed) :=
  MultiCampaign.law (WireMulti.protocols rows) (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) n rest wallet

/-- Only pathwise campaign capacities and patch coverage. All payment-side
predicates are supplied separately by ScheduleSide. -/
structure Applicability : Prop where
  capacity : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1
  afterNative : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2
  coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape e, e ∈ outputReads62 (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) → e.1 ∈ addressUnion a
  afterSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape,
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2

theorem schedule_oneCall
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (app : Applicability W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2) :
    HonestCall.RevSum.OneCallChargeAt RP env () (campaignLaw W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C (PublicCampaign.walletLaw mu nu side.keys))
      (fun _ => ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) (fun k => (campaignLaw W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff (k+1))) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (k+1)) () C d).journal)) + 2 * (campaignLaw W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff k)) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal) ∨ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff k) () C d).journal))) C n := by
  have walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (fun c => (PublicCampaign.walletLaw mu nu side.keys).mass (· = c)) 190 nu := by
    rw [PublicCut.walletLaw_points]
    exact side.keys
  have hyp : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public)
      (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
      (other : Fin n → Seed) (outside : Bytes → State) (h : AU a → State),
      StatementHypotheses (a (stmtOf (select p) ob h)) epsChk := by
    intro kF test other outside h
    exact MsFinal.Candidates.prefix_hypotheses W rows fallback entry distinct side rel initial simInitial cost charges
      serialize exposed env kF.val d0 C (stmtOf (select p) ob h)
  intro k hk testP
  have h := cut_law W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest ⟨k,hk⟩ C Q1 Q2 (fun z => decide (testP z)) (PublicCampaign.walletLaw mu nu side.keys) nu epsChk (hyp ⟨k,hk⟩ (fun z => decide (testP z))) walletKeys (app.capacity ⟨k,hk⟩ (fun z => decide (testP z))) (app.afterNative ⟨k,hk⟩ (fun z => decide (testP z))) (app.coverSim ⟨k,hk⟩ (fun z => decide (testP z))) (app.afterSim ⟨k,hk⟩ (fun z => decide (testP z)))
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have eqL : (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190) =
      ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk := by
    unfold ManySpend.Arithmetic.oneLoss; ring
  unfold distributionDistance campaignLaw
  apply max_le <;> linarith


end ManySpend.MsFinal.Cut
end
