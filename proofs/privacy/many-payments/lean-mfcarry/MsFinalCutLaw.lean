import MsFinalCutInner
import WireMultiCarrier
import WireMultiCarrier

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
    (kF : Fin n)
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
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

/-- All adaptive prefix candidate unions on the same table seed family. -/
def candU (j : Fin (n+1)) (other : Fin n → Seed) : Finset Bytes :=
  addressUnion (fun i : Candidate (prefixProgram RP env j.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()) =>
    MsFinal.Candidates.dataAt rows fallback
      (startRA RP env j.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C () (Multi.scheduleFamily rows entry)
        (MsFinal.Candidates.fallbackStart rows fallback) i))

/-- One cut of the actual Aspis campaign law (horizon n, common carrier):
the hybrid distance is at most the adaptive one-payment bound plus the real
hybrid's KeyClash/ProgrammingBad mass and twice the simulated hybrid's. -/
theorem cut_law (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (hyp : ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu)
    (capacity : ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (coverSim : ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape e, e ∈ outputReads62 (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape,
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    |(MultiCampaign.law (WireMulti.protocols rows) (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) n rest wallet).mass (fun d => test (pobservation (pscheduledExecution RP env (cutoff (kF.val+1)) () C d)) = true) -
      (MultiCampaign.law (WireMulti.protocols rows) (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) n rest wallet).mass (fun d => test (pobservation (pscheduledExecution RP env (cutoff kF.val) () C d)) = true)| ≤
      (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190) + (MultiCampaign.law (WireMulti.protocols rows) (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff (kF.val+1))) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) kF.val d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C d).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C d).journal)) +
        2 * (MultiCampaign.law (WireMulti.protocols rows) (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) n rest wallet).mass (fun d => HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) (cutoff kF.val)) (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) kF.val d (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C d).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C d).journal)) := by
  refine WireMulti.Campaign.event_split_bound (WireMulti.protocols rows) RP env n rest wallet
    (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C
    kF _ _ _ _ _ ?_
  intro other outside'
  have core := cut_inner W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C (ManySpend.FiniteTree.outsideTable (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest wallet (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C) ((candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) kF.castSucc other) rest.outside outside') Q1 Q2 test
    wallet nu epsChk (hyp other _) walletKeys (capacity other _) (afterNative other _)
    (coverSim other _) (afterSim other _)
  unfold cutR cutS cutBR cutBS at core
  unfold WireMulti.Campaign.selectedValue
  simp only [Multi.tableSeedLaw_E3]
  unfold PTOP.T1AssemblyPivot.indicator at core ⊢
  convert core using 4
  all_goals first
    | rfl
    | exact HEq.rfl

end ManySpend.MsFinal.Cut
end
