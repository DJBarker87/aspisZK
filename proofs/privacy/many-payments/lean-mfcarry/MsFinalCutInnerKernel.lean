import MsFinalCutInnerDefs
import MultiAverages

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
    (other : Fin n → Seed) (kF : Fin n)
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
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput

theorem cut_kernel_branch
    (capacity : ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (coverSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape e, e ∈ outputReads62 (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) tape,
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (h : AU a → State) (hra : cutRA W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h)
    (σ : PC50) (hsame : cutSame W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h σ) :
    cutK W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside Q1 Q2 test h σ =
    expectation (Multi.tableTapeLaw (WireMulti.protocols rows)) (fun t =>
      cutJ W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside test h σ t) := by
  unfold cutRA at hra
  unfold cutSame at hsame
  have ord := front_ordinal W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest other kF C outside h
  unfold CutObserver.RA at hra
  cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | finished z => rw [hres] at hra; simp at hra
  | selected c' r' deliver next st ss i j o =>
    rw [hres] at hra ord hsame
    have hi : i = kF.val := ord
    subst hi
    have allowed : Allowed (Multi.schedulePolicy rows entry) r' := of_decide_eq_true hra
    have core := kernel_point W rows fallback entry side rel initial simInitial cost charges serialize exposed env kF.val d0 C outside Q1 Q2 test h σ r' deliver next st ss j o hres allowed (hsame allowed) (capacity h)
      (coverSim h r' deliver next st ss j o hres σ) (afterSim h r' deliver next st ss j o hres σ)
    unfold cutK cutJ
    dsimp only at core ⊢
    rw [core, hres]
    dsimp only [WireMulti.adapterAt]
    exact (Multi.tableTapeLaw_coordinate (WireMulti.protocols rows)
      (Multi.lookup rows fallback r'.publicInput) _).symm

end ManySpend.MsFinal.Cut
end
