import CampOwnEnvironment
import CampOwnEndpoints
import CampOwnArithmetic
import PinnedInstanceInterface
import CampCoverReduction
import CampaignHorizon
import AttAspisPatchFootprint
import AttAspisManyPaymentBounded

/-! Contract metric for the joint publication/attempt-index view, with:
(A) own proving enabled via the honest prover (`Pw = providerReadCap = 28423216`)
    for any campaign in `CBounded C q k n p`;
(B) arbitrary initial wallet store `oneWallet : WalletStore`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.CampOwn
open ManySpend.AttPublicCut
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate55fP
local notation "Wire" => ManySpend.AttSampler.Wire
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (oneWitness : ManySpend.Witness F)
    (onePublic : AspisRR.Public) (oneWallet ownWallet : WalletStore)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (side : ManySpend.OnePayment.PaymentSide P aw ae oneWitness onePublic oneWallet ready mu nu 0)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
set_option hygiene false in
local notation "family" => ManySpend.OnePayment.family oneWitness
set_option hygiene false in
local notation "policy" => ManySpend.OnePayment.policy onePublic
set_option hygiene false in
local notation "reference" => ManySpend.OnePayment.start oneWitness onePublic oneWallet
set_option hygiene false in
local notation "fallback" => ManySpend.OnePayment.start oneWitness onePublic oneWallet
set_option hygiene false in
local notation "familyTyped" => side.familyTyped
set_option hygiene false in
local notation "familyValid" => side.familyValid
set_option hygiene false in
local notation "allocation" => side.allocation
set_option hygiene false in
local notation "RP" => AttProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
  (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x)
  family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed
set_option hygiene false in
local notation "Seed" => PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint
variable (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
set_option hygiene false in
local notation "Pw" => ManySpend.Capacity.providerReadCap
set_option hygiene false in
local notation "env" => ManySpend.CampOwn.environment P aw ae serialize ownWallet D
set_option hygiene false in
local notation "b" => ManySpend.CampOwn.budget Pw q k n p
set_option hygiene false in
local notation "W" => ManySpend.CampOwn.work q k n p
variable (rest : PublicCampaign.Rest pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint n rest other rest.outside
set_option hygiene false in
local notation "MC" => C
set_option hygiene false in
local notation "pref" => prefixProgram RP env kF.val d0 MC ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 MC () family fallback
set_option hygiene false in
local notation "a" => fun i : Candidate pref => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet

theorem repeated_unrounded
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (coverKernel : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) pref).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50), publicKernel P (FullPublication.encode P a)
        (pubView (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).s
          (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).store)
        σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
        (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
      (oneWallet.nonces.length + oneWallet.nonces.length)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p)
      0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 Pw p b) := by
  have budgets := ManySpend.CampOwn.endpoint_budgets RP env Pw
    (ManySpend.CampOwn.ownReads P aw ae serialize ownWallet D) ()
    (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys))
    C q k n p hclass
  have cover : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) pref).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a := by
    intro kF test other outside h r deliver next st ss j o selected σ tape e he
    exact ManySpend.Camp.Cover.coverSim_of_kernel_zero P a _ σ _
      (coverKernel kF test other outside h r deliver next st ss j o selected σ) tape e he
  have bounded : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n := by
    intro mode d j r x hm
    exact ManySpend.CampaignBound.bounded_horizon RP env mode () C d (q + p * Pw) k n p bounded j r x hm
  have pf : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (AttPublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation oneWallet oneWallet cost charges exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ ManySpend.CampOwn.footprintT 1111 Pw p b := by
    intro m j d
    have h := AttPublicCampaign.front_footprint pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation oneWallet oneWallet cost charges exposed env C 1111 Pw (ManySpend.CampOwn.verifyReads P aw ae serialize ownWallet D) (ManySpend.CampOwn.ownReads P aw ae serialize ownWallet D) (q + p * Pw) k n p bounded (cutoff m) j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampOwn.footprintT
    exact_mod_cast h1
  exact ManySpend.AttPublicCut.aspis_manypayment_bound_bounded P aw ae serialize reference ready family policy
    familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest C
    mu nu side.keys 0 side.stmtAllowed side.stmtFallback side.familyReady cover b (Nat.le_refl n)
    1111 Pw p (ManySpend.CampOwn.verifyReads P aw ae serialize ownWallet D)
    (ManySpend.CampOwn.ownReads P aw ae serialize ownWallet D) bounded budgets.1 logH
    (ManySpend.CampOwn.footprintT 1111 Pw p b) pf test

theorem repeated
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : oneWallet.nonces.length ≤ 2^80)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (coverKernel : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) pref).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50), publicKernel P (FullPublication.encode P a)
        (pubView (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).s
          (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).store)
        σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
        (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
    (W : ℚ) / 2^100 :=
  (repeated_unrounded P aw ae serialize oneWitness onePublic oneWallet ownWallet ready mu nu side
    cost charges exposed D q k n p rest C hclass coverKernel test).trans
    (ManySpend.CampOwn.arithmetic q k n p oneWallet.nonces.length hn1 hn hstore)

theorem repeated_unbounded_store
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (coverKernel : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) pref).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50), publicKernel P (FullPublication.encode P a)
        (pubView (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).s
          (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).store)
        σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
        (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu side.keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation oneWallet oneWallet cost charges exposed fallback env n rest MC) MC) n rest (PublicCampaign.walletLaw mu nu side.keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
    (W : ℚ) / 2^100 + 96 * (n : ℚ) * (oneWallet.nonces.length : ℚ) / 2^190 :=
  (repeated_unrounded P aw ae serialize oneWitness onePublic oneWallet ownWallet ready mu nu side
    cost charges exposed D q k n p rest C hclass coverKernel test).trans
    (ManySpend.CampOwn.arithmetic_unbounded q k n p oneWallet.nonces.length hn1 hn)

end ManySpend.CampOwn
end
#print axioms ManySpend.CampOwn.repeated_unrounded
#print axioms ManySpend.CampOwn.repeated
#print axioms ManySpend.CampOwn.repeated_unbounded_store
