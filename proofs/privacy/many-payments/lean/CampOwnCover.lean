import CampOwnCampaign
import JoinCoverBridge

/-! Discharges `coverKernel` generically from `PaymentSide`, before instantiating
with any compiled payment (`AllPayA`). Gives both the `st0.nonces.length ≤ 2^80`
theorem (`≤ (q + k + n + p)/2^100`) and the unconditional arbitrary-store theorem
(`≤ (q + k + n + p)/2^100 + 96 * n * st0.nonces.length / 2^190`). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
noncomputable section
open Classical
namespace ManySpend.CampOwn
open ManySpend.AttPublicCut
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold PVSim.Causal PVSim.Prelude
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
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
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (rest : PublicCampaign.Rest pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

private theorem coverKernel_of_side :
    let RP := AttProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
      (fun _ => sourceVariant P aw ae (ManySpend.OnePayment.start oneWitness onePublic oneWallet))
      (fun x _ => ready x) (ManySpend.OnePayment.family oneWitness) (ManySpend.OnePayment.policy onePublic)
      side.familyTyped side.familyValid side.allocation oneWallet oneWallet cost charges exposed
    let env := ManySpend.CampOwn.environment P aw ae serialize ownWallet D
    ∀ (kF : Fin n)
      (_test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
      (other : Fin n → PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint)
      (outside : Bytes → State),
      let d0 := PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint n rest other rest.outside
      let pref := prefixProgram RP env kF.val d0 C ()
      let start := startRA RP env kF.val d0 C () (ManySpend.OnePayment.family oneWitness)
        (ManySpend.OnePayment.start oneWitness onePublic oneWallet)
      let a := fun i : Candidate pref =>
        candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
      ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
        (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
        (st ss : WalletStore) (j o : Nat),
        (evalProgram (extendTable (addressUnion a) outside h) pref).result = .selected () r deliver next st ss kF.val j o →
        ∀ (σ : PC50), publicKernel P (FullPublication.encode P a)
          (pubView (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).s
            (a (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref)))).store)
          σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
          (fun obs => ∃ e ∈ outputReads62 obs, e.1 ∉ addressUnion a) = 0 := by
  intro RP env kF _test other outside d0 pref start a h r _deliver _next _st _ss _j _o _selected σ
  refine ManySpend.Camp.Cover.kernel_zero_of_statements P aw ae
    (fun idx => (start idx).witness) (fun idx => (start idx).publicInput) (fun idx => (start idx).wallet)
    0 ?_ (select pref (some (evalProgram (extendTable (addressUnion a) outside h) pref))) σ
    ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
  intro idx
  rcases startRA_cases RP env kF.val d0 C () (ManySpend.OnePayment.family oneWitness)
      (ManySpend.OnePayment.start oneWitness onePublic oneWallet) idx with hfb | ⟨_ctx, req, st', ha, heq⟩
  · dsimp only [start]
    rw [hfb]
    exact side.stmtFallback
  · dsimp only [start]
    rw [heq]
    exact side.stmtAllowed req st' ha

theorem repeated_covered_of_side
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : oneWallet.nonces.length ≤ 2^80)
    (hclass : ManySpend.CampOwn.Class C q k n p) :
    type_of% (
      ManySpend.CampOwn.repeated P aw ae serialize oneWitness onePublic oneWallet ownWallet
        ready mu nu side cost charges exposed D q k n p rest C hn1 hn hstore hclass
        (coverKernel_of_side P aw ae serialize oneWitness onePublic oneWallet ownWallet
          ready mu nu side cost charges exposed D n rest C)
    ) :=
  ManySpend.CampOwn.repeated P aw ae serialize oneWitness onePublic oneWallet ownWallet
    ready mu nu side cost charges exposed D q k n p rest C hn1 hn hstore hclass
    (coverKernel_of_side P aw ae serialize oneWitness onePublic oneWallet ownWallet
      ready mu nu side cost charges exposed D n rest C)

theorem repeated_unbounded_store_covered_of_side
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.CampOwn.Class C q k n p) :
    type_of% (
      ManySpend.CampOwn.repeated_unbounded_store P aw ae serialize oneWitness onePublic oneWallet ownWallet
        ready mu nu side cost charges exposed D q k n p rest C hn1 hn hclass
        (coverKernel_of_side P aw ae serialize oneWitness onePublic oneWallet ownWallet
          ready mu nu side cost charges exposed D n rest C)
    ) :=
  ManySpend.CampOwn.repeated_unbounded_store P aw ae serialize oneWitness onePublic oneWallet ownWallet
    ready mu nu side cost charges exposed D q k n p rest C hn1 hn hclass
    (coverKernel_of_side P aw ae serialize oneWitness onePublic oneWallet ownWallet
      ready mu nu side cost charges exposed D n rest C)

end ManySpend.CampOwn
end
#print axioms ManySpend.CampOwn.repeated_covered_of_side
#print axioms ManySpend.CampOwn.repeated_unbounded_store_covered_of_side
