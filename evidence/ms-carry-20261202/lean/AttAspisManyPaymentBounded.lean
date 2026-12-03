/- Attempt-count port of AspisManyPaymentBounded.lean at b9abdd62844.
Source SHA-256: f6030bcd0603ccc9b9744c622b09a3e184be2bb4973d959356ec0b48acad475c.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisManyPaymentBounded
import AttAspisManyPaymentConsistent
import AttAspisCampaignCall
import AspisManyPaymentConsistent
import AspisCampaignCall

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
open ManySpend.PublicCut hiding aspis_manypayment_bound aspis_manypayment_bound_bounded aspis_manypayment_bound_consistent aspis_manypayment_bound_fresh aspis_manypayment_final aspis_manypayment_keys aspis_manypayment_prog aspis_manypayment_prog_bounded aspis_manypayment_prog_consistent aspis_manypayment_prog_fresh aspis_manypayment_test aspis_oneCall candU cutBR cutBS cutJ cutK cutN cutR cutRA cutS cutSame cut_inner cut_law front_ordinal kernel_point nonra_point ofWeights_points real_point same_bad seedLaw_E3 selected_kernel_joint selected_native_joint sim_point sumCalls_const_q sumCalls_le_below walletLaw_points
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
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => AttFullPublication.reply P a serialize r.publicInput



/-- Item D, UNROUNDED: `aspis_manypayment_bound_consistent` for a campaign that is
CBounded (work, submissions, calls, Np own proofs on every path), with a verifier envelope V and
an own-prover envelope Pw; capacity, afterNative and afterSim are DERIVED with
Q1 = Q2 = bnd = work + submissions*V + Np*Pw + calls*providerReadCap. -/
theorem aspis_manypayment_bound_bounded (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : ManySpend.AttSampler.Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (bounded : ManySpend.CampaignBound.CBounded C b.work b.submissions b.calls Np)
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (AttPublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) epsChk ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved T  := by

  exact aspis_manypayment_bound_consistent P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) mu nu keys epsChk stmtAllowed stmtFallback familyReady
    (fun kF test other outside h => ManySpend.AttCampaignBound.prefix_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _)
    (fun kF test other outside h obs => ManySpend.AttCampaignBound.after_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _ _ _ _ _)
    coverSim
    (fun kF test other outside h r deliver next st ss j o _ σ tape => ManySpend.AttCampaignBound.after_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _ _ _ _ _)
    b horizon realBudget logHorizon T prefixFootprint test

/-- Item D, rounded: as above, distance <= W/2^100; the two query sums are DERIVED
from workCovers (work + submissions*V + Np*Pw <= W). -/
theorem aspis_manypayment_prog_bounded (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (epsChk : ℚ)
    (stmtAllowed : ∀ (r : ManySpend.Request) (st : WalletStore), Allowed policy r →
      StatementHypotheses (candidateData P aw ae (family r.note) r.publicInput st) epsChk)
    (stmtFallback : StatementHypotheses
      (candidateData P aw ae fallback.witness fallback.publicInput fallback.wallet) epsChk)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (coverSim : ∀ (kF : Fin n) (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool), ∀ (other : Fin n → Seed) (outside : Bytes → State), ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : ManySpend.AttSampler.Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (bounded : ManySpend.CampaignBound.CBounded C b.work b.submissions b.calls Np)
    (realBudget : CampaignBudget (RP).base env () (PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)) b .real C)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (workCovers : b.work + b.submissions * V + Np * Pw ≤ W)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (AttPublicCampaign.front pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) policy P.domain aw ae serialize family familyTyped familyValid allocation initial simInitial cost charges exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (arith : 8 * b.calls * epsChk + 3 * b.calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K (initial.nonces.length + simInitial.nonces.length) + ManySpend.Arithmetic.progTerm b.calls n T ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved ≤ (W : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit) → Prop):
    distributionDistance ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((PublicCampaign.law pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (AttPublicCampaign.commonCarrier pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest (PublicCampaign.walletLaw mu nu keys) (candU P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C) C) n rest (PublicCampaign.walletLaw mu nu keys)).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (W : ℚ)/2^100  := by

  have sum : (b.calls : ℚ) * (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) ≤ ManySpend.Arithmetic.repeatedBudget b.calls W := by
    have hq : (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) ≤ W + ManySpend.Capacity.providerReadCap * b.calls := by
      unfold ManySpend.CampaignBound.bnd
      have := Nat.mul_comm b.calls ManySpend.Capacity.providerReadCap
      omega
    have hq' : (((ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) : Nat) : ℚ) ≤ (W : ℚ) + (ManySpend.Capacity.providerReadCap : ℚ) * (b.calls : ℚ) := by
      exact_mod_cast hq
    unfold ManySpend.Arithmetic.repeatedBudget ManySpend.Arithmetic.phaseBudget
    exact mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)
  exact aspis_manypayment_prog_consistent P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest C (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) mu nu keys epsChk stmtAllowed stmtFallback familyReady
    (fun kF test other outside h => ManySpend.AttCampaignBound.prefix_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _)
    (fun kF test other outside h obs => ManySpend.AttCampaignBound.after_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _ _ _ _ _)
    coverSim
    (fun kF test other outside h r deliver next st ss j o _ σ tape => ManySpend.AttCampaignBound.after_capacity _ _ V Pw _ verifyReads ownReads (fun world d i x r st ss H s => ManySpend.AttProvider.aspis_call_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed world d i x r st ss H s) _ _ _ _ _ _ _ _ bounded _ _ _ _ _)
    b horizon realBudget W callsCeiling countedCalls sum sum logHorizon T prefixFootprint arith test

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.aspis_manypayment_bound_bounded
#print axioms ManySpend.AttPublicCut.aspis_manypayment_prog_bounded
