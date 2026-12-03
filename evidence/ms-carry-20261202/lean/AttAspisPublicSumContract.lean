/- Attempt-count port of AspisPublicSumContract.lean at b9abdd62844.
Source SHA-256: 396460bda0e863716d839c54c5779d7a5095943ffff5bc5f35b443c346518e6f.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisPublicSumContract
import AttAspisAvailabilityHav
import AspisAvailabilityHav
import HonestCallConstComposition
import ManyPaymentWorkContract
import AspisPublicPointDomains

/-! Aspis many-payment privacy in the contract form E <= W/2^100, for the
PUBLIC provider (public-only simulator, store-free availability), per campaign
and per law, under the summed-charge composition. The one-call obligation at
each cut below the horizon is the remaining named hypothesis (item 5); the
local loss per cut is the one-payment bound at capacities Q1 k, Q2 k INCLUDING
the self-check term 8*epsChk (not set to zero: the zero substitution is vacuous
at a real payment). Public points are the statement anchors. -/
noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native aspis_contract_at checked_frame checked_sim_binding endpoint_after endpoint_reference endpoint_sim_joint_after endpoint_sim_joint_after_ready endpoint_suffix_reference hav_store_free nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_frame simPhase_installed simPhase_overwrite simPhase_read_count simPhase_recorded simPhase_relation simPhase_trace suffix_same_at sumCalls_oneLoss
open ManySpend.AttProvider
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler hiding adapterResult adapterResult_reservations adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed callStore_extension observedWireReply simulateP wireReply
open ManySpend.AttSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256) (ready : AspisRR.Public → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges

theorem sumCalls_oneLoss (Q1 Q2 : Nat → ℚ) (epsChk : ℚ) (m : Nat) :
    sumCalls (fun k => ManySpend.Arithmetic.oneLoss (Q1 k) (Q2 k) + 8*epsChk) m =
      ManySpend.Arithmetic.localTotal m (sumCalls Q1 m) (sumCalls Q2 m) + 8*m*epsChk := by
  induction m with
  | zero => simp [sumCalls, ManySpend.Arithmetic.localTotal]
  | succ m ih =>
    rw [sumCalls, ih]
    simp only [sumCalls, ManySpend.Arithmetic.localTotal, ManySpend.Arithmetic.oneLoss]
    push_cast
    ring

/-- Contract form for one campaign C and its law. Every remaining premise is
displayed: the per-cut one-call obligation (item 5), the horizon, the real
endpoint budget, the call ceiling, the counted-work convention n <= W, the
two capacity sums, and one reuse allocation that carries the summed bad-event
charges together with the self-check term. -/
theorem aspis_contract_at (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (law : Law (Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (n : Nat) (Q1 Q2 : Nat → ℚ) (epsChk : ℚ)
    (oneCall : HonestCall.RevSum.OneCallConstAt ManySpend.PublicDomains.publicPoints (RP exposed) env () law
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial)
      (fun k => ManySpend.Arithmetic.oneLoss (Q1 k) (Q2 k) + 8*epsChk) C n)
    (b : Budget) (horizon : b.calls ≤ n)
    (realBudget : CampaignBudget (RP exposed).base env () law b .real C)
    (W : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ W)
    (prefixQuerySum : sumCalls Q1 b.calls ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (continuationQuerySum : sumCalls Q2 b.calls ≤ ManySpend.Arithmetic.repeatedBudget b.calls W)
    (reuseAllocation : sumCalls (HonestCall.RevSum.sumBad ManySpend.PublicDomains.publicPoints (RP exposed) env () law
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) C) b.calls +
        8*b.calls*epsChk ≤ (W : ℚ)/2^101) :
    distributionDistance (law.mass (fun d => (execution (RP exposed).base env .real () C d).1.1 = true))
      (law.mass (fun d => (pexecution (RP exposed) env .simulated () C d).result.1 = true)) ≤
      (W : ℚ)/2^100 := by
  have composed := HonestCall.RevSum.rmanyCall_const ManySpend.PublicDomains.publicPoints (RP exposed) env () law
    (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint)
    (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial)
    _ C n oneCall b horizon realBudget
  rw [sumCalls_oneLoss] at composed
  have numeric := ManySpend.Arithmetic.counted_work_contract b.calls W callsCeiling countedCalls
    (shared := sumCalls (HonestCall.RevSum.sumBad ManySpend.PublicDomains.publicPoints (RP exposed) env () law
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) C) b.calls +
        8*b.calls*epsChk) (cross := 0) (prog := 0) (keys := 0)
    prefixQuerySum continuationQuerySum (by linarith)
  unfold ManySpend.Arithmetic.total at numeric
  linarith

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.sumCalls_oneLoss
#print axioms ManySpend.AttProvider.aspis_contract_at
