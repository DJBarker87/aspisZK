/- Attempt-count port of AspisAvailabilityHav.lean at b9abdd62844.
Source SHA-256: 2681b31f4a0e66f3e94f4a5718df179bd80b225e90438186f617186b07822862.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisAvailabilityHav
import AttPublicEndpointJoint
import PublicEndpointJoint

/-! hav, decided from the model. The native call reads availability only from
its witness record (candidate_available, native_available): it never reads the
nonce store or history. Hence a public availability callback that ignores the
store is always available for the provider, and for every such callback the
suffix premise hav of endpoint_after holds definitionally, for every campaign,
draw, schedule, cut and pair of stores. What remains is the ALIGNMENT premise
familyReady: each allowed request's witness flags equal ready of its public input. -/

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_frame checked_sim_binding endpoint_after endpoint_reference endpoint_sim_joint_after endpoint_sim_joint_after_ready endpoint_suffix_reference hav_store_free nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_frame simPhase_installed simPhase_overwrite simPhase_read_count simPhase_recorded simPhase_relation simPhase_trace suffix_same_at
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

/-- hav for every store-free availability callback, in the exact quantified
form demanded by endpoint_after: all later reached requests, ALL store pairs. -/
theorem hav_store_free (keys : State → Prop) (log : List (Entry AspisRR.Public Request ManySpend.AttSampler.Wire Bytes State Unit))
    (k : Nat) :
    ∀ i (r : Request) (a b : WalletStore), k < i → Entry.event (.request i r r.publicInput) ∈ log →
      ManySpend.LocalReservation.SameAt keys a.nonces b.nonces →
      (fun x (_ : WalletStore) => ready x) r.publicInput a = (fun x (_ : WalletStore) => ready x) r.publicInput b :=
  fun _ _ _ _ _ _ _ => rfl

/-- The simulated endpoint identity at the store-free instance: hav discharged. -/
theorem endpoint_sim_joint_after_ready (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
    (sim : mode k = .simulated)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated)
    (r : Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot g base words layout tower ext terminal queryPoint foldPoint mode)
      (AttPublicKeys.initial pivot g base words layout tower ext terminal queryPoint foldPoint initial simInitial) k d
      (entries (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal))
    (good : ¬ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal))
    (allowed : @decide ((RP exposed).base.allowed () r) ((RP exposed).base.allowedDecidable () r) = true)
    (test : (Bool × List (Seen AspisRR.Public Request ManySpend.AttSampler.Wire Bytes State Unit)) → Bool) :
    let front := (CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let z := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant (fun x _ => ready x) serialize r.publicInput ss
      (d.simSamplerCoins k).simCoins (d.simSamplerCoins k).publicTape (d.oracle r.publicInput.pubBytes)
    CutObserver.jointAfter (RP exposed) env d test front
      (fun q => q = r.publicInput.pubBytes) d.oracle z.1 =
      test (pobservation (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d)) :=
  endpoint_sim_joint_after pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env d C mode k
    sim before after r deliver next st ss j o reached off good allowed test
    (hav_store_free ready _ _ k)

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.hav_store_free
#print axioms ManySpend.AttProvider.endpoint_sim_joint_after_ready
