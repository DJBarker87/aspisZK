/- Attempt-count port of PublicEndpointJoint.lean at b9abdd62844.
Source SHA-256: acc21f6fc04bcb5fdaf2509e74f729deebe3d4c58a65b1ab0988f13349b54f0f.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicEndpointJoint
import AttPublicEndpointAfter
import AttPublicSimOverwrite
import PublicEndpointAfter
import PublicSimOverwrite
import ProgrammedJointAfter

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_frame checked_sim_binding endpoint_after endpoint_reference endpoint_sim_joint_after endpoint_suffix_reference nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_frame simPhase_installed simPhase_overwrite simPhase_read_count simPhase_recorded simPhase_relation simPhase_trace suffix_same_at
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

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

open ManySpend.LocalReservation

/-- Actual simulated endpoint as a function of the adapter's JOINT wire reply
and patches, with no assumed reply or table identity. Global canonical bad
exclusion supplies the local installation equality. -/
theorem endpoint_sim_joint_after (exposed : ManySpend.AttSampler.Wire → List Bytes)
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
    (test : (Bool × List (Seen AspisRR.Public Request ManySpend.AttSampler.Wire Bytes State Unit)) → Bool)
    (hav : ∀ i r a b, k < i → Entry.event (.request i r r.publicInput) ∈
      entries (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d).journal →
      SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
        a.nonces b.nonces → available r.publicInput a = available r.publicInput b) :
    let front := (CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let z := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize r.publicInput ss
      (d.simSamplerCoins k).simCoins (d.simSamplerCoins k).publicTape (d.oracle r.publicInput.pubBytes)
    CutObserver.jointAfter (RP exposed) env d test front
      (fun q => q = r.publicInput.pubBytes) d.oracle z.1 =
      test (pobservation (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d)) := by
  let front := (CampaignSplice.seek (RP exposed) env (fun _ => .real) k d C ()
    initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
  have frontEq := CampaignSplice.seek_congr (RP exposed) env mode (fun _ => .real) k d before C ()
    initial simInitial 0 0 0 (Nat.zero_le k)
  have reachedMode : ((CampaignSplice.seek (RP exposed) env mode k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o := by rw [frontEq]; exact reached
  have localGood : ¬ ProgrammingBad k (auxOf ((HonestCall.RevPublic.coalesce
      (pcheckedCall (RP exposed) .simulated d k () r st ss)).runFrom d.oracle front.final).journal) := by
    intro bad
    apply good
    apply CanonicalLocalization.programming_mono k _ _ ?_ bad
    have included := CanonicalLocalization.selected_aux_in_endpoint (RP exposed) env mode k d C () ()
      r deliver next st ss j o reachedMode
    change ∀ e ∈ auxOf ((HonestCall.RevPublic.coalesce (pcheckedCall (RP exposed) (mode k) d k () r st ss)).runFrom
      d.oracle ((CampaignSplice.seek (RP exposed) env mode k d C () initial simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).final).journal, _ at included
    rw [frontEq,sim] at included
    exact included
  have empty : front.final.patches = [] := OracleRelation.seek_patches (RP exposed) env d k d.oracle C ()
    initial simInitial 0 0 0 OracleState.empty
  have baseTable : effective front.final.patches d.oracle = d.oracle := by
    funext q; simp only [empty,effective,findPatch]
  have binding := checked_sim_binding pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed d k r st ss
    d.oracle front.final allowed localGood
  dsimp only at binding
  rw [baseTable] at binding
  let z := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize r.publicInput ss
    (d.simSamplerCoins k).simCoins (d.simSamplerCoins k).publicTape (d.oracle r.publicInput.pubBytes)
  have matchReply : (if (RP exposed).base.allowed () r then z.1.1 else none) =
      ((pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom d.oracle front.final).result.1 := by
    rw [if_pos (of_decide_eq_true allowed),sim]
    exact binding.1.symm
  have core := endpoint_after pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env d C mode k
    before after r deliver next st ss j o reached off good (fun _ reply => reply) z.1.1 test matchReply hav
  dsimp only at core ⊢
  rw [sim,binding.2] at core
  exact core

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.endpoint_sim_joint_after
