/- Attempt-count port of PublicEndpointReal.lean at b9abdd62844.
Source SHA-256: 277e539c80f000d39031358dcc45d0052b5d97405d99b6cb29fc44e85f5f2757.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicEndpointReal
import AttAspisAvailabilityHav
import AttPublicCheckedNativeProvenance
import AspisAvailabilityHav
import PublicCheckedNativeProvenance
import ProgrammedEmbeddedReadBudget

/-! The REAL selected call at a reached, allowed cut: the full canonical
endpoint observation is the retained after program evaluated on the draw's own
oracle, fed with the actual native wire reply. A real call installs no patch,
so the second-phase oracle is the unpatched base. replyMatch is derived from
the checked-call structure, not assumed; hav is the store-free instance. -/
noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_frame checked_real_owned checked_sim_binding endpoint_after endpoint_real_after endpoint_reference endpoint_sim_joint_after endpoint_sim_joint_after_ready endpoint_suffix_reference hav_store_free nativeCode nativeCode_owned nativeCode_programmed_owned nativeCode_read_bound nativeCode_run nativeReply native_phase_trace provider provider_coherent publicPhases simPhase_frame simPhase_installed simPhase_overwrite simPhase_read_count simPhase_recorded simPhase_relation simPhase_trace suffix_same_at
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

open ManySpend.LocalReservation ManySpend.NativeProvenance HonestCall.RevPublic

theorem endpoint_real_after (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
    (isReal : mode k = .real)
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
    let nativeReply := ((HonestCall.lift (Public := AspisRR.Public) (Request := Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code k)
      (nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize
        k () r r.publicInput (family r.note) (d.samplerCoins k).realCoins st (d.codeCoins k))).run d.oracle).1.1
    ManySpend.TraceFold.evalProgram d.oracle
      (CutObserver.after (RP exposed) env d (fun _ reply => reply) test nativeReply front) =
      test (pobservation (HonestCall.RevPublic.canonicalExecution (RP exposed) env mode () C d)) := by
  intro front nativeReply
  have frontPatches : front.final.patches = [] := OracleRelation.seek_patches (RP exposed) env d k d.oracle C ()
    initial simInitial 0 0 0 OracleState.empty
  have baseTable : effective front.final.patches d.oracle = d.oracle := by
    funext q; simp only [frontPatches,effective,findPatch]
  have embedRun := runFrom_embed_effective d.oracle
    (checkedCall (RP exposed).base .real d k () r st ss) front.final
  have callEq : pcheckedCall (RP exposed) (mode k) d k () r st ss =
      embed (checkedCall (RP exposed).base .real d k () r st ss) := by
    rw [isReal]; rfl
  have replyMatch : (if (RP exposed).base.allowed () r then nativeReply else none) =
      ((pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom d.oracle front.final).result.1 := by
    rw [callEq,embedRun.1,baseTable,if_pos (of_decide_eq_true allowed)]
    simp only [checkedCall,Trace.run]
    split
    · simp only [Trace.run,run_bind]
      rw [show d.family = () from Subsingleton.elim _ _,native_phase_trace]
      simp only [Trace.run]
      rfl
    · rename_i h
      exact absurd allowed h
  have core := endpoint_after pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env d C mode k
    before after r deliver next st ss j o reached off good (fun _ reply => reply) nativeReply test replyMatch
    (hav_store_free ready _ _ k)
  dsimp only at core
  have eff : effective ((pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom d.oracle
      front.final).final.patches d.oracle = d.oracle := by
    rw [callEq,embedRun.2.2]; exact baseTable
  rw [eff] at core
  exact core

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.endpoint_real_after
