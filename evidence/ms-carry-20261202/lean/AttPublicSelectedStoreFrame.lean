/- Attempt-count port of PublicSelectedStoreFrame.lean at b9abdd62844.
Source SHA-256: d1cf94c1ed60737e4a4593c0c0871fb0160467f4a32fcb8c7503c47e6ed858ca.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicSelectedStoreFrame
import AttPublicSimPhaseRelation
import AttPublicStoreProvenance
import AttPublicCampaignKeys
import PublicSimPhaseRelation
import PublicStoreProvenance
import ProgrammedPrefixInvariant
import PublicCampaignKeys

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_frame nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_frame simPhase_relation simPhase_trace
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

/-- A selected simulator call changes only its own reservation coordinates.
The complete pre-call store is retained as a common suffix reference. -/
theorem simPhase_frame (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (ss : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State) :
    SameAt (fun n => ¬ SelectedKeys sc.simCoins n)
      ((simPhaseCall (RP exposed) i () r x ss sc cc).runFrom H state).result.2.nonces ss.nonces := by
  rw [simPhase_trace]
  simp only [PTrace.runFrom]
  obtain ⟨extra,eq,owned⟩ := adapterResult_reservations pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x ss sc.simCoins sc.publicTape
      (effective state.patches H x.pubBytes)
  rw [eq]
  exact sameAt_remove_foreign _ ss.nonces extra (fun e he hn => hn (owned e he))

/-- At either endpoint, the actual selected call leaves its simulator store
unchanged outside the selected mode's keys, including a denied request. -/
theorem checked_frame (exposed : ManySpend.AttSampler.Wire → List Bytes) (mode : Nat → World)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (k : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State) :
    SameAt (fun n => ¬ SelectedKeys (AttPublicKeys.coins pivot g base words layout tower ext terminal queryPoint foldPoint mode d k) n)
      ((pcheckedCall (RP exposed) (mode k) d k () r st ss).runFrom H state).result.2.2.nonces ss.nonces := by
  cases hm : mode k with
  | real =>
    rw [PrefixInvariant.real_simStore]
    exact fun _ _ => Iff.rfl
  | simulated =>
    simp only [pcheckedCall,PTrace.runFrom]
    split
    · simp only [PTrace.runFrom,runFrom_bind]
      have hp : (RP exposed).base.publicOf d.family () r = r.publicInput := rfl
      rw [hp]
      simpa only [AttPublicKeys.coins,hm] using
        simPhase_frame pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed k r r.publicInput
          ss (d.simSamplerCoins k) (d.simCodeCoins k) H state
    · exact fun _ _ => Iff.rfl

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.simPhase_frame
#print axioms ManySpend.AttProvider.checked_frame
