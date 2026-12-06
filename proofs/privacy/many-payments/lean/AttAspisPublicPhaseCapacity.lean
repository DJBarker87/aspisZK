/- Attempt-count port of AspisPublicPhaseCapacity.lean at b9abdd62844.
Source SHA-256: 797b132f566573d094b5973063ddd356e541d3b5e7fa9678f9f8963f9c9b1286.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisPublicPhaseCapacity
import AttAspisPublicPhaseTrace
import AspisPublicPhaseTrace
import ProgrammedEmbeddedReadBudget
import AspisCanonicalOracleRecording

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_installed simPhase_read_count simPhase_trace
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

open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed observedWireReply simulateP wireReply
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

open ManySpend.FiniteTree HonestCall.RevPublic

/-- The original native code retains its named read cap under every effective
oracle, including states installed by earlier simulated calls. -/
theorem nativeCode_read_bound (i : Nat) (r : Request) (x : AspisRR.Public)
    (w : Witness F) (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State) :
    readCount (entries ((embed (HonestCall.lift (Public := AspisRR.Public) (Request := Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code i)
      (nativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize i () r x w pc st seed))).runFrom H state).journal) ≤
      ManySpend.Capacity.providerReadCap := by
  exact ManySpend.Capacity.native_effective_read_envelope _ _ H state (.code i) _

/-- The public simulator asks exactly one anchor, even if it was already
programmed. Installed replay entries are patches, not additional reads. -/
theorem simPhase_read_count (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State) :
    readCount (entries ((simPhaseCall (RP exposed) i () r x st sc cc).runFrom H state).journal) = 1 := by
  rw [simPhase_trace]
  cases hp : findPatch state.patches x.pubBytes <;>
    simp only [PTrace.runFrom,hp,entries_inl,entries_inr,entries_append,
      entries_map_inr,entries_nil,List.nil_append,List.append_nil,readCount]

/-- Ruling C's exact oracle state at the new simulator's phase return. It is
also the canonical phase state; coalescing changes diagnostics only. -/
theorem simPhase_installed (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State) :
    ((coalesce (simPhaseCall (RP exposed) i () r x st sc cc)).runFrom H state).final =
      (install i
        (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x st sc.simCoins sc.publicTape
            (effective state.patches H x.pubBytes)).1.2
        {state with reads := (x.pubBytes,.simulator i .code) :: state.reads}).1 := by
  rw [(coalesce_run H _ state).2.2,simPhase_trace]
  rfl

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.nativeCode_read_bound
#print axioms ManySpend.AttProvider.simPhase_read_count
#print axioms ManySpend.AttProvider.simPhase_installed
