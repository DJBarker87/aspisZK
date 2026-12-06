/- Attempt-count port of AspisPublicOracleRecording.lean at b9abdd62844.
Source SHA-256: c3b4fef075f8f0043b67fcd0a1a0820046b08ff41be8c7c6e6989f5a632da7bb.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisPublicOracleRecording
import AttAspisPublicPhaseCapacity
import AspisPublicPhaseCapacity
import ProgrammedSharedDiagnostics

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_installed simPhase_read_count simPhase_recorded simPhase_trace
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
local instance byteBEq : BEq Bytes := instBEqOfDecidableEq

/-- Ruling C for the actual public sampler: off its canonical programming bad
event, every raw patch is in the phase-return oracle, with its answer and owner,
and was unread before the call's installation. Exact duplicates are harmless.
This does not assert packed-verifier support or acceptance. -/
theorem simPhase_recorded (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State)
    (good : ¬ ProgrammingBad i
      (auxOf ((coalesce (simPhaseCall (RP exposed) i () r x st sc cc)).runFrom H state).journal)) :
    let points := (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st sc.simCoins sc.publicTape
        (effective state.patches H x.pubBytes)).1.2
    ∀ e ∈ points,
      findPatch ((coalesce (simPhaseCall (RP exposed) i () r x st sc cc)).runFrom H state).final.patches
        e.1 = some (e.2,i) ∧
      findReader ((x.pubBytes,.simulator i .code) :: state.reads) e.1 = none := by
  dsimp only
  let points := (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st sc.simCoins sc.publicTape
      (effective state.patches H x.pubBytes)).1.2
  let afterRead : OracleState Bytes State := {state with reads := (x.pubBytes,.simulator i .code) :: state.reads}
  have included : ∀ e ∈ (install i points.eraseDups afterRead).2,
      e ∈ auxOf ((coalesce (simPhaseCall (RP exposed) i () r x st sc cc)).runFrom H state).journal := by
    intro e he
    rw [simPhase_trace]
    cases hp : findPatch state.patches x.pubBytes <;>
      simp only [coalesce,PTrace.runFrom,hp,auxOf,aux_append,aux_map_inr,
        List.nil_append,List.append_nil,points,afterRead,effective,hp,List.mem_cons] at he ⊢
    · exact he
    · exact List.mem_append_right _ he
  have core := CanonicalRecording.raw_recorded_of_no_bad i points afterRead _ included good
  intro e he
  rw [simPhase_installed]
  exact core e he

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.simPhase_recorded
