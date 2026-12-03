/- Attempt-count port of PublicSimOverwrite.lean at b9abdd62844.
Source SHA-256: e308db80499fc421affb5ed291eeadfdf42ccc62da00f433cec4b464d3174451.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicSimOverwrite
import AttAspisPublicOracleRecording
import AspisPublicOracleRecording
import ProgrammedInstallOverwrite
import ProgrammedCanonicalLocalization

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native checked_sim_binding nativeCode nativeCode_read_bound nativeCode_run nativeReply provider provider_coherent publicPhases simPhase_installed simPhase_overwrite simPhase_read_count simPhase_recorded simPhase_trace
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
local instance overwriteByteBEq : BEq Bytes := instBEqOfDecidableEq

/-- The actual phase table equals the analytic replay overwrite off the
canonical event. The anchor exclusion follows from its actual preceding read. -/
theorem simPhase_overwrite (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (state : OracleState Bytes State)
    (good : ¬ ProgrammingBad i
      (auxOf ((coalesce (simPhaseCall (RP exposed) i () r x st sc cc)).runFrom H state).journal)) :
    let points := (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st sc.simCoins sc.publicTape
        (effective state.patches H x.pubBytes)).1.2
    effective ((simPhaseCall (RP exposed) i () r x st sc cc).runFrom H state).final.patches H =
      fun q => (PTOP.AspisPrivacyCertificate39P.detOfLog39 (fun q => q = x.pubBytes) points q).getD
        (effective state.patches H q) := by
  have recorded := simPhase_recorded pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r x st sc cc H state good
  dsimp only at recorded ⊢
  rw [← (coalesce_run H _ state).2.2,simPhase_installed]
  rw [simPhase_installed] at recorded
  apply InstallOverwrite.recorded
  · intro e he eq
    have unread := (recorded e he).2
    simp only [findReader,eq,if_pos rfl] at unread
    contradiction
  · intro e he
    exact (recorded e he).1

/-- The checked simulated branch retains the very same wire reply and installed
oracle; denial is excluded only to identify the branch that executes a phase. -/
theorem checked_sim_binding (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (i : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State)
    (allowed : @decide ((RP exposed).base.allowed () r) ((RP exposed).base.allowedDecidable () r) = true)
    (good : ¬ ProgrammingBad i (auxOf
      ((coalesce (pcheckedCall (RP exposed) .simulated d i () r st ss)).runFrom H state).journal)) :
    let z := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize r.publicInput ss
      (d.simSamplerCoins i).simCoins (d.simSamplerCoins i).publicTape
      (effective state.patches H r.publicInput.pubBytes)
    let call := (pcheckedCall (RP exposed) .simulated d i () r st ss).runFrom H state
    call.result.1 = z.1.1 ∧ effective call.final.patches H =
      fun q => (PTOP.AspisPrivacyCertificate39P.detOfLog39
        (fun q => q = r.publicInput.pubBytes) z.1.2 q).getD (effective state.patches H q) := by
  have localGood : ¬ ProgrammingBad i (auxOf ((coalesce (simPhaseCall (RP exposed) i () r r.publicInput
      ss (d.simSamplerCoins i) (d.simCodeCoins i))).runFrom H state).journal) := by
    intro bad
    exact good (CanonicalLocalization.programming_mono i _ _
      (CanonicalLocalization.phase_aux_in_checked (RP exposed) d i () r st ss H state allowed) bad)
  have table := simPhase_overwrite pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed i r r.publicInput
    ss (d.simSamplerCoins i) (d.simCodeCoins i) H state localGood
  dsimp only
  constructor
  · simp only [pcheckedCall,allowed,if_true,runFrom_bind,PTrace.runFrom]
    rw [simPhase_trace]
    rfl
  · have pub : (RP exposed).base.publicOf d.family () r = r.publicInput := rfl
    simpa only [pcheckedCall,allowed,if_true,runFrom_bind,PTrace.runFrom,pub] using table

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.simPhase_overwrite
#print axioms ManySpend.AttProvider.checked_sim_binding
