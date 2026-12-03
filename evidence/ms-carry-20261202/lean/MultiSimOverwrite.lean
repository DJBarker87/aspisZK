import MultiSimReceipt
import ProgrammedSharedDiagnostics
import ProgrammedInstallOverwrite
import ProgrammedCanonicalLocalization

noncomputable section
open Classical
namespace ManySpend.MultiTable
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

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
local notation "Wire" => ManySpend2.AspisPublication.Publication
set_option hygiene false in
local notation "RP" => provider rows fallback entry side initial simInitial cost charges serialize exposed
open ManySpend.LocalReservation HonestCall.RevPublic


open ManySpend.FiniteTree HonestCall.RevPublic
local instance overwriteByteBEq : BEq Bytes := instBEqOfDecidableEq

/-- Ruling C's exact oracle state at the new simulator's phase return. It is
also the canonical phase state; coalescing changes diagnostics only. -/
theorem simPhase_installed (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : Seed rows)
    (H : Bytes → State) (state : OracleState Bytes State) :
    ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H state).final =
      (install i
        (adapterAt rows fallback serialize x st sc
            (effective state.patches H x.pubBytes)).1.2
        {state with reads := (x.pubBytes,.simulator i .code) :: state.reads}).1 := by
  rw [(coalesce_run H _ state).2.2,simPhase_trace]
  rfl


/-- Ruling C for the actual public sampler: off its canonical programming bad
event, every raw patch is in the phase-return oracle, with its answer and owner,
and was unread before the call's installation. Exact duplicates are harmless.
This does not assert packed-verifier support or acceptance. -/
theorem simPhase_recorded (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : Seed rows)
    (H : Bytes → State) (state : OracleState Bytes State)
    (good : ¬ ProgrammingBad i
      (auxOf ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H state).journal)) :
    let points := (adapterAt rows fallback serialize x st sc
        (effective state.patches H x.pubBytes)).1.2
    ∀ e ∈ points,
      findPatch ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H state).final.patches
        e.1 = some (e.2,i) ∧
      findReader ((x.pubBytes,.simulator i .code) :: state.reads) e.1 = none := by
  dsimp only
  let points := (adapterAt rows fallback serialize x st sc
      (effective state.patches H x.pubBytes)).1.2
  let afterRead : OracleState Bytes State := {state with reads := (x.pubBytes,.simulator i .code) :: state.reads}
  have included : ∀ e ∈ (install i points.eraseDups afterRead).2,
      e ∈ auxOf ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H state).journal := by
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


/-- The actual phase table equals the analytic replay overwrite off the
canonical event. The anchor exclusion follows from its actual preceding read. -/
theorem simPhase_overwrite (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : Seed rows)
    (H : Bytes → State) (state : OracleState Bytes State)
    (good : ¬ ProgrammingBad i
      (auxOf ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H state).journal)) :
    let points := (adapterAt rows fallback serialize x st sc
        (effective state.patches H x.pubBytes)).1.2
    effective ((simPhaseCall RP i () r x st sc cc).runFrom H state).final.patches H =
      fun q => (PTOP.AspisPrivacyCertificate39P.detOfLog39 (fun q => q = x.pubBytes) points q).getD
        (effective state.patches H q) := by
  have recorded := simPhase_recorded rows fallback entry side initial simInitial cost charges serialize exposed i r x st sc cc H state good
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
theorem checked_sim_binding (d : Draw Unit Bytes State (Seed rows))
    (i : Nat) (r : Request) (st ss : WalletStore) (H : Bytes → State) (state : OracleState Bytes State)
    (allowed : @decide ((RP).base.allowed () r) ((RP).base.allowedDecidable () r) = true)
    (good : ¬ ProgrammingBad i (auxOf
      ((coalesce (pcheckedCall RP .simulated d i () r st ss)).runFrom H state).journal)) :
    let z := adapterAt rows fallback serialize r.publicInput ss (d.simSamplerCoins i)
      (effective state.patches H r.publicInput.pubBytes)
    let call := (pcheckedCall RP .simulated d i () r st ss).runFrom H state
    call.result.1 = z.1.1 ∧ effective call.final.patches H =
      fun q => (PTOP.AspisPrivacyCertificate39P.detOfLog39
        (fun q => q = r.publicInput.pubBytes) z.1.2 q).getD (effective state.patches H q) := by
  have localGood : ¬ ProgrammingBad i (auxOf ((coalesce (simPhaseCall RP i () r r.publicInput
      ss (d.simSamplerCoins i) (d.simCodeCoins i))).runFrom H state).journal) := by
    intro bad
    exact good (CanonicalLocalization.programming_mono i _ _
      (CanonicalLocalization.phase_aux_in_checked RP d i () r st ss H state allowed) bad)
  have table := simPhase_overwrite rows fallback entry side initial simInitial cost charges serialize exposed i r r.publicInput
    ss (d.simSamplerCoins i) (d.simCodeCoins i) H state localGood
  dsimp only
  constructor
  · simp only [pcheckedCall,allowed,if_true,runFrom_bind,PTrace.runFrom]
    rw [simPhase_trace]
    rfl
  · have pub : (RP).base.publicOf d.family () r = r.publicInput := rfl
    simpa only [pcheckedCall,allowed,if_true,runFrom_bind,PTrace.runFrom,pub] using table


end ManySpend.MultiTable
end
#print axioms ManySpend.MultiTable.simPhase_installed
#print axioms ManySpend.MultiTable.simPhase_recorded
#print axioms ManySpend.MultiTable.simPhase_overwrite
#print axioms ManySpend.MultiTable.checked_sim_binding
