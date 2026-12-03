/- Attempt-count port of AspisPublicOracleSafety.lean at b9abdd62844.
Source SHA-256: ef1bb9fdd51272fe86c489bf7b568c4ea9eeb29e369a2f715bfa44b5daba347d.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AspisPublicOracleSafety
import AttAspisPublicPhaseTrace
import AttSimAdapter
import AspisPublicPhaseTrace
import PublicCallPublication
import ProgrammedAllowedSafeCampaign
import AspisPublicPointDomains

noncomputable section
open Classical
namespace ManySpend.AttProvider
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply provider provider_coherent publicPhases public_answers simPhase_trace simulated_safe_of_valid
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

open HonestCall.RevPublic
open ManySpend2.AspisPublication (PublicShape)

/-- The public simulator never patches any public anchor when entered through
an admitted request. No freshness or successful publication is assumed. -/
theorem simulated_safe_of_valid (exposed : ManySpend.AttSampler.Wire → List Bytes) (i : Nat) (r : Request)
    (x : AspisRR.Public) (st : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (valid : sourcePublicCheck x = true) :
    SafePatches PublicShape (simPhaseCall (RP exposed) i () r x st sc cc) := by
  rw [simPhase_trace]
  intro dig
  constructor
  · exact callDraw_no_public pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) sc.simCoins dig sc.publicTape valid
  · trivial

/-- Every public read in every scheduled hybrid has the base answer, for all
origins, including later honest calls and the verifier. The source public
check is obtained from the checked-call branch, not imposed on all inputs. -/
theorem public_answers (exposed : ManySpend.AttSampler.Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) ManySpend.AttSampler.Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (mode : Nat → World)
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend.AttSampler.Wire Bytes State Unit)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (r : Request) (valid : sourcePublicCheck r.publicInput = true) :
    ∀ o q a, Entry.read o q a ∈ entries (pscheduledExecution (RP exposed) env mode () C d).journal →
      PublicDomains.publicPoints r q → a = d.oracle q := by
  have safe : ∀ secretFamily i c req ss sc cc, (RP exposed).base.allowed c req →
      SafePatches PublicShape (simPhaseCall (RP exposed) i c req
        ((RP exposed).base.publicOf secretFamily c req) ss sc cc) := by
    intro secretFamily i c req ss sc cc allowed
    cases c
    exact simulated_safe_of_valid pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed i req req.publicInput
      ss sc cc allowed.1
  have h := allowed_campaign_shared_answers (RP exposed) PublicShape safe env mode () C d
  intro o q a hm eq
  apply h.2 o q a hm
  rw [eq]
  exact ManySpend2.AspisPublication.public_shape r.publicInput valid

end Simulator
end ManySpend.AttProvider
end
#print axioms ManySpend.AttProvider.simulated_safe_of_valid
#print axioms ManySpend.AttProvider.public_answers
