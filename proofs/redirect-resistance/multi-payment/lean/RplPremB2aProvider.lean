import RplPremB2aExposure
import RplPremB2aFindings
import RplPremB2aHeadFrames
import RplPremB2aCodec

noncomputable section
open Classical
namespace ManySpend.RplPrem.B2a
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
open PTOP.AspisPrivacyCertificate62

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
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl

theorem hB2aCover (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (law : Law (Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit) :
    FixedShownTargetCover (RP exposed) env () law C (clsL TranscriptShape BindingShape)
      (fun _ => allStateTargets) ∧
    ∀ d ∈ law.weights.map Prod.fst, allStateTargets.length ≤ 256^32 :=
  fixed_allStateTargets (RP exposed) env () law C (clsL TranscriptShape BindingShape)

/-- Exact requested predicate under the displayed native exposure binding. -/
theorem hExposedFrames40 (exposed : Wire → List Bytes)
    (h : ExposureFromTranscript exposed) :
    ExposedFrames40 (RP exposed) (clsL TranscriptShape BindingShape) := by
  intro pub q hq hc
  exact exposed_frame40_of_transcript exposed h pub q hq

/-- A concrete new configuration, not a claim that the old arbitrary callback
was this function. No provider or publication bytes are modified. -/
theorem hExposedFrames40_decoder (decode : TranscriptDecoder) :
    ExposedFrames40 (RP (transcriptExposure decode)) (clsL TranscriptShape BindingShape) :=
  hExposedFrames40 pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges _
    (transcriptExposure_conforms decode)

/-- Counterexample specialized to RP_L itself, with its original free callback. -/
theorem hExposedFrames40_not_universal (wire : Wire) :
    ¬ ExposedFrames40 (RP (fun _ => [outside40])) (clsL TranscriptShape BindingShape) := by
  intro h
  exact outside40_not_frame wire.statement
    (h wire outside40 (by change outside40 ∈ [outside40]; simp) outside40_classified)

/-- Reuse unchanged passing receipts: no new classification assumption. -/
theorem hClassifiedB2a (exposed : Wire → List Bytes) :
    ProviderClassified (clsL TranscriptShape BindingShape) (RP exposed) :=
  ManySpend.RplPrem.hClassified pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

theorem hPatchCapB2a (exposed : Wire → List Bytes) : ProviderPatchCap (RP exposed) 120 :=
  ManySpend.RplPrem.hPatchCap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

end Simulator
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.hB2aCover
#print axioms ManySpend.RplPrem.B2a.hExposedFrames40
#print axioms ManySpend.RplPrem.B2a.hExposedFrames40_decoder
#print axioms ManySpend.RplPrem.B2a.hExposedFrames40_not_universal
#print axioms ManySpend.RplPrem.B2a.hClassifiedB2a
#print axioms ManySpend.RplPrem.B2a.hPatchCapB2a
