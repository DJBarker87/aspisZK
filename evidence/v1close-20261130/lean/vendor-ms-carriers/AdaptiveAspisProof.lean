import AdaptiveConditioned
import AdaptiveWalletTransport
import AdaptiveBaselineFacts
import AdaptiveNativeTransport
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
open PrivacyGame.Chain.Adaptive

theorem adaptiveAspisOnePaymentBaseline_proved : AdaptiveAspisOnePaymentBaseline (F := F) (E := E) (pivot := pivot) := by
  unfold AdaptiveAspisOnePaymentBaseline
  intro I instI nonemptyI a Pi instPi publish0 R Q1 Q2 sel d epsChk hyp mu nu walletKeys
  have core := AdaptiveWallet.numeric_charged
    (fun x : Space (AU a) State PC50 (callSlots a) => G0A sel (game a publish0) d x = true)
    (baselineAdaptive a publish0 sel d) (baselineAdaptive_unit a publish0 sel d)
    Q1 Q2 epsChk (epsChk_nonneg a publish0 sel d epsChk hyp) mu nu walletKeys
    (privacy_conditioned_union a publish0 sel d epsChk hyp mu nu walletKeys)
  have event : ∀ x : Space (AU a) State PC50 (callSlots a),
      (G0A sel (game a publish0) d x = true) ↔ (nativeAdaptive a publish0 sel d x.1 x.2.1 = true) := by
    intro x
    exact Iff.of_eq (congrArg (fun b => b = true) (nativeAdaptive_game a publish0 sel d x))
  rw [mass_event_congr62 _ _ _ event] at core
  exact core

#print axioms adaptiveAspisOnePaymentBaseline_proved
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
