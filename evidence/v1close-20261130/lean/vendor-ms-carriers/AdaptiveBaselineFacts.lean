import AdaptiveAspisStatement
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


open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62


variable {R : Type} {Q1 Q2 : Nat} (sel : R → I)
variable (d : TwoPhase (AU a) State (OU a publish0) R Q1 Q2)

theorem baselineAdaptive_unit (pc : (AU a → State) × PC50) :
    0 ≤ baselineAdaptive a publish0 sel d pc ∧ baselineAdaptive a publish0 sel d pc ≤ 1 := by
  let i := PrivacyGame.Chain.Adaptive.stmtOf sel d pc.1
  let t := a i
  exact baselineInput_unit69 pivot t.g t.base t.words t.ext t.tower t.pre t.index t.variant t.terminal
    t.allocateWeights t.allocateEvaluation t.data t.publicInput t.history t.domain t.queryPoint
    t.foldPoint t.earlyGuard t.traceGuard t.guard4 t.terminalShape t.Code t.hfacts t.hcode
    t.store t.s (restrictTable a i pc.1, pc.2) publish0
    (fun o => PrivacyGame.Chain.Adaptive.G4A (det a publish0) sel d
      (pc.1, observationIn a publish0 i (encodeObs62 t.s t.store publish0 o)) = true)

theorem epsChk_nonneg (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (PrivacyGame.Chain.Adaptive.stmtOf sel d h)) epsChk) :
    0 ≤ epsChk := by
  have hc := (hyp (fun _ => zero)).hChk ((fun _ => zero),(fun _ => zero)) 0
  exact checked_error_nonnegative69 _ epsChk hc

#print axioms baselineAdaptive_unit
#print axioms epsChk_nonneg
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
