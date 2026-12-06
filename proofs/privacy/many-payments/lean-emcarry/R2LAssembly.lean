import R2LTop

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.R2L
open PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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

open PTOP.ComposeFinal52P PTOP.ComposeFinal53
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP


open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55gP
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq


/-- Conditional assembly only: every package premise remains visible. -/
theorem privacy_from_interfaces {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (m : ModelData F E) (h2 : Package2 m) (h3 : Package3 m)
    (h4 : Package4 m) (h5 : Package5 m)
    {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 m.s m.store) State (Obs62 m.s m.store publish0) R Q1 Q2)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole)
    (sourceGame : Space ↥(AD57 m.s m.store) State PC50 28423216 → Bool)
    (transport : ExperimentRefinement m publish0 d sourceGame) :
    PrivacyBound m publish0 d epsPole sourceGame := by
  have gameEq : sourceGame = nativeG063 m.s m.store publish0 d := funext transport
  rw [gameEq]
  unfold PrivacyBound
  exact privacy_one_spend_final_eps
    m.pivot m.g m.base m.words m.ext m.tower m.pre m.index
    m.variant m.terminal m.allocateWeights m.allocateEvaluation m.data m.publicInput m.history m.domain
    m.queryPoint m.foldPoint m.earlyGuard m.traceGuard m.guard4 m.terminalShape m.Code m.hfacts
    m.hcode m.store m.s h2.instance_added publish0 h2.guard h2.w26 h2.hpre
    h2.geometry h2.chart h5.degree h5.valid h2.nodes_distinct_added h4.helper_balance_added h5.material_degree_added h4.material_cube_clear_added
    h4.padding_support_added h4.padding_total_added h5.weights_total h5.evaluation_total d m.mu m.nu h3.walletKeys_added
    epsPole hEps

/-- The generic typed-trace premise really follows from CompileReturn32 once
its exact compiler projection is bound. No other package premise is used. -/
theorem hpre_from_compile {E : Type} [Field E]
    (m : ModelData AspisV8R15.ExactTowerBase.QM31Exact E)
    (platform : I1.PlatformWord64) (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcompile : I3.CompileReturn32 payment compiled)
    (binding : CompileBinding m payment compiled) : m.hpre := by
  change m.pre ∈ PTOP.TypedSpecPivot.typedColumns m.base
  rw [binding.1]
  exact I3.hpre_join39 m.base (I3.canonicalEmbedding42 m.base) platform payment compiled hcompile

#print axioms privacy_from_interfaces
#print axioms hpre_from_compile
end PTOP.R2L
end
