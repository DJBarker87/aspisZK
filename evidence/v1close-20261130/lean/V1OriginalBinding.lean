import V1DataFamily
import V1OriginalHypotheses
import V1AllocationBinding
import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1NativeNormalize

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeReplayX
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
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation


open PTOP.AspisPrivacyCertificate62.AdaptiveAspis

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Exactly the fixed data from the original headline; no call witness is stored. -/
def protocolOf (a : AspisData pivot F E) : PublicProtocol pivot F E where
  g := a.g
  base := a.base
  words := a.words
  ext := a.ext
  tower := a.tower
  index := a.index
  variant := a.variant
  terminal := a.terminal
  domain := a.domain
  queryPoint := a.queryPoint
  foldPoint := a.foldPoint
  earlyGuard := a.earlyGuard
  traceGuard := a.traceGuard
  guard4 := a.guard4
  terminalShape := a.terminalShape
  Code := a.Code
  hfacts := a.hfacts
  hcode := a.hcode

theorem original_reconstruct (a : AspisData pivot F E) (h : OriginalHypotheses a) :
    a = dataFamily (protocolOf a) (pubView a.s a.store) a.data a.pre := by
  have hw := total_weights_fixed a.allocateWeights h.weights_total
  have he := total_evaluation_fixed a.allocateEvaluation h.evaluation_total
  have hs := h.instance_added
  cases a
  dsimp only at hw he hs
  subst_vars
  rw [hs]
  rfl

theorem original_view_variant (a : AspisData pivot F E) (h : OriginalHypotheses a) :
    (pubView a.s a.store).variant = 2 := by
  rw [h.instance_added]
  rfl

theorem original_view_available (a : AspisData pivot F E) (h : OriginalHypotheses a) (k : Nat) :
    (a.data k).available = (pubView a.s a.store).walletLocal.available k := by
  rw [h.instance_added]
  rfl

theorem original_binding (P : PublicProtocol pivot F E) (v : PublicView)
    (a : AspisData pivot F E) (h : OriginalHypotheses a)
    (hp : protocolOf a = P) (hv : pubView a.s a.store = v) :
    a = dataFamily P v a.data a.pre := by
  have eq := original_reconstruct a h
  rw [hp,hv] at eq
  exact eq

#print axioms original_reconstruct
#print axioms original_view_variant
#print axioms original_view_available
#print axioms original_binding
end V1Close
end
