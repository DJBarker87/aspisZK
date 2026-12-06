import V1PublicProtocol
import SatCloseFinal
import V1OriginalHypotheses
import V1BaselinePublic
import V1AnchorTransport
import AdaptiveAspisCarriersBase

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

namespace PinnedPayment
open PTOP.Satisfier PTOP.Satisfier.Payment
attribute [local irreducible] Payment.call Payment.pre Payment.semanticPublic Native.g

def protocol : PublicProtocol Native.pivot PTOP.Satisfier.F PTOP.Satisfier.E where
  g := Native.g
  base := base
  words := words
  ext := ext
  tower := tower
  index := 0
  variant := .privateTransfer
  terminal := terminal
  domain := Native.domain
  queryPoint := Native.queryPoint
  foldPoint := Native.foldPoint
  earlyGuard := earlyGuard
  traceGuard := traceGuard
  guard4 := guard4
  terminalShape := Native.terminal_shape
  Code := Native.code
  hfacts := Native.family
  hcode := Native.code_card

def record : AspisData Native.pivot PTOP.Satisfier.F PTOP.Satisfier.E where
  g := Native.g
  base := base
  words := words
  ext := ext
  tower := tower
  pre := pre
  index := 0
  variant := .privateTransfer
  terminal := terminal
  allocateWeights := allocateWeights
  allocateEvaluation := allocateEvaluation
  data := data
  publicInput := publicInput
  history := initialHistory
  domain := Native.domain
  queryPoint := Native.queryPoint
  foldPoint := Native.foldPoint
  earlyGuard := earlyGuard
  traceGuard := traceGuard
  guard4 := guard4
  terminalShape := Native.terminal_shape
  Code := Native.code
  hfacts := Native.family
  hcode := Native.code_card
  store := initialStore
  s := call

theorem original_hypotheses (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov) : OriginalHypotheses record := by
  have H := privacy_one_spend_inhabited platform std trailing
  exact {
    instance_added := H.1.1.1.2
    guard := H.1.1.1.1.2.2.2.1
    w26 := H.1.1.1.1.2.2.2.2.1
    hpre := H.1.1.1.1.2.2.2.2.2.1
    geometry := H.1.1.1.1.2.2.2.2.2.2.1
    chart := H.1.1.1.1.2.2.2.2.2.2.2.1
    degree := H.1.1.2.1
    valid := H.2.1
    nodes_distinct_added := H.1.1.1.1.2.2.2.2.2.2.2.2.1
    helper_balance_added := H.1.2
    material_degree_added := H.1.1.2.2
    material_cube_clear_added := H.2.2
    padding_support_added := H.1.1.1.1.2.2.2.2.2.2.2.2.2.1
    padding_total_added := H.1.1.1.1.2.2.2.2.2.2.2.2.2.2.1
    weights_total := H.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.1
    evaluation_total := H.1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 }

#print axioms original_hypotheses
end PinnedPayment
end V1Close
end
