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

/-- All functions are fixed once for the protocol, before either witness is chosen. -/
structure PublicProtocol (pivot : Fin 10 → Bool) (F E : Type) [Field F] [Field E] where
  g : Public F E (SemanticChallenges22 F) 10 64 22
  base : Subfield F
  words : CanonicalWords18 base
  ext : E5 ≃ₑ E
  tower : TowerBasis base
  index : Nat
  variant : R0P.Variant
  terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F
  domain : Nat → F × F
  queryPoint : Nat → F × F
  foldPoint : Nat → E × E
  earlyGuard : List Q4 → Bool
  traceGuard : PublicChallenges7 → Bool
  guard4 : PublicChallenges7 → Bool
  terminalShape : TraceReadsP.TerminalShape pivot g
  Code : Finset (Fin 10 → Bool)
  hfacts : FamilyInactiveFacts pivot g.inactive Code
  hcode : Code.card = 810

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

def protocolLayout (P : PublicProtocol pivot F E) :=
  layout25 pivot P.g P.terminalShape.toSelectedShape.toPublicShape P.hfacts.pv_notin
    (countShape_of_family pivot P.g P.hfacts P.hcode)

def publicFamily (P : PublicProtocol pivot F E) (v : PublicView) (pre : Columns F 10) :
    AspisData pivot F E where
  g := P.g
  base := P.base
  words := P.words
  ext := P.ext
  tower := P.tower
  pre := pre
  index := P.index
  variant := P.variant
  terminal := P.terminal
  allocateWeights := fun _ _ => true
  allocateEvaluation := fun _ => true
  data := publicAttemptData v
  publicInput := v.publicInput
  history := v.walletLocal.history
  domain := P.domain
  queryPoint := P.queryPoint
  foldPoint := P.foldPoint
  earlyGuard := P.earlyGuard
  traceGuard := P.traceGuard
  guard4 := P.guard4
  terminalShape := P.terminalShape
  Code := P.Code
  hfacts := P.hfacts
  hcode := P.hcode
  store := v.walletLocal.store
  s := publicI52 pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.index P.variant P.terminal
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pre

/-- The union ranges over ALL field-column arrays; only P and v determine it. -/
abbrev PublicOracleAddress (P : PublicProtocol pivot F E) (v : PublicView) := AU (publicFamily P v)

theorem publicFamily_view (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (pre : Columns F 10) : pubView (publicFamily P v pre).s (publicFamily P v pre).store = v := by
  cases v with
  | mk pub variant wallet =>
    cases wallet
    dsimp only at hv
    subst variant
    rfl

def familyAnchor (P : PublicProtocol pivot F E) (v : PublicView) : PublicOracleAddress P v :=
  AdaptiveAspis.addressIn (publicFamily P v) 0
    (anchor57 (publicFamily P v 0).s (publicFamily P v 0).store)

theorem familyAnchor_value (P : PublicProtocol pivot F E) (v : PublicView) :
    (familyAnchor P v).val = v.publicInput.pubBytes := rfl

theorem familyAnchor_shared (P : PublicProtocol pivot F E) (v : PublicView) (pre : Columns F 10) :
    AdaptiveAspis.addressIn (publicFamily P v) pre
      (anchor57 (publicFamily P v pre).s (publicFamily P v pre).store) = familyAnchor P v := by
  apply Subtype.ext
  rw [AdaptiveAspis.address_val, familyAnchor_value]
  rfl

#print axioms publicFamily_view
#print axioms familyAnchor_value
#print axioms familyAnchor_shared
end V1Close
end
