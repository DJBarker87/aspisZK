import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1RawUnionDefs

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

/-- Replay programming on the public union oracle depends on only the raw
observation and the shared public anchor. -/
def publicDet (P : PublicProtocol pivot F E) (v : PublicView)
    {Pi : Type} (o : RawObservation Pi) (b : PublicOracleAddress P v) : Option State :=
  det62 (fun x => x = v.publicInput.pubBytes) o b.val

/-- The complete observer experiment for the public-only simulator. No selected
witness, source support encoder or private callback is supplied. -/
def simulatedAcceptance (P : PublicProtocol pivot F E) (v : PublicView)
    {Pi R : Type} (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (pc : (PublicOracleAddress P v → State) × PC50) : ℚ :=
  simLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint
    P.earlyGuard P.traceGuard P.guard4 v pc.2 (pc.1 (familyAnchor P v)) publish0
    (fun o => G4 (publicDet P v) d (pc.1,o) = true)

attribute [local irreducible] simLaw

theorem rawBaseline_public (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre : Columns F 10)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (guard : sourcePublicCheck v.publicInput = true)
    (facts : witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      pre P.index P.variant P.terminal)
    (pc : (PublicOracleAddress P v → State) × PC50) :
    rawBaseline (publicFamily P v) publish0 (fun _ => pre) d pc =
      simulatedAcceptance P v publish0 d pc := by
  let a := publicFamily P v pre
  have law := baseline_public_at_anchor pivot P.g P.base P.words P.ext P.tower pre P.index P.variant
    P.terminal (fun _ _ => true) (fun _ => true) (publicAttemptData v) v.publicInput v.walletLocal.history
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.terminalShape P.Code P.hfacts P.hcode
    a.store a.s (restrictTable (publicFamily P v) pre pc.1,pc.2) publish0
    (fun o => G4 (publicDet P v) d (pc.1,o) = true) rfl guard facts (by intros; rfl) (by intros; rfl)
  have anchor : restrictTable (publicFamily P v) pre pc.1 (anchor57 a.s a.store) =
      pc.1 (familyAnchor P v) := congrArg pc.1 (familyAnchor_shared P v pre)
  have view : pubView a.s a.store = v := publicFamily_view P v hv pre
  simp only [Prod.fst,Prod.snd] at law
  rw [view,anchor] at law
  exact law

#print axioms rawBaseline_public
end V1Close
end
