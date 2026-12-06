import V1BaselinePublic
import V1AnchorTransport
import V1DataOracle
import V1OracleReindex
import V1PublicObserverSimulator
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

attribute [local irreducible] dataOracleEquiv simLaw

theorem data_baseline_public (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (guard : sourcePublicCheck v.publicInput = true)
    (facts : witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      pre P.index P.variant P.terminal)
    (h : AU (dataFamily P v data) → State) (pc : PC50) :
    rawBaseline (dataFamily P v data) publish0 (fun _ => pre)
      (reindexObserver (dataOracleEquiv P v hv data hav) d) (h,pc) =
    simulatedAcceptance P v publish0 d (tableEquiv (dataOracleEquiv P v hv data hav) h,pc) := by
  let e := dataOracleEquiv P v hv data hav
  let a := dataFamily P v data pre
  have dets : rawDet (Pi := Pi) (dataFamily P v data) pre = fun o b => publicDet P v o (e b) := by
    funext o b
    unfold rawDet publicDet
    rw [dataOracleEquiv_value]
    rfl
  have tests (o : RawObservation Pi) :
      G4 (rawDet (dataFamily P v data) pre) (reindexObserver e d) (h,o) =
      G4 (publicDet P v) d (tableEquiv e h,o) := by
    rw [dets]
    exact reindex_g4 e (publicDet P v) d h o
  have anchor : restrictTable (dataFamily P v data) pre h (anchor57 a.s a.store) =
      tableEquiv e h (familyAnchor P v) := by
    rw [← dataOracle_anchor P v hv data hav pre]
    change h _ = h (e.symm (e _))
    rw [e.symm_apply_apply]
  have view : pubView a.s a.store = v := dataFamily_view P v hv data hav pre
  have law := baseline_public_at_anchor pivot P.g P.base P.words P.ext P.tower pre P.index P.variant
    P.terminal (fun _ _ => true) (fun _ => true) data v.publicInput v.walletLocal.history
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.terminalShape P.Code P.hfacts P.hcode
    a.store a.s (restrictTable (dataFamily P v data) pre h,pc) publish0
    (fun o => G4 (rawDet (dataFamily P v data) pre) (reindexObserver e d) (h,o) = true)
    rfl guard facts (by intros; rfl) (by intros; rfl)
  simp only [Prod.fst,Prod.snd] at law
  apply law.trans
  unfold simulatedAcceptance
  rw [view,anchor]
  congr 1
  funext o
  exact congrArg (fun b => b = true) (tests o)

#print axioms data_baseline_public
end V1Close
end
