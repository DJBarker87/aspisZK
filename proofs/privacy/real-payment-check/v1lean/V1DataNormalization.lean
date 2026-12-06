import V1BaselinePublic
import V1AnchorTransport
import V1DataFamily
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

theorem dataFamily_canonical (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) :
    canonicalCall (dataFamily P v data pre).s = (publicFamily P v pre).s := by
  have he := publicI52_canonical pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.index P.variant
    P.terminal P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    pre data v.publicInput v.walletLocal.history v.walletLocal.store
  have view := dataFamily_view P v hv data hav pre
  change pubView (I52 pivot P.g P.base (protocolLayout P) P.words P.tower P.ext pre P.index P.variant
    P.terminal data v.publicInput v.walletLocal.history P.domain P.queryPoint P.foldPoint
    P.earlyGuard P.traceGuard P.guard4 (fun _ _ => true) (fun _ => true)) v.walletLocal.store = v at view
  rw [view] at he
  exact he.symm

/-- Exact complete native observation equality under every hash, not merely
an equality of the source address sets or publication projections. -/
theorem dataFamily_native (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) (pc : PC50) {Pi : Type} (publish0 : Publication → Pi) (H : Hash) :
    nativeEmitX62 (withCoins50 (dataFamily P v data pre).s pc) publish0 H
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 (dataFamily P v data pre).s pc) v.walletLocal.store)) =
    nativeEmitX62 (withCoins50 (publicFamily P v pre).s pc) publish0 H
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 (publicFamily P v pre).s pc) v.walletLocal.store)) := by
  rw [← dataFamily_canonical P v hv data hav pre]
  apply Eq.symm
  apply canonicalCall_native
  exact installed_byteWitnessSafe pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.index P.variant
    P.terminal P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    pre data v.publicInput v.walletLocal.history (fun _ _ => true) (fun _ => true) (by intros; rfl)

#print axioms dataFamily_canonical
#print axioms dataFamily_native
end V1Close
end
