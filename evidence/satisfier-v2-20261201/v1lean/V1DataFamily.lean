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

/-- Arbitrary byte witnesses and preinstalled coins remain on the REAL side.
The enclosing protocol and public view are shared by all pre-column arrays. -/
def dataFamily (P : PublicProtocol pivot F E) (v : PublicView)
    (data : Nat → AttemptData) (pre : Columns F 10) : AspisData pivot F E :=
  { publicFamily P v pre with
    data := data
    s := I52 pivot P.g P.base (protocolLayout P) P.words P.tower P.ext pre P.index P.variant P.terminal
      data v.publicInput v.walletLocal.history P.domain P.queryPoint P.foldPoint
      P.earlyGuard P.traceGuard P.guard4 (fun _ _ => true) (fun _ => true) }

theorem dataFamily_view (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) : pubView (dataFamily P v data pre).s (dataFamily P v data pre).store = v := by
  cases v with
  | mk pub variant wallet =>
    cases wallet with
    | mk available store history =>
      dsimp only at hv hav
      subst variant
      change PublicView.mk pub 2 ⟨(fun k => (data k).available),store,history⟩ =
        PublicView.mk pub 2 ⟨available,store,history⟩
      congr 2
      funext k
      exact hav k

theorem dataFamily_addresses (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) :
    AD57 (dataFamily P v data pre).s (dataFamily P v data pre).store =
      AD57 (publicFamily P v pre).s (publicFamily P v pre).store := by
  have he := publicI52_addresses pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.index P.variant
    P.terminal P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
    pre data v.publicInput v.walletLocal.history v.walletLocal.store
  have view := dataFamily_view P v hv data hav pre
  change pubView (I52 pivot P.g P.base (protocolLayout P) P.words P.tower P.ext pre P.index P.variant
    P.terminal data v.publicInput v.walletLocal.history P.domain P.queryPoint P.foldPoint
    P.earlyGuard P.traceGuard P.guard4 (fun _ _ => true) (fun _ => true)) v.walletLocal.store = v at view
  rw [view] at he
  exact he.symm

theorem dataFamily_union (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k) :
    AdaptiveAspis.addressUnion (dataFamily P v data) = AdaptiveAspis.addressUnion (publicFamily P v) := by
  unfold AdaptiveAspis.addressUnion
  congr 1
  funext pre
  exact dataFamily_addresses P v hv data hav pre

#print axioms dataFamily_view
#print axioms dataFamily_addresses
#print axioms dataFamily_union
end V1Close
end
