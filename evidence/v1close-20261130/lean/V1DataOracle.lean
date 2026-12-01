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

def dataOracleEquiv (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k) :
    AU (dataFamily P v data) ≃ₑ PublicOracleAddress P v where
  toFun b := ⟨b.val, by
    have hb := b.property
    rw [dataFamily_union P v hv data hav] at hb
    exact hb⟩
  invFun b := ⟨b.val, by
    have hb := b.property
    rw [← dataFamily_union P v hv data hav] at hb
    exact hb⟩
  left_inv b := by apply Subtype.ext; rfl
  right_inv b := by apply Subtype.ext; rfl

#check dataOracleEquiv
theorem dataOracleEquiv_value (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (b : AU (dataFamily P v data)) : (dataOracleEquiv P v hv data hav b).val = b.val := rfl

theorem dataOracleEquiv_symm_value (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (b : PublicOracleAddress P v) : ((dataOracleEquiv P v hv data hav).symm b).val = b.val := rfl

attribute [local irreducible] dataOracleEquiv

theorem dataOracle_anchor (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) :
    dataOracleEquiv P v hv data hav (AdaptiveAspis.addressIn (dataFamily P v data) pre
      (anchor57 (dataFamily P v data pre).s (dataFamily P v data pre).store)) = familyAnchor P v := by
  apply Subtype.ext
  rw [dataOracleEquiv_value, AdaptiveAspis.address_val, familyAnchor_value]
  rfl

#print axioms dataOracleEquiv_value
#print axioms dataOracleEquiv_symm_value
#print axioms dataOracle_anchor
end V1Close
end
