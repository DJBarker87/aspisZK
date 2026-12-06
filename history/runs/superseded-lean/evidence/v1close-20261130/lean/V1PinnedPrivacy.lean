import V1PinnedPayment
import V1PrivacyHeadlines
import V1FullPublicSupport
import SatEpsBound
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

abbrev view := pubView record.s record.store
abbrev fullPublish := publicFullPublish protocol view

theorem record_protocol : protocolOf record = protocol := rfl

/-- The actual pinned payment, full publication and replay, public-only
simulator, and unchanged one-payment bound. Only the three published platform
premises remain; every original arithmetic premise is discharged. -/
def real_payment_full_simulated (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress protocol view) State
      (RawObservation (PublicFullPublication protocol view)) R Q1 Q2) :=
  privacy_one_spend_simulated protocol view record (original_hypotheses platform std trailing)
    record_protocol rfl fullPublish d walletMu walletNu
    (privacy_one_spend_inhabited platform std trailing).1.1.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 0 le_rfl

def real_payment_privacy_100 (platform : I1.PlatformWord64)
    (std : I2.StdRangeInclusiveContains) (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress protocol view) State
      (RawObservation (PublicFullPublication protocol view)) R Q1 Q2) :=
  le_trans (real_payment_full_simulated platform std trailing d)
    (privacy_one_spend_eps_100 Q1 Q2 0 (by norm_num))

#print axioms record_protocol
#print axioms real_payment_full_simulated
#print axioms real_payment_privacy_100
end PinnedPayment
end V1Close
end
