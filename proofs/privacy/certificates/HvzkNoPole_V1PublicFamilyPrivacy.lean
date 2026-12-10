import V1PublicFamilyPrivacy
import HvzkNoPole46
import HvzkNoPoleWr
import HvzkNoPole_62w23
import HvzkNoPole_62x1
import HvzkNoPole_62v5
import HvzkNoPole_62v6
import HvzkNoPole_62w22
import HvzkNoPole_62w24
import HvzkNoPole_63_65i
import HvzkNoPole_63_65o
import HvzkNoPole_63_65q
import HvzkNoPole_63g21
import HvzkNoPole_63_65r
import HvzkNoPole_63n
import HvzkNoPole_63n1
import HvzkNoPole_63w
import HvzkNoPole_63w1
import HvzkNoPole_63w2
import HvzkNoPole_63w3
import HvzkNoPole_63_67v
import HvzkNoPole_63_69aa
import HvzkNoPole_63_69ae
import HvzkNoPole_63_69e
import HvzkNoPole_63_69f
import HvzkNoPole_63_69af
import HvzkNoPole_63_69mb
import HvzkNoPole_63_69x
import HvzkNoPole_63_69mc
import HvzkNoPole_OneSpendFinal
import HvzkNoPole_V1RawApprox
import HvzkNoPole_AdaptiveBaselineFacts
import HvzkNoPole_UnionApprox
import HvzkNoPole_AdaptiveNumeric
import HvzkNoPole_AdaptiveConditioned
import HvzkNoPole_AdaptiveWalletTransport
import HvzkNoPole_V1RawUnion
import HvzkNoPole_V1RawConditioned
import HvzkNoPole_V1RawPrivacy
import HvzkNoPole_SatEpsBound
import HvzkNoPole_V1TwoWitnessCore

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

open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP





/-- Privacy for the canonical public-view family, with every original premise
retained. General unnormalized call-record transport is stated separately. -/
theorem privacy_public_family_simulated_np (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre : Columns F 10) (hyp : OriginalHypotheses (publicFamily P v pre))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |realAcceptance P v pre publish0 d mu - simAcceptanceProbability P v publish0 d mu| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  have core := privacy_raw_union_np (publicFamily P v) publish0 (fun _ => pre) d epsPole
    (fun _ => original_to_statement (publicFamily P v pre) hyp epsPole hEps) mu nu walletKeys
  have facts : witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      pre P.index P.variant P.terminal :=
    ⟨hyp.nodes_distinct_added, hyp.helper_balance_added, hyp.material_degree_added,
      hyp.material_cube_clear_added, hyp.padding_support_added, hyp.padding_total_added⟩
  simp only [rawBaseline_public P v hv pre publish0 d hyp.guard facts] at core
  exact core

/-- Both witnesses use exactly the same public oracle, wallet law, protocol
functions, and raw two-phase observer. -/
theorem privacy_public_family_two_witness_np (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre0 pre1 : Columns F 10)
    (h0 : OriginalHypotheses (publicFamily P v pre0)) (h1 : OriginalHypotheses (publicFamily P v pre1))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |realAcceptance P v pre0 publish0 d mu - realAcceptance P v pre1 publish0 d mu| ≤
      2 * (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190) := by
  exact two_witness_acceptance_triangle _ _ (simAcceptanceProbability P v publish0 d mu) _
    (privacy_public_family_simulated_np P v hv pre0 h0 publish0 d mu nu walletKeys epsPole hEps)
    (privacy_public_family_simulated_np P v hv pre1 h1 publish0 d mu nu walletKeys epsPole hEps)

theorem privacy_public_family_two_witness_100_np (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre0 pre1 : Columns F 10)
    (h0 : OriginalHypotheses (publicFamily P v pre0)) (h1 : OriginalHypotheses (publicFamily P v pre1))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) (hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    |realAcceptance P v pre0 publish0 d mu - realAcceptance P v pre1 publish0 d mu| ≤
      2 * (((Q1 : ℚ) + Q2 + 1) / 2^100) := by
  exact two_witness_acceptance_100_np _ _ (simAcceptanceProbability P v publish0 d mu) Q1 Q2 epsPole hPole
    (privacy_public_family_simulated_np P v hv pre0 h0 publish0 d mu nu walletKeys epsPole hEps)
    (privacy_public_family_simulated_np P v hv pre1 h1 publish0 d mu nu walletKeys epsPole hEps)

#print axioms privacy_public_family_simulated_np
#print axioms privacy_public_family_two_witness_np
#print axioms privacy_public_family_two_witness_100_np
end V1Close
end
