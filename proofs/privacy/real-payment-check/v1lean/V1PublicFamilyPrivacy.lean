import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1RawPrivacy
import V1PublicObserverSimulator
import V1OriginalHypotheses
import V1TwoWitnessCore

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

def realAcceptance (P : PublicProtocol pivot F E) (v : PublicView) (pre : Columns F 10)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2) (mu : PC50 → ℚ) : ℚ :=
  mass (weightK51 (A := PublicOracleAddress P v) (B := State) (N := callSlots (publicFamily P v)) mu)
    (fun x => nativeRaw (publicFamily P v) publish0 (fun _ => pre) d x.1 x.2.1 = true)

def simAcceptanceProbability (P : PublicProtocol pivot F E) (v : PublicView)
    {Pi R : Type} (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2) (mu : PC50 → ℚ) : ℚ :=
  ∑ pc : (PublicOracleAddress P v → State) × PC50,
    (uniform pc.1 * mu pc.2) * simulatedAcceptance P v publish0 d pc

/-- Privacy for the canonical public-view family, with every original premise
retained. General unnormalized call-record transport is stated separately. -/
theorem privacy_public_family_simulated (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre : Columns F 10) (hyp : OriginalHypotheses (publicFamily P v pre))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |realAcceptance P v pre publish0 d mu - simAcceptanceProbability P v publish0 d mu| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  have core := privacy_raw_union (publicFamily P v) publish0 (fun _ => pre) d epsPole
    (fun _ => original_to_statement (publicFamily P v pre) hyp epsPole hEps) mu nu walletKeys
  have facts : witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      pre P.index P.variant P.terminal :=
    ⟨hyp.nodes_distinct_added, hyp.helper_balance_added, hyp.material_degree_added,
      hyp.material_cube_clear_added, hyp.padding_support_added, hyp.padding_total_added⟩
  simp only [rawBaseline_public P v hv pre publish0 d hyp.guard facts] at core
  exact core

/-- Both witnesses use exactly the same public oracle, wallet law, protocol
functions, and raw two-phase observer. -/
theorem privacy_public_family_two_witness (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre0 pre1 : Columns F 10)
    (h0 : OriginalHypotheses (publicFamily P v pre0)) (h1 : OriginalHypotheses (publicFamily P v pre1))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |realAcceptance P v pre0 publish0 d mu - realAcceptance P v pre1 publish0 d mu| ≤
      2 * (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190) := by
  exact two_witness_acceptance_triangle _ _ (simAcceptanceProbability P v publish0 d mu) _
    (privacy_public_family_simulated P v hv pre0 h0 publish0 d mu nu walletKeys epsPole hEps)
    (privacy_public_family_simulated P v hv pre1 h1 publish0 d mu nu walletKeys epsPole hEps)

theorem privacy_public_family_two_witness_100 (P : PublicProtocol pivot F E) (v : PublicView)
    (hv : v.variant = 2) (pre0 pre1 : Columns F 10)
    (h0 : OriginalHypotheses (publicFamily P v pre0)) (h1 : OriginalHypotheses (publicFamily P v pre1))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) (hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    |realAcceptance P v pre0 publish0 d mu - realAcceptance P v pre1 publish0 d mu| ≤
      2 * (((Q1 : ℚ) + Q2 + 1) / 2^100) := by
  exact two_witness_acceptance_100 _ _ (simAcceptanceProbability P v publish0 d mu) Q1 Q2 epsPole hPole
    (privacy_public_family_simulated P v hv pre0 h0 publish0 d mu nu walletKeys epsPole hEps)
    (privacy_public_family_simulated P v hv pre1 h1 publish0 d mu nu walletKeys epsPole hEps)

#print axioms privacy_public_family_simulated
#print axioms privacy_public_family_two_witness
#print axioms privacy_public_family_two_witness_100
end V1Close
end
