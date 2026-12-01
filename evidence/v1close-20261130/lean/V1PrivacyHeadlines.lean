import V1DataPrivacy
import V1OriginalBinding
import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1RawPrivacy
import V1DataSimulator
import V1PublicFamilyPrivacy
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

def originalRealAcceptance (P : PublicProtocol pivot F E) (v : PublicView)
    (a : AspisData pivot F E) (hyp : OriginalHypotheses a) (hv : pubView a.s a.store = v)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2) (mu : PC50 → ℚ) : ℚ :=
  dataRealAcceptance P v (hv ▸ original_view_variant a hyp) a.data
    (fun k => hv ▸ original_view_available a hyp k) a.pre publish0 d mu

/-- Original call records and all original hypotheses; the public protocol is
fixed by hp. The reconstruction theorem identifies the real call exactly. -/
theorem privacy_one_spend_simulated (P : PublicProtocol pivot F E) (v : PublicView)
    (a : AspisData pivot F E) (hyp : OriginalHypotheses a)
    (hp : protocolOf a = P) (hv : pubView a.s a.store = v)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |originalRealAcceptance P v a hyp hv publish0 d mu - simAcceptanceProbability P v publish0 d mu| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  have hyp' : OriginalHypotheses (dataFamily P v a.data a.pre) :=
    Eq.mp (congrArg OriginalHypotheses (original_binding P v a hyp hp hv)) hyp
  exact privacy_data_simulated P v (hv ▸ original_view_variant a hyp) a.data
    (fun k => hv ▸ original_view_available a hyp k) a.pre hyp' publish0 d mu nu walletKeys epsPole hEps

/-- Two arbitrary original records with the same public view, one fixed
protocol, one wallet law, and an arbitrary common-oracle two-phase observer. -/
theorem privacy_one_spend_two_witness (P : PublicProtocol pivot F E)
    (a0 a1 : AspisData pivot F E) (h0 : OriginalHypotheses a0) (h1 : OriginalHypotheses a1)
    (hp0 : protocolOf a0 = P) (hp1 : protocolOf a1 = P)
    (hv : pubView a0.s a0.store = pubView a1.s a1.store)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P (pubView a0.s a0.store)) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |originalRealAcceptance P (pubView a0.s a0.store) a0 h0 rfl publish0 d mu -
      originalRealAcceptance P (pubView a0.s a0.store) a1 h1 hv.symm publish0 d mu| ≤
      2 * (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190) := by
  exact two_witness_acceptance_triangle _ _ (simAcceptanceProbability P (pubView a0.s a0.store) publish0 d mu) _
    (privacy_one_spend_simulated P _ a0 h0 hp0 rfl publish0 d mu nu walletKeys epsPole hEps)
    (privacy_one_spend_simulated P _ a1 h1 hp1 hv.symm publish0 d mu nu walletKeys epsPole hEps)

theorem privacy_one_spend_two_witness_100 (P : PublicProtocol pivot F E)
    (a0 a1 : AspisData pivot F E) (h0 : OriginalHypotheses a0) (h1 : OriginalHypotheses a1)
    (hp0 : protocolOf a0 = P) (hp1 : protocolOf a1 = P)
    (hv : pubView a0.s a0.store = pubView a1.s a1.store)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P (pubView a0.s a0.store)) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) (hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    |originalRealAcceptance P (pubView a0.s a0.store) a0 h0 rfl publish0 d mu -
      originalRealAcceptance P (pubView a0.s a0.store) a1 h1 hv.symm publish0 d mu| ≤
      2 * (((Q1 : ℚ) + Q2 + 1) / 2^100) := by
  exact two_witness_acceptance_100 _ _ (simAcceptanceProbability P (pubView a0.s a0.store) publish0 d mu) Q1 Q2 epsPole hPole
    (privacy_one_spend_simulated P _ a0 h0 hp0 rfl publish0 d mu nu walletKeys epsPole hEps)
    (privacy_one_spend_simulated P _ a1 h1 hp1 hv.symm publish0 d mu nu walletKeys epsPole hEps)

#print axioms privacy_one_spend_simulated
#print axioms privacy_one_spend_two_witness
#print axioms privacy_one_spend_two_witness_100
end V1Close
end
