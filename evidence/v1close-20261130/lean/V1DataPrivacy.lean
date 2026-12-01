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

local instance (b : Bool) : Decidable (b = true) := Classical.propDecidable _

/-- The actual unnormalized native call, with all observer queries on the
public oracle. The equivalence preserves literal address bytes. -/
def dataNativePublic (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (H : PublicOracleAddress P v → State) (pc : PC50) : Bool :=
  let e := dataOracleEquiv P v hv data hav
  nativeRaw (dataFamily P v data) publish0 (fun _ => pre) (reindexObserver e d) (H ∘ e) pc

def dataRealAcceptance (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2) (mu : PC50 → ℚ) : ℚ :=
  oracleMean (inferInstance : Fintype (PublicOracleAddress P v → State)) mu
    (fun pc => if dataNativePublic P v hv data hav pre publish0 d pc.1 pc.2 = true then 1 else 0)

/-- No additional arithmetic, coverage, Hit, guard-pass, or baseline-public
premise: original hypotheses apply to the original, unnormalized call. -/
theorem privacy_data_simulated (P : PublicProtocol pivot F E) (v : PublicView) (hv : v.variant = 2)
    (data : Nat → AttemptData) (hav : ∀ k, (data k).available = v.walletLocal.available k)
    (pre : Columns F 10) (hyp : OriginalHypotheses (dataFamily P v data pre))
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
    |dataRealAcceptance P v hv data hav pre publish0 d mu - simAcceptanceProbability P v publish0 d mu| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
  let a := dataFamily P v data
  let e := dataOracleEquiv P v hv data hav
  let d' := reindexObserver e d
  have core := privacy_raw_union a publish0 (fun _ => pre) d' epsPole
    (fun _ => original_to_statement (a pre) hyp epsPole hEps) mu nu walletKeys
  have facts : witnessValidClear_added pivot P.g P.base (protocolLayout P) P.words P.tower
      pre P.index P.variant P.terminal :=
    ⟨hyp.nodes_distinct_added, hyp.helper_balance_added, hyp.material_degree_added,
      hyp.material_cube_clear_added, hyp.padding_support_added, hyp.padding_total_added⟩
  have baseEq (hc : (AU a → State) × PC50) : rawBaseline a publish0 (fun _ => pre) d' hc =
      simulatedAcceptance P v publish0 d (tableEquiv e hc.1,hc.2) :=
    data_baseline_public P v hv data hav pre publish0 d hyp.guard facts hc.1 hc.2
  simp only [baseEq] at core
  have core' :
      |oracleMean (inferInstance : Fintype (AU a → State)) mu
        (fun hc => if nativeRaw a publish0 (fun _ => pre) d' hc.1 hc.2 = true then 1 else 0) -
        oracleMean (inferInstance : Fintype (AU a → State)) mu
          (fun hc => simulatedAcceptance P v publish0 d (tableEquiv e hc.1,hc.2))| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190 := by
    convert core using 1
    congr 2
    · exact (oracleMean_enumeration _ _ _ _).trans ((mass_without_tape (A := AU a) (B := State) mu (callSlots a)
        (fun hc => nativeRaw a publish0 (fun _ => pre) d' hc.1 hc.2 = true)).symm.trans
        (mass_fintype_congr62 _ _ _ _))
  clear core
  have core := core'
  clear core'
  have realEq :
      oracleMean (inferInstance : Fintype (AU a → State)) mu
        (fun hc => if nativeRaw a publish0 (fun _ => pre) d' hc.1 hc.2 = true then 1 else 0) =
      dataRealAcceptance P v hv data hav pre publish0 d mu := by
    unfold dataRealAcceptance
    have law := oracleMean_equiv (tableEquiv (B:=State) e) mu
      (fun hc => if dataNativePublic P v hv data hav pre publish0 d hc.1 hc.2 = true then 1 else 0)
    convert law using 1
    congr 1
    funext hc
    have hh : (tableEquiv e hc.1) ∘ e = hc.1 := by
      funext b
      simp only [tableEquiv,Equiv.coe_fn_mk,Function.comp_apply,e.symm_apply_apply]
    change (if nativeRaw a publish0 (fun _ => pre) d' hc.1 hc.2 = true then 1 else 0) =
      (if nativeRaw a publish0 (fun _ => pre) d' ((tableEquiv e hc.1) ∘ e) hc.2 = true then 1 else 0)
    rw [hh]
  have simEq := oracleMean_equiv (tableEquiv (B:=State) e) mu (simulatedAcceptance P v publish0 d)
  change oracleMean _ mu (fun hc => simulatedAcceptance P v publish0 d (tableEquiv e hc.1,hc.2)) =
    simAcceptanceProbability P v publish0 d mu at simEq
  rw [realEq] at core
  change |dataRealAcceptance P v hv data hav pre publish0 d mu -
    oracleMean _ mu (fun hc => simulatedAcceptance P v publish0 d (tableEquiv e hc.1,hc.2))| ≤ _ at core
  rw [simEq] at core
  exact core

#print axioms privacy_data_simulated
end V1Close
end
