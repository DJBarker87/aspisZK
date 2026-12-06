import V1RawConditioned
import V1NativeSupported
import AdaptiveConditioned
import AdaptiveWalletTransport
import AdaptiveBaselineFacts
import AdaptiveNativeTransport
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
open PrivacyGame.Chain.Adaptive

variable {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} [Fintype Pi] (publish0 : Publication → Pi)

def nativeRaw {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2)
    (h : AU a → State) (c : PC50) : Bool :=
  let i := stmtOf sel d h
  let s := withCoins50 (a i).s c
  let H : Hash := fun b => restrictTable a i h (enc57 (a i).s (a i).store b)
  let o := nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s (a i).store))
  real (d.after o (real d.before h)) h

theorem nativeRaw_game {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2)
    (x : Space (AU a) State PC50 (callSlots a)) :
    G0A sel (game a publish0) (observeRaw a publish0 d) x = nativeRaw a publish0 sel d x.1 x.2.1 := by
  rw [nativeAdaptive_game]
  unfold nativeAdaptive nativeRaw
  simp only [observeRaw, observation_val]
  rw [encodeObs_val62 _ _ _ _ (V1Close.native_observation_supported _ _ _ _ _)]
  simp only [stmtOf]

/-- All queries of the union observer are retained. The comparator tests RAW
observations, without a witness-dependent observation encoder. -/
theorem privacy_raw_union {R : Type} {Q1 Q2 : Nat} (sel : R → I)
    (d : TwoPhase (AU a) State (RawObservation Pi) R Q1 Q2) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
        (fun x => nativeRaw a publish0 sel d x.1 x.2.1 = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * mu pc.2) * rawBaseline a publish0 sel d pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 := by
  have core := AdaptiveWallet.numeric_charged
    (fun x : Space (AU a) State PC50 (callSlots a) => G0A sel (game a publish0) (observeRaw a publish0 d) x = true)
    (rawBaseline a publish0 sel d) (rawBaseline_unit a publish0 sel d)
    Q1 Q2 epsChk (epsChk_nonneg a publish0 sel (observeRaw a publish0 d) epsChk hyp) mu nu walletKeys
    (by
      convert privacy_conditioned_raw_union a publish0 sel d epsChk hyp mu nu walletKeys using 1
      congr 2
      · exact mass_fintype_congr62 _ _ _ _
      · exact V1Close.oracleMean_enumeration _ _ _ _)
  have event : ∀ x : Space (AU a) State PC50 (callSlots a),
      (G0A sel (game a publish0) (observeRaw a publish0 d) x = true) ↔
      (nativeRaw a publish0 sel d x.1 x.2.1 = true) := by
    intro x
    exact Iff.of_eq (congrArg (fun b => b = true) (nativeRaw_game a publish0 sel d x))
  convert core using 1
  congr 2
  · trans mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
      (fun x => G0A sel (game a publish0) (observeRaw a publish0 d) x = true)
    · exact mass_event_congr62 _ _ _ (fun x => (event x).symm)
    · exact mass_fintype_congr62 _ _ _ _
  · exact V1Close.oracleMean_enumeration _ _ _ _

#print axioms nativeRaw_game
#print axioms privacy_raw_union
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
