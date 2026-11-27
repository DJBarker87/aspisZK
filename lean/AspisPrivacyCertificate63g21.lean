import AspisPrivacyCertificate63g20
import AspisPrivacyCertificate62v6
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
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
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


open AspisV8R19.OracleProgramOps
open PTOP.ComposeMemo29P PTOP.AspisPrivacyCertificate57cP
open PrivacyGame PrivacyGame.Chain
open scoped BigOperators
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
attribute [local irreducible] Finset.univ Finset.sum Fintype.card
attribute [-instance] Subtype.instDecidableEq
/-- Exact native real-side observer experiment, with the established finite output encoding. -/
def nativeG063 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (x : Space ↥(AD57 s0 store) State PC50 28427056) : Bool :=
  let s := withCoins50 s0 x.2.1
  let H : Hash := fun b => x.1 (enc57 s0 store b)
  real (d.after (encodeObs62 s0 store publish0
    (nativeEmitX62 s publish0 H (eval (nativeLabelHash36s H) (guarded33 s store))))
    (real d.before x.1)) x.1

/-- Full weighted real native experiment identity, valid for every coin weight. -/
theorem native_mass63 {C D Pi R : Type} {Q1 Q2 : Nat}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (fun x => G0 (gameFinite62 s0 store publish0) d x = true) =
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (fun x => nativeG063 s0 store publish0 d x = true) := by
  apply mass_event_congr62
  intro x
  rw [native_g0_63]
  rfl

section Conclusions
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : Publication → Pi0)

/-- Native real-side bound with the exact unchanged baseline and charges. Definition only. -/
@[irreducible] def NativePrivacyConclusion63 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) : Prop :=
  |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (fun x => nativeG063 s0 store publish0 d x = true) -
    ∑ pc : (↥(AD57 s0 store) → State) × PC50,
      ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
    ((Q1 : ℚ) * ((28427056 : ℚ) + NK.card) / (2 : ℚ)^256 + (Q1 : ℚ) * NR.card / (2 : ℚ)^h) +
    (156044361 : ℚ) * ((Q2 : ℚ) + 1256) * ((28427312 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h) +
    8 * (((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk) +
    (404048742200040 : ℚ) / (2 : ℚ)^256


/-- Native real-side bound with the exact unchanged baseline and charges. Definition only. -/
@[irreducible] def NativePrivacyConclusionDistinct63 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (Dc : PC50 → Prop) (delta : ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) : Prop :=
  |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) (condLaw55 mu Dc))
      (fun x => nativeG063 s0 store publish0 d x = true) -
    ∑ pc : (↥(AD57 s0 store) → State) × PC50,
      ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
    ((Q1 : ℚ) * ((28427056 : ℚ) + NK.card) / (2 : ℚ)^256 + (Q1 : ℚ) * NR.card / (2 : ℚ)^h) / delta +
    ((156044361 : ℚ) * ((Q2 : ℚ) + 1256) * ((28427312 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h)) / delta +
    8 * (((4096 * PTOP.ComposeStop45P.fibre45 : Nat) : ℚ) / (256^32 : Nat) + epsChk) +
    (404048742200040 : ℚ) / (2 : ℚ)^256

/-- Native real-side transport of the existing full conclusion. ADDED `conclusion_added` is a local transport input. -/
theorem native_conclusion63 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : PrivacyConclusion62 s0 store publish0 d mu h k NK NR epsChk baseline) :
    NativePrivacyConclusion63 s0 store publish0 d mu h k NK NR epsChk baseline := by
  unfold PrivacyConclusion62 at conclusion_added
  unfold NativePrivacyConclusion63
  rw [← native_mass63]
  exact conclusion_added

/-- Distinct-law native real-side transport. The exact conditioning mass and baseline are retained. -/
theorem native_conclusion_distinct63 {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (Dc : PC50 → Prop) (delta : ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : PrivacyConclusionDistinct62 s0 store publish0 d mu Dc delta h k NK NR epsChk baseline) :
    NativePrivacyConclusionDistinct63 s0 store publish0 d mu Dc delta h k NK NR epsChk baseline := by
  unfold PrivacyConclusionDistinct62 at conclusion_added
  unfold NativePrivacyConclusionDistinct63
  rw [← native_mass63]
  exact conclusion_added

end Conclusions
#print axioms native_mass63
#print axioms native_conclusion63
#print axioms native_conclusion_distinct63
end PTOP.AspisPrivacyCertificate62
end
