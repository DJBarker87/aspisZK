import AspisPrivacyCertificate63g21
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




section Conclusions
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store) (publish0 : Publication → Pi0)

/-- Native real-side bound with the exact unchanged baseline and charges. Definition only. -/
@[irreducible] def NativePrivacyConclusion63_np {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) : Prop :=
  |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun x => nativeG063 s0 store publish0 d x = true) -
    ∑ pc : (↥(AD57 s0 store) → State) × PC50,
      ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
    ((Q1 : ℚ) * ((28423216 : ℚ) + NK.card) / (2 : ℚ)^256 + (Q1 : ℚ) * NR.card / (2 : ℚ)^h) +
    (156044361 : ℚ) * ((Q2 : ℚ) + 1256) * ((28423472 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h) +
    8 * epsChk +
    (403939589679720 : ℚ) / (2 : ℚ)^256


/-- Native real-side bound with the exact unchanged baseline and charges. Definition only. -/
@[irreducible] def NativePrivacyConclusionDistinct63_np {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (Dc : PC50 → Prop) (delta : ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ) : Prop :=
  |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) (condLaw55 mu Dc))
      (fun x => nativeG063 s0 store publish0 d x = true) -
    ∑ pc : (↥(AD57 s0 store) → State) × PC50,
      ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
    ((Q1 : ℚ) * ((28423216 : ℚ) + NK.card) / (2 : ℚ)^256 + (Q1 : ℚ) * NR.card / (2 : ℚ)^h) / delta +
    ((156044361 : ℚ) * ((Q2 : ℚ) + 1256) * ((28423472 : ℚ) / (2 : ℚ)^256 + (k : ℚ) / (2 : ℚ)^h)) / delta +
    8 * epsChk +
    (403939589679720 : ℚ) / (2 : ℚ)^256

/-- Native real-side transport of the existing full conclusion. ADDED `conclusion_added` is a local transport input. -/
theorem native_conclusion63_np {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : PrivacyConclusion62_np s0 store publish0 d mu h k NK NR epsChk baseline) :
    NativePrivacyConclusion63_np s0 store publish0 d mu h k NK NR epsChk baseline := by
  unfold PrivacyConclusion62_np at conclusion_added
  unfold NativePrivacyConclusion63_np
  rw [← native_mass63]
  exact conclusion_added

/-- Distinct-law native real-side transport. The exact conditioning mass and baseline are retained. -/
theorem native_conclusion_distinct63_np {R : Type} {Q1 Q2 : Nat}
    (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (Dc : PC50 → Prop) (delta : ℚ) (h k : Nat) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : PrivacyConclusionDistinct62_np s0 store publish0 d mu Dc delta h k NK NR epsChk baseline) :
    NativePrivacyConclusionDistinct63_np s0 store publish0 d mu Dc delta h k NK NR epsChk baseline := by
  unfold PrivacyConclusionDistinct62_np at conclusion_added
  unfold NativePrivacyConclusionDistinct63_np
  rw [← native_mass63]
  exact conclusion_added

end Conclusions
#print axioms native_mass63
#print axioms native_conclusion63_np
#print axioms native_conclusion_distinct63_np
end PTOP.AspisPrivacyCertificate62
end
