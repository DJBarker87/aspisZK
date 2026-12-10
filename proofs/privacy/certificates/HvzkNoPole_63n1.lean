import AspisPrivacyCertificate63n1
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
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] Finset.univ Finset.sum Fintype.card

attribute [local irreducible] nativeG063 weightK51 mass
attribute [-instance] Subtype.instDecidableEq
open PTOP.AspisPrivacyCertificate55gP
/-- Native-real specialization of the accepted h=190, k=8 arithmetic.
ADDED `conclusion_added` is supplied by the conditional native final theorem;
ADDED inventory counts are the stated PreAny cardinality limits. -/
theorem native_total19063_np {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : NativePrivacyConclusion63_np s0 store publish0 d mu 190 8 NK NR epsChk baseline)
    (nonkey_count_added : NK.card ≤ 264) (key_count_added : NR.card ≤ 8) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) mu)
      (fun x => nativeG063 s0 store publish0 d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * mu pc.2) * baseline pc| ≤
      (Q1 : ℚ)/(2 : ℚ)^186 + ((Q2 : ℚ)+1256)/(2 : ℚ)^159 +
        1/(2 : ℚ)^200 + 8*epsChk := by
  unfold NativePrivacyConclusion63_np at conclusion_added
  have denominator : ((256^32 : Nat) : ℚ) = (2 : ℚ)^256 := by norm_num
  exact conclusion_added.trans (total190_63_np Q1 Q2 NK.card NR.card epsChk nonkey_count_added key_count_added)

/-- The same native-real numerical total for the specified distinctness
conditioning. The actual conditioning-mass hypothesis remains upstream. -/
theorem native_total190_distinct63_np {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (d : TwoPhase ↥(AD57 s0 store) State (Obs62 s0 store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (Dc : PC50 → Prop) (NK NR : Finset CoinCoord50) (epsChk : ℚ)
    (baseline : ((↥(AD57 s0 store) → State) × PC50) → ℚ)
    (conclusion_added : NativePrivacyConclusionDistinct63_np s0 store publish0 d mu Dc delta190_63 190 8 NK NR epsChk baseline)
    (nonkey_count_added : NK.card ≤ 264) (key_count_added : NR.card ≤ 8) :
    |mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28423216) (condLaw55 mu Dc))
      (fun x => nativeG063 s0 store publish0 d x = true) -
      ∑ pc : (↥(AD57 s0 store) → State) × PC50,
        ((uniform : (↥(AD57 s0 store) → State) → ℚ) pc.1 * condLaw55 mu Dc pc.2) * baseline pc| ≤
      (Q1 : ℚ)/(2 : ℚ)^186 + ((Q2 : ℚ)+1256)/(2 : ℚ)^159 +
        1/(2 : ℚ)^200 + 8*epsChk := by
  unfold NativePrivacyConclusionDistinct63_np at conclusion_added
  have denominator : ((256^32 : Nat) : ℚ) = (2 : ℚ)^256 := by norm_num
  exact conclusion_added.trans (total190_distinct63_np Q1 Q2 NK.card NR.card epsChk nonkey_count_added key_count_added)

#print axioms native_total19063_np
#print axioms native_total190_distinct63_np
end PTOP.AspisPrivacyCertificate62
