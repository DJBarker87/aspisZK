import AspisPrivacyCertificate63t9
import AspisPrivacyCertificate63p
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

/-- Exact complete-experiment Hit mass, using only the existing wallet
product-law premise. ADDED `walletKeys_added` retains wallet generation. -/
theorem hitMass63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    mass (weightK51 (A := ↥(AD57 s0 store)) (B := State) (N := 28427056) mu)
      (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d) =
      roundHitMass62 s0 store publish0 d nu := by
  rw [(productWeight63 s0 store mu nu isKey h walletKeys_added)
    (PrivacyGame.Chain.Hit (S57 s0 store) (gameTree62 s0 store publish0) (detGame62 s0 store) d)]
  unfold roundHitMass62
  apply congrArg mean
  funext x
  apply Finset.sum_congr rfl
  intro u _
  rw [propext (hit_point63 s0 store publish0 d x u)]
  split_ifs <;> rfl

/-- The raw transport obligation is discharged under KeysProduct55. -/
theorem hitTransport63 {C D Pi R : Type} {Q1 Q2 : Nat} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s0 store) State (Observation31 (Pi × List (Bytes × State))) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    HitTransportRemaining62 s0 store publish0 d mu nu :=
  le_of_eq (hitMass63 s0 store publish0 d mu nu isKey h walletKeys_added)

#print axioms hitMass63
#print axioms hitTransport63
end PTOP.AspisPrivacyCertificate62
