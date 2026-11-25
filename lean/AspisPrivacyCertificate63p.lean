import AspisPrivacyCertificate62u2
import AspisPrivacyCertificate63p1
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

/-- Application of the already compiled pure experiment identity.
ADDED `walletKeys_added` is the existing wallet product-law premise. -/
theorem productWeight63 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (isKey : CoinCoord50 → Prop) (h : Nat)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) isKey mu h nu) :
    ProductWeightRemaining62 s0 store mu nu := by
  intro e
  have core := mass_joint_any63 (A := ↥(AD57 s0 store)) (B := State) (J := CoinCoord50)
    (N := 28427056) mu nu (fun c => walletKeys_added.prod c) e
    inferInstance inferInstance inferInstance inferInstance
  have joint_core : Sum.elim (fun (_ : Fin 28427056) (_ : State) => 1 / (Fintype.card State : ℚ)) nu =
      jointNu62 nu := by
    funext j
    cases j <;> rfl
  rw [joint_core] at core
  exact core

#print axioms productWeight63
end PTOP.AspisPrivacyCertificate62
