import AdaptiveWalletTransport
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
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWallet
open PrivacyGame PrivacyGame.Chain
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.sum Fintype.card Finset.univ mass weightK51
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] {n : Nat}







/-- The conditioned adaptive chain is the remaining input; no Hit premise is
introduced. This is exactly the existing wallet deconditioning charge. -/
theorem numeric_charged_np (event : Space A State PC50 n → Prop)
    (baseline : ((A → State) × PC50) → ℚ)
    (unit : ∀ pc, 0 ≤ baseline pc ∧ baseline pc ≤ 1)
    (Q1 Q2 : Nat) (epsChk : ℚ) (eps_nonneg : 0 ≤ epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (conditioned : |mass (weightK51 (A := A) (B := State) (N := n) (condLaw55 mu Dc67)) event -
      ∑ pc : (A → State) × PC50, (uniform pc.1 * condLaw55 mu Dc67 pc.2) * baseline pc| ≤
        (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk) :
    |mass (weightK51 (A := A) (B := State) (N := n) mu) event -
      ∑ pc : (A → State) × PC50, (uniform pc.1 * mu pc.2) * baseline pc| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190 := by
  rw [gap_identity] at conditioned ⊢
  exact wallet_numeric_charged67_np Q1 Q2 epsChk eps_nonneg mu nu walletKeys
    (signedGap event baseline) (gap_bounded event baseline unit) conditioned

#print axioms gap_identity
#print axioms gap_bounded
#print axioms numeric_charged_np
end PTOP.AspisPrivacyCertificate62.AdaptiveWallet
