import AspisPrivacyCertificate63_67v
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

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000







/-- Numeric charged form for the existing conditioned numeric expression.
This is a bounded-test transport with conditioned_added, not a real-call final. -/
theorem wallet_numeric_charged67_np (Q1 Q2 : Nat) (epsChk : ℚ) (epsChk_added : 0 ≤ epsChk)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys_added : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (f : PC50 → ℚ) (bounded_added : ∀ c, |f c| ≤ 1)
    (conditioned_added : |∑ c, condLaw55 mu Dc67 c * f c| ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk) :
    |∑ c, mu c * f c| ≤
      ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk) +
      56/(2 : ℚ)^190 := by
  apply wallet_decondition19067 mu nu walletKeys_added f _ bounded_added _ conditioned_added
  positivity

#print axioms nonceDistinct_mass67
#print axioms nonceNondistinct_charge67
#print axioms wallet_decondition19067
#print axioms wallet_numeric_charged67_np
end PTOP.AspisPrivacyCertificate62
