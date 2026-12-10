import AdaptiveNumeric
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
noncomputable section
namespace PTOP.AspisPrivacyCertificate62.AdaptiveWallet
open PTOP.ComposeWidths35P PTOP.ComposeCollision30P PTOP.ComposeStop45P
open PrivacyGame PTOP.CallLawPivot AspisV8R19.SourceDuplexStep PVSim.Causal
set_option autoImplicit false

theorem conditioned_numeric_np (Q1 Q2 nk nr : Nat) (epsChk : ℚ)
    (hnk : nk ≤ 264) (hnr : nr ≤ 8) :
    (0 : ℚ)/1 +
      ((Q1 : ℚ) * ((N_call : ℚ) + nk) / Fintype.card State + (Q1 : ℚ) * nr / (2 ^ 190 : ℚ)) / delta190_63 +
      ManyHit.hitCharge Q2 190 K / delta190_63 +
      K * epsChk + Coll30 ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 8*epsChk := by
  unfold ManyHit.hitCharge
  rw [call_capacity_numbers.2]
  have constants := full_constants_distinct62_np Q1 Q2 nk nr 190 K epsChk delta190_63
  simp only [Nat.cast_add,Nat.cast_ofNat] at constants ⊢
  rw [constants]
  have denom : ((256^32 : Nat) : ℚ) = (2 : ℚ)^256 := by norm_num
  rw [attempts_value62]
  exact total190_distinct63_np Q1 Q2 nk nr epsChk hnk hnr
#print axioms conditioned_numeric_np
end PTOP.AspisPrivacyCertificate62.AdaptiveWallet
