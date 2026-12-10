import SatEpsBound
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
import HvzkNoPole_AdaptiveWalletTransport
import HvzkNoPole_V1RawUnion
import HvzkNoPole_V1RawConditioned
import HvzkNoPole_V1RawPrivacy

namespace PTOP.AspisPrivacyCertificate62

/-- Rational arithmetic only: the one-spend expression with the pole term
8 * epsPole included, for natural query counts, when 8 * epsPole is at most
2^-109 + 2^-137 (the range proved for the per-attempt pole constant by
total_numeric46). -/
theorem privacy_one_spend_eps_100_np (Q1 Q2 : ℕ) (epsPole : ℚ)
    (h : 8 * epsPole ≤ 1/2^109 + 1/2^137) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 +
      1/2^200 + 8 * epsPole) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 := by
  have h1 : (0 : ℚ) ≤ Q1 := Nat.cast_nonneg Q1
  have h2 : (0 : ℚ) ≤ Q2 := Nat.cast_nonneg Q2
  have h' : 8 * epsPole ≤ (1:ℚ)/2^109 + 1/2^137 := h
  norm_num at h' ⊢
  linarith

end PTOP.AspisPrivacyCertificate62
