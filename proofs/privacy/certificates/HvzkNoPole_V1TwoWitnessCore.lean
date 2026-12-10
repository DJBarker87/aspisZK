import V1TwoWitnessCore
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
import HvzkNoPole_SatEpsBound

namespace V1Close



theorem two_witness_acceptance_100_np (r0 r1 b : ℚ) (Q1 Q2 : Nat) (epsPole : ℚ)
    (hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137)
    (h0 : |r0 - b| ≤ ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 +
      1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190)
    (h1 : |r1 - b| ≤ ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 +
      1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190) :
    |r0 - r1| ≤ 2 * (((Q1 : ℚ) + Q2 + 1) / 2^100) := by
  apply two_witness_acceptance_triangle r0 r1 b
  · exact h0.trans (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100_np Q1 Q2 epsPole hPole)
  · exact h1.trans (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100_np Q1 Q2 epsPole hPole)

set_option pp.fullNames true
#print axioms two_witness_acceptance_triangle
#print axioms two_witness_acceptance_100_np
end V1Close
