import SatEpsBound

namespace V1Close

/-- The pure numerical core. The common baseline b is essential; this lemma
is not a substitute for deriving its equality from PublicView. -/
theorem two_witness_acceptance_triangle (r0 r1 b eps : ℚ)
    (h0 : |r0 - b| ≤ eps) (h1 : |r1 - b| ≤ eps) :
    |r0 - r1| ≤ 2 * eps := by
  have h := abs_add_le (r0 - b) (b - r1)
  rw [abs_sub_comm b r1] at h
  have eq : r0 - b + (b - r1) = r0 - r1 := by ring
  rw [eq] at h
  linarith

theorem two_witness_acceptance_100 (r0 r1 b : ℚ) (Q1 Q2 : Nat) (epsPole : ℚ)
    (hPole : 8 * epsPole ≤ 1/2^109 + 1/2^137)
    (h0 : |r0 - b| ≤ ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 +
      1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190)
    (h1 : |r1 - b| ≤ ((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 +
      1/2^108 + 1/2^200 + 8*epsPole) + 56/(2 : ℚ)^190) :
    |r0 - r1| ≤ 2 * (((Q1 : ℚ) + Q2 + 1) / 2^100) := by
  apply two_witness_acceptance_triangle r0 r1 b
  · exact h0.trans (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 Q1 Q2 epsPole hPole)
  · exact h1.trans (PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 Q1 Q2 epsPole hPole)

set_option pp.fullNames true
#print axioms two_witness_acceptance_triangle
#print axioms two_witness_acceptance_100
end V1Close
