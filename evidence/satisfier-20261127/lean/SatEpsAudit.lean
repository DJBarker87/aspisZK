import OneSpendFinal
import SatEpsFinal
import SatEpsBound
import ComposeStop46P

set_option pp.fullNames true

/-- The pole constant named in the report, per attempt. -/
theorem PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_pole_100 (Q1 Q2 : ℕ) :
    ((Q1 : ℚ) / 2^186 + ((Q2 : ℚ) + 1256) / 2^159 + 1/2^108 + 1/2^200 +
      8 * (((4096 * PTOP.ComposeStop45P.fibre45 : ℕ) : ℚ) / (256^32 : ℕ))) + 56/(2 : ℚ)^190 ≤
      ((Q1 : ℚ) + Q2 + 1) / 2^100 :=
  PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100 Q1 Q2 _
    PTOP.ComposeStop46P.total_numeric46.2

#check PTOP.AspisPrivacyCertificate62.privacy_one_spend_final
#check PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#check PTOP.ComposeCheckZero.witnessValidClear_added
#check @PTOP.ComposeCheckZero.checked_cut_mass_zero_clear
#check PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#check PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_pole_100
#print axioms PTOP.ComposeCheckZero.checked_cut_mass_zero_clear
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_pole_100
