import SatClosePlug
import SatBoundHundred
import SatEpsBound

/-! Statement and axiom audit of the satisfier packaging: full names, no `open`. -/

set_option pp.fullNames true

#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#check @PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#check @PTOP.Satisfier.Payment.privacy_one_spend_inhabited
#check @PTOP.Satisfier.Payment.privacy_one_spend_plugs
#check @PTOP.Satisfier.Payment.real_payment_privacy
#check @PTOP.Satisfier.Payment.real_payment_privacy_100

#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps
#print axioms PTOP.AspisPrivacyCertificate62.privacy_one_spend_eps_100
#print axioms PTOP.Satisfier.Payment.privacy_one_spend_inhabited
#print axioms PTOP.Satisfier.Payment.privacy_one_spend_plugs
#print axioms PTOP.Satisfier.Payment.real_payment_privacy
#print axioms PTOP.Satisfier.Payment.real_payment_privacy_100
