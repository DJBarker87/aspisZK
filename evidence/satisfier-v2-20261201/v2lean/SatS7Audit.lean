import SatBoundAudit
import V1PinnedPrivacy

/-! Additional audit. All names fully qualified; no namespace-opening commands. -/
set_option pp.fullNames true

#check @PTOP.Satisfier.Payment.privacy_one_spend_inhabited
#check @PTOP.Satisfier.Payment.real_payment_privacy_100
#check @V1Close.PinnedPayment.original_hypotheses
#check @V1Close.PinnedPayment.real_payment_full_simulated
#check @V1Close.PinnedPayment.real_payment_privacy_100
#check I1.PlatformWord64
#check I2.StdRangeInclusiveContains
#check I3.StdU16TrailingZerosAdopted16Nov
#print PTOP.Satisfier.Payment.initialStore
#print PTOP.Satisfier.Payment.initialHistory
#print axioms PTOP.Satisfier.Payment.privacy_one_spend_inhabited
#print axioms PTOP.Satisfier.Payment.real_payment_privacy_100
#print axioms V1Close.PinnedPayment.original_hypotheses
#print axioms V1Close.PinnedPayment.real_payment_full_simulated
#print axioms V1Close.PinnedPayment.real_payment_privacy_100
