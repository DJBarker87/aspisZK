import QuickAWeights
import QuickRealSatisfier

/-! Unconditional real-payment `QuickSufficient` discharge for every compiled payment
universe `U` (all 6 guard obligations + all 12 A-lane weight equalities proved). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section

namespace ManySpend.Quick

open ManySpend.OnePayment ManySpend.Multi

/-- Unconditional real-payment `QuickSufficient` discharge for every compiled payment
universe `U` (0 remaining guard, geometry, or weight obligations). -/
theorem quickSufficient_real_uncond (U : List CompiledPayment) :
    QuickSufficient U realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck :=
  quickSufficient_real U native_weights_eq_sourceAWeights

#print axioms quickSufficient_real_uncond

end ManySpend.Quick
end
