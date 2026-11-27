import SatNativeRecord
import SatPadding
import SatPartial

noncomputable section
namespace PTOP.Satisfier
open scoped BigOperators
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic25P
open PTOP.ComposeFinal53 PTOP.TraceModelP
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- This is exactly the layout expression used by privacy_one_spend_final. -/
def paymentLayout := layout25 Native.pivot Native.g
  Native.terminal_shape.toSelectedShape.toPublicShape Native.family.pv_notin
  (countShape_of_family Native.pivot Native.g Native.family Native.code_card)

/-- Both padding premises hold for all ready inputs, including parse defaults. -/
theorem real_payment_padding :
    (∀ (ready : PVSim.Causal.Ready21) i,
      (padding23 Native.pivot Native.g base paymentLayout words tower
        (canonicalRep22 base words tower) ready).active i = true →
      canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i) = 0) ∧
    (∀ ready : PVSim.Causal.Ready21,
      (∑ i, canonicalRep22 base words tower
        ((padding23 Native.pivot Native.g base paymentLayout words tower
          (canonicalRep22 base words tower) ready).values i)) = 0) :=
  ⟨padding_support Native.pivot Native.g base paymentLayout words tower Native.family.pv_notin,
    padding_total Native.pivot Native.g base paymentLayout words tower Native.family.pv_notin⟩

#print axioms real_payment_padding
end PTOP.Satisfier
end
