import Priv.P12.Trace
namespace V2.ZK.Packed.Eval
open Five
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
theorem firstTrace : check 119 Trace.lhs trCell 0 1 = true := by decide +kernel
theorem firstCircle : check 119 Trace.lhs trCell 4 1 = true := by decide +kernel
#print axioms firstTrace
#print axioms firstCircle
end V2.ZK.Packed.Eval
