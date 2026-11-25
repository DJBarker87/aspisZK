import AspisRRSalt46Grammar
import AspisRRKS9Layout

set_option autoImplicit false
namespace AspisRR.RoundSalt143

/-- Both lanes use the same node address, including the separator byte. -/
theorem nodeC_layout : RoundSalt46.nodeC = RoundKS9.nodeC 0xFF := rfl

#print axioms nodeC_layout
end AspisRR.RoundSalt143
