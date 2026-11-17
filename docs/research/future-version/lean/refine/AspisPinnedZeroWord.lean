import AspisPinnedArithmeticCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower
/-- Symbolic coordinate-zero bridge, reusable with word kept opaque. -/
theorem zero_word : word 0 0 0 0 0 0 0 0 = (0 : WideExact) := rfl
#print axioms zero_word
end AspisRefine.PinnedArithmetic
