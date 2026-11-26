import AspisPrivacyCertificate63_70cl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim.Causal
set_option autoImplicit false

/-- Sibling indices have the same original parent index. -/
theorem sibling_div_two70 (n : Nat) : siblingIndex8 n / 2 = n / 2 := by
  unfold siblingIndex8
  split_ifs <;> omega

#print axioms sibling_div_two70
end PTOP.AspisPrivacyCertificate62
