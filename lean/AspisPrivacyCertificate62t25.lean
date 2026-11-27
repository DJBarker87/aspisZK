import AspisPrivacyCertificate62t22
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PrivacyGame
set_option autoImplicit false
/-- Enumeration transport for the two-mass lower approximation, with its
additive model charge retained unchanged. -/
theorem mass_pair_plus_enum62 {X : Type} (i j : Fintype X) (w : X → ℚ) (e f : X → Prop) (c : ℚ) :
    @mass X i w e + @mass X i w f + c = @mass X j w e + @mass X j w f + c := by
  rw [mass_fintype_congr62 i j w e,mass_fintype_congr62 i j w f]
#print axioms mass_pair_plus_enum62
end PTOP.AspisPrivacyCertificate62
