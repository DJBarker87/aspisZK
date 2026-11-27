import AspisPrivacyCertificate62t21
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PrivacyGame
set_option autoImplicit false
/-- The finite sum is independent of the enumeration instance. Keeping this
fact symbolic avoids normalizing the concrete role-slice enumeration. -/
theorem mass_fintype_congr62 {X : Type} (i j : Fintype X) (w : X → ℚ) (e : X → Prop) :
    @mass X i w e = @mass X j w e := by
  have eq : i = j := Subsingleton.elim _ _
  cases eq
  rfl
#print axioms mass_fintype_congr62
end PTOP.AspisPrivacyCertificate62
