import AspisPrivacyCertificate62t22
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PrivacyGame
set_option autoImplicit false
/-- Both the uniform law and its sum are independent of finite enumeration. -/
theorem mass_uniform_fintype_congr62 {X : Type} (i j : Fintype X) (e : X → Prop) :
    @mass X i (@uniform X i) e = @mass X j (@uniform X j) e := by
  have eq : i = j := Subsingleton.elim _ _
  cases eq
  rfl
#print axioms mass_uniform_fintype_congr62
end PTOP.AspisPrivacyCertificate62
