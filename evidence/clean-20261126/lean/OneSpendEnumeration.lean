import OneSpendTransport

namespace PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame

/-- The finite uniform mass is independent of the chosen Fintype enumeration. -/
theorem oneSpend_uniform_enum {X : Type} (i j : Fintype X) (event : X → Prop) :
    @mass X i (@uniform X i) event = @mass X j (@uniform X j) event := by
  have eq : i = j := Subsingleton.elim _ _
  cases eq
  rfl

#check oneSpend_uniform_enum
#print axioms oneSpend_uniform_enum
end PTOP.AspisPrivacyCertificate62
