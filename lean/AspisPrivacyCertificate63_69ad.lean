import AspisPrivacyCertificate63_69aa

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate51P PrivacyGame
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The nonnegativity of an error upper bound needs no evaluation of the
uniform sample-space cardinality. The ADDED premise is the displayed bound. -/
theorem checked_error_nonnegative69 {X : Type} [Fintype X] (event : X → Prop) (eps : ℚ)
    (bound_added : mass (uniform : X → ℚ) event ≤ eps) : 0 ≤ eps :=
  (mass_nonneg _ (fun x => uniform_nonneg51 x) event).trans bound_added

#print axioms checked_error_nonnegative69
end PTOP.AspisPrivacyCertificate62
