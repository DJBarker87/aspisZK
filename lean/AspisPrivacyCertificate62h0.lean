import PrivacyGame5

noncomputable section
open Classical PTOP.PrivacyGame PTOP.PrivacyGame.Chain
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The pure finite indicator identity; no added premise. -/
theorem average_indicator_eq_mass62 {X : Type} [Fintype X] (e : X → Prop) :
    average (fun x => if e x then (1 : ℚ) else 0) = mass uniform e :=
  (mass_uniform_average e).symm

#print axioms average_indicator_eq_mass62
end PTOP.AspisPrivacyCertificate62
