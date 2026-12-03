import V1FiniteLaw

noncomputable section
namespace ManySpend.PublicSampler
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
set_option autoImplicit false

/-- Uniform expectation is independent of the chosen finite enumeration.
Use this before comparing kernels built under different equality instances. -/
theorem average_congr_enum {X : Type} (i j : Fintype X) (f g : X → ℚ)
    (same : ∀ x, f x = g x) : @average X i f = @average X j g := by
  cases Subsingleton.elim i j
  exact congrArg average (funext same)

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.average_congr_enum
