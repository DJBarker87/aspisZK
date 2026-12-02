import T1AssemblyPivot

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
set_option autoImplicit false

/-- Reindex a finite uniform input law, preserving all output atoms. -/
theorem push_uniform_bijective {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Bijective f) (g : Y → Z) :
    push uniform (g ∘ f) = push uniform g := by
  funext z
  simp only [push, mass_uniform_average]
  exact average_equiv (Equiv.ofBijective f hf) (fun y => if g y = z then 1 else 0)

#print axioms push_uniform_bijective
end V1Close
