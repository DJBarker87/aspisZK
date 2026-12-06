import V1FiniteLaw

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.T1AssemblyPivot
set_option autoImplicit false

/-- Finite uniform laws do not depend on the chosen enumeration instance.
This avoids reducing large concrete source-carrier enumerations to compare them. -/
theorem push_uniform_enumeration {X Y : Type} (i j : Fintype X) (f : X → Y) :
    @push X Y i (@uniform X i) f = @push X Y j (@uniform X j) f := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

#print axioms push_uniform_enumeration
end V1Close
