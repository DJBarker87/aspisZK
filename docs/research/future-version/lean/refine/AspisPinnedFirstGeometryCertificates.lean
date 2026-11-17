import AspisPinnedFirstFoldCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisCircleGroupOrder
/-- Transport both coordinates before specializing a large exponent. -/
theorem first_circle_coordinates (n : Nat) (x y : ZMod P)
    (h : (g^n).val = (x,y)) : (g^(n:Int)).val = (x,y) := by
  rw [zpow_natCast]
  exact h
#print axioms first_circle_coordinates
end AspisRefine.PinnedArithmetic
