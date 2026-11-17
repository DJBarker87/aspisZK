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
theorem first_circle_X (n x y : Nat)
    (h : (g^n).val = ((x:ZMod P),(y:ZMod P))) :
    algebraMap (ZMod P) AspisWideTower.WideExact (X (g^(n:Int))) = word x 0 0 0 0 0 0 0 := by
  rw [circle_nat_coordinate n x y h]
  rfl

theorem first_circle_Y (n x y : Nat)
    (h : (g^n).val = ((x:ZMod P),(y:ZMod P))) :
    algebraMap (ZMod P) AspisWideTower.WideExact (g^(n:Int)).val.2 = word y 0 0 0 0 0 0 0 := by
  rw [congrArg Prod.snd (first_circle_coordinates n x y h)]
  rfl
#print axioms first_circle_X
#print axioms first_circle_Y
#print axioms first_circle_coordinates
end AspisRefine.PinnedArithmetic
