import Mathlib.Data.Finset.Defs
noncomputable section
namespace V1Close
set_option autoImplicit false

theorem finset_cast_value {X : Type} [DecidableEq X] (S T : Finset X) (h : S = T) (x : ↥S) :
    ((_root_.Equiv.cast (congrArg (fun D : Finset X => ↥D) h)) x).val = x.val := by
  cases h
  rfl

theorem finset_cast_symm_value {X : Type} [DecidableEq X] (S T : Finset X) (h : S = T) (x : ↥T) :
    ((_root_.Equiv.cast (congrArg (fun D : Finset X => ↥D) h)).symm x).val = x.val := by
  cases h
  rfl

#print axioms finset_cast_value
#print axioms finset_cast_symm_value
end V1Close
