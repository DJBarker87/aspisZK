import AspisCheckpointBox66

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix68
open Aeneas Aeneas.Std AspisX2

/-- A single push preserves the prefix, appends the element, and increases length. -/
theorem checkpoint_push68 {T : Type} (v : alloc.vec.Vec T) (x : T)
    (bound : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x ⦃ fun out =>
      out.val = v.val ++ [x] ∧ out.val.length = v.val.length + 1 ⦄ := by
  step
  simp_all

#print axioms checkpoint_push68
end AspisRefine.BorrowFix68
end
