import AspisCheckpointPush68

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix68
open Aeneas Aeneas.Std AspisX2

def pushList68 {T : Type} (v : alloc.vec.Vec T) : List T → Result (alloc.vec.Vec T)
  | [] => .ok v
  | x :: xs => do
      let v' ← alloc.vec.Vec.push v x
      pushList68 v' xs

theorem checkpoint_push_list68 {T : Type} (xs : List T) (v : alloc.vec.Vec T)
    (bound : v.val.length + xs.length ≤ Usize.max) :
    pushList68 v xs ⦃ fun out => out.val = v.val ++ xs ⦄ := by
  induction xs generalizing v with
  | nil => simp [pushList68]
  | cons x xs ih =>
    simp only [pushList68]
    step
    have b : v'.val.length + xs.length ≤ Usize.max := by
      simp [v'_post] at *
      omega
    simpa [v'_post, List.append_assoc] using ih v' b

#print axioms checkpoint_push_list68
end AspisRefine.BorrowFix68
end
