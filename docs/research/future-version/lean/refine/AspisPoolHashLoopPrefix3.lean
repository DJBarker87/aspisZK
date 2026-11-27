import AspisPoolHashLoopRewrite3
import AspisPoolHashIncrementBits3

/-! Symbolic finite prefixes of a loop; the consumer supplies named body
steps rather than reducing a recurrence in the kernel. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std

theorem loop_prefix3 {α β : Type} (body : α → Result (ControlFlow α β)) (states : Nat → α)
    (n : Nat) (steps : ∀ i < n, body (states i) = .ok (.cont (states (i+1)))) :
    loop body (states 0) = loop body (states n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have previous := ih (fun i hi => steps i (by omega))
    exact previous.trans (loop_cont3 body (states n) (states (n+1)) (steps n (by omega)))

theorem loop_trace3 {α β : Type} (body : α → Result (ControlFlow α β)) (states : Nat → α)
    (n : Nat) (out : β) (steps : ∀ i < n, body (states i) = .ok (.cont (states (i+1))))
    (done : body (states n) = .ok (.done out)) : loop body (states 0) = .ok out :=
  (loop_prefix3 body states n steps).trans (loop_done3 body (states n) out done)

@[simp] theorem next_index3 (i : Nat) (bound : i < 20) :
    nextSmall3 (index3 i (by omega)) (by simp only [index_val3]; omega) = index3 (i+1) (by omega) := by
  apply UScalar.eq_of_val_eq
  simp only [next_small_val3,index_val3]

#print axioms loop_prefix3
#print axioms loop_trace3
#print axioms next_index3
end AspisRefine.PoolHash3
end
