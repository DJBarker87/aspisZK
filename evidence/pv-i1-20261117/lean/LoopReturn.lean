import ReturnInvariant
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP Lean.Order

theorem loop_return_invariant {α β : Type}
    (body : α → Result (ControlFlow α β)) (inv : α → Prop) (post : β → Prop)
    (hbody : ∀ x, inv x → Returns (fun r => match r with
      | .cont x' => inv x'
      | .done y => post y) (body x)) :
    ∀ x, inv x → Returns post (loop body x) := by
  apply loop.fixpoint_induct body (motive := fun f => ∀ x, inv x → Returns post (f x))
  · apply admissible_pi
    intro x
    apply admissible_pi
    intro hx
    exact admissible_apply (fun _ m => Returns post m) _ (returns_admissible post)
  · intro f ih x hx y hy
    obtain ⟨r, hr, hy⟩ := bind_returns _ _ _ hy
    have h := hbody x hx r hr
    cases r with
    | cont x' => exact ih x' h y hy
    | done y' =>
      have he := Result.ok_injective hy
      rwa [← he]

#print axioms loop_return_invariant
end I1
