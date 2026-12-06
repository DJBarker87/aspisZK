import Mathlib.Algebra.BigOperators.Field

/-! Reorder a conditional product law before replacing its front pair. All
expectations are variables: no concrete dependent sampler is unfolded here. -/
namespace ManySpend.RplDependent
set_option autoImplicit false

theorem conditional_pair {H T J : Type} {R F : T → Type}
    (eh : (H → ℚ) → ℚ) (et : (T → ℚ) → ℚ)
    (er : ∀ t, (R t → ℚ) → ℚ) (ej : (J → ℚ) → ℚ)
    (ef : ∀ t, (F t → ℚ) → ℚ)
    (comm : ∀ u : H → T → ℚ,
      eh (fun h => et (u h)) = et (fun t => eh (fun h => u h t)))
    (shuffle : ∀ t (u : H → R t → J → F t → ℚ),
      eh (fun h => er t (fun r => ej (fun j => ef t (u h r j)))) =
        ej (fun j => ef t (fun f => eh (fun h => er t (fun r => u h r j f)))))
    (f g : H → (t : T) → R t → J → F t → ℚ)
    (local_mass : ∀ t j a, eh (fun h => er t (fun r => f h t r j a)) =
      eh (fun h => er t (fun r => g h t r j a))) :
    eh (fun h => et (fun t => er t (fun r => ej (fun j => ef t (f h t r j))))) =
      eh (fun h => et (fun t => er t (fun r => ej (fun j => ef t (g h t r j))))) := by
  conv_lhs => rw [comm]
  conv_rhs => rw [comm]
  apply congrArg et
  funext t
  rw [shuffle t (fun h r j a => f h t r j a), shuffle t (fun h r j a => g h t r j a)]
  apply congrArg ej
  funext j
  apply congrArg (ef t)
  funext a
  exact local_mass t j a
end ManySpend.RplDependent
#print axioms ManySpend.RplDependent.conditional_pair
