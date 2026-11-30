import V1FiniteLaw

noncomputable section
open Classical
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
set_option autoImplicit false

/-- Split a table into named coordinates and its unused complement. -/
def coordinateSplit {I J B : Type} (e : I → J) (he : Function.Injective e) :
    _root_.Equiv (J → B) ((I → B) × ({j : J // ¬∃ i, e i = j} → B)) where
  toFun h := (h ∘ e,fun j => h j.val)
  invFun h j := if hj : ∃ i, e i = j then h.1 hj.choose else h.2 ⟨j,hj⟩
  left_inv h := by
    funext j
    dsimp only
    split
    · rename_i hj
      exact congrArg h hj.choose_spec
    · rfl
  right_inv h := by
    apply Prod.ext
    · funext i
      have hi : ∃ k, e k = e i := ⟨i,rfl⟩
      simp only [Function.comp_apply, dif_pos hi]
      exact congrArg h.1 (he hi.choose_spec)
    · funext j
      simp only [dif_neg j.property]

/-- Any injective selection of coordinates of a uniform finite table is a
uniform table on the selected domain, regardless of unused coordinates. -/
theorem average_coordinates {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [Nonempty B]
    (e : I → J) (he : Function.Injective e) (f : (I → B) → ℚ) :
    average (fun h : J → B => f (h ∘ e)) = average f := by
  have h := average_equiv (coordinateSplit (B := B) e he) (fun z => f z.1)
  change average (fun h : J → B => f (h ∘ e)) = _ at h
  rw [h, average_prod]
  simp only [average_const]

theorem push_uniform_coordinates {I J B Z : Type} [Fintype I] [Fintype J] [Fintype B] [Nonempty B]
    (e : I → J) (he : Function.Injective e) (f : (I → B) → Z) :
    push uniform (fun h : J → B => f (h ∘ e)) = push uniform f := by
  funext z
  simp only [push, mass_uniform_average]
  exact average_coordinates e he (fun t => if f t = z then 1 else 0)

#print axioms average_coordinates
#print axioms push_uniform_coordinates
end V1Close
