import AspisSemBResultSuccess
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- The actual standard from_fn loop lifts proved state-preserving source
cells to a canonical array with the prescribed abstraction. -/
theorem semB_array_from_fn {N : Usize} {C : Type}
    (f : core.ops.function.FnMut C Usize aspis_core.field.QM31) (c : C)
    (model : Nat → QM31Exact)
    (hc : ∀ i : Usize, i.val<N.val → ∃ v, f.call_mut c i=.ok (v,c) ∧
      CanonQM31 v ∧ absQM31 v=model i.val) :
    ∃ out : Array aspis_core.field.QM31 N, core.array.from_fn N f c=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧ ∀ j, absQM31 (arrayAt out j)=model j.val := by
  have spec := core.array.from_fn.spec N f c (fun _ d => d=c)
    (fun k v => CanonQM31 v ∧ absQM31 v=model k) rfl (by
      intro i d hi hd
      subst d
      obtain ⟨v,hv,cv,ev⟩ := hc i hi
      simp only [hv,WP.spec_ok,WP.uncurry']
      exact ⟨⟨cv,ev⟩,True.intro⟩)
  obtain ⟨out,ho,he⟩ := semB_result_success spec
  refine ⟨out,ho,?_,?_⟩
  · intro j
    exact (he j.val (by have := out.property; have := j.isLt; omega)).1
  · intro j
    exact (he j.val (by have := out.property; have := j.isLt; omega)).2

#check semB_array_from_fn
#print axioms semB_array_from_fn
end AspisRefine.Semantic
