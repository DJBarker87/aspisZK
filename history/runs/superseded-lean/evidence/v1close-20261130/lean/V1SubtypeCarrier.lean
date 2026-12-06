import Mathlib.Data.Set.Defs

namespace V1Close
/-- Keep the predicates symbolic when proving a carrier map injective. -/
theorem value_preserving_injective {X : Type} {P Q : X → Prop}
    (f : Subtype P → Subtype Q) (hf : ∀ x, (f x).val = x.val) : Function.Injective f := by
  intro x y h
  apply Subtype.ext
  exact (hf x).symm.trans ((congrArg (fun z : Subtype Q => z.val) h).trans (hf y))

theorem subtype_mk_value {X : Type} {P Q : X → Prop} (x : Subtype P) (h : Q x.val) :
    (⟨x.val,h⟩ : Subtype Q).val = x.val := rfl

#print axioms value_preserving_injective
#print axioms subtype_mk_value
end V1Close
