import AdaptiveAspisMembership
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62.AdaptiveAspis
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSectionVars false

theorem subtype_val_map_injective {X : Type} {P Q : X → Prop}
    (f : Subtype P → Subtype Q) (hf : ∀ x, (f x).val = x.val) : Function.Injective f := by
  intro x y h
  apply Subtype.ext
  exact (hf x).symm.trans ((congrArg (fun z : Subtype Q => z.val) h).trans (hf y))


-- Keep the source and destination predicates symbolic during kernel checking.
theorem subtype_mk_val {X : Type} {P Q : X → Prop} (x : Subtype P) (h : Q x.val) :
    (⟨x.val,h⟩ : Subtype Q).val = x.val := rfl

theorem subtype_map_overlap {X : Type} {P Q R : X → Prop}
    (f : Subtype P → Subtype R) (g : Subtype Q → Subtype R)
    (hf : ∀ x, (f x).val = x.val) (hg : ∀ y, (g y).val = y.val)
    (x : Subtype P) (y : Subtype Q) : f x = g y ↔ x.val = y.val := by
  constructor
  · intro h
    exact (hf x).symm.trans ((congrArg (fun z : Subtype R => z.val) h).trans (hg y))
  · intro h
    exact Subtype.ext ((hf x).trans (h.trans (hg y).symm))

#print axioms subtype_map_overlap
#print axioms subtype_mk_val
#print axioms subtype_val_map_injective
end PTOP.AspisPrivacyCertificate62.AdaptiveAspis
