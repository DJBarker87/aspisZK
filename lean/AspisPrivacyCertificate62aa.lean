import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Splitting the joint tape/coin coordinate family; no added premise. -/
def sumArrow62 {I J B : Type} : ((I ⊕ J) → B) ≃ ((I → B) × (J → B)) where
  toFun u := (fun i => u (.inl i),fun j => u (.inr j))
  invFun z := Sum.elim z.1 z.2
  left_inv u := by funext j; cases j <;> rfl
  right_inv z := rfl

/-- Pure weighted reindexing. No independence or atom hypothesis is hidden:
the integrand explicitly has a product weight on the joint coordinates. -/
theorem sum_joint_product62 {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    (f : I → B → ℚ) (g : J → B → ℚ) (E : (I → B) → (J → B) → Prop) :
    (∑ u : (I ⊕ J) → B,
      if E (fun i => u (.inl i)) (fun j => u (.inr j)) then
        ∏ a : I ⊕ J, Sum.elim f g a (u a) else 0) =
      ∑ t : I → B, ∑ c : J → B,
        if E t c then (∏ i, f i (t i)) * (∏ j, g j (c j)) else 0 := by
  have reindex := Fintype.sum_equiv (sumArrow62 (I := I) (J := J) (B := B))
    (fun u => if E (fun i => u (.inl i)) (fun j => u (.inr j)) then
      ∏ a : I ⊕ J, Sum.elim f g a (u a) else 0)
    (fun z => if E z.1 z.2 then (∏ i, f i (z.1 i)) * (∏ j, g j (z.2 j)) else 0)
    (fun u => by
      change (if E (fun i => u (.inl i)) (fun j => u (.inr j)) then
        ∏ a : I ⊕ J, Sum.elim f g a (u a) else 0) =
        (if E (fun i => u (.inl i)) (fun j => u (.inr j)) then
          (∏ i, f i (u (.inl i))) * (∏ j, g j (u (.inr j))) else 0)
      rw [Fintype.prod_sum_type]
      rfl)
  rw [reindex,Fintype.sum_prod_type]

#print axioms sum_joint_product62
end PTOP.AspisPrivacyCertificate62
