import AspisPinnedProductShape
/-! Sum one bounded segment at a time; no 64-entry sum is normalized. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open scoped BigOperators

def product_segment {E : Type} [Field E] (v : Fin 64 → E) (k n : Nat)
    (h : k+n ≤ 64) : E := ∑ j : Fin n, v ⟨k+j.val,by have := j.isLt; omega⟩

theorem product_segment_empty {E : Type} [Field E] (v : Fin 64 → E)
    (k : Nat) (h : k+0 ≤ 64) : product_segment v k 0 h = 0 := by
  simp only [product_segment,Fin.sum_univ_zero]

theorem product_segment_step {E : Type} [Field E] (v : Fin 64 → E)
    (k n : Nat) (h : k+(n+1) ≤ 64) :
    product_segment v k (n+1) h = v ⟨k,by omega⟩ +
      product_segment v (k+1) n (by omega) := by
  simp only [product_segment,Fin.sum_univ_succ,Nat.add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

#print axioms product_segment
#print axioms product_segment_empty
#print axioms product_segment_step
end AspisRefine.PinnedArithmetic
