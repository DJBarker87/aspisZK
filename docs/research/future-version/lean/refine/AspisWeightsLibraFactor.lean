import AspisWeightsRowComponents

/-! Symbolic factorisation of two geometric runs of length 28. All powers
remain symbolic; only the sixteen positions of one block are expanded. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisWeightsLibra
open AspisR1.RoundPairing AspisWeightsTensor AspisWeightsComponents
variable {E : Type} [Field E]

def low (a0 q : E) : E :=
  quarter * (1 + a0^3*q + a0^2*q^2 + a0*q^3)

def term (a1 q : E) (b : Fin 4) : E :=
  quarter * a1 ^ ((4-b.val)%4) * q ^ (4*b.val)

def first2 (a1 q : E) : E := term a1 q 0 + term a1 q 1
def first3 (a1 q : E) : E := first2 a1 q + term a1 q 2
def all4 (a1 q : E) : E := first3 a1 q + term a1 q 3

/-- Exactly the cut blocks 16+12 and 4+16+8 of the pinned optimisation. -/
def factored (a0 a1 q0 q1 : E) : Fin 4 → E :=
  ![low a0 q0 * all4 a1 q0,
    low a0 q0 * first3 a1 q0 * q0^16 + low a0 q1 * (quarter * a1),
    low a0 q1 * all4 a1 q1 * q1^4,
    low a0 q1 * first2 a1 q1 * q1^20]

/-- One symbolic geometric block; no concrete field values are evaluated. -/
theorem libraBlock_eq_factored (alpha : Fin 10 → E) (a0 a1 : E) (j : Fin 4) :
    libraBlock alpha a0 a1 ⟨j.val, by have := j.isLt; omega⟩ =
      factored a0 a1 (alpha 8) (alpha 9) j := by
  rw [libraBlock, dualFold_twice]
  fin_cases j <;>
    norm_num [Fin.sum_univ_four, AspisR1.childIndex,
      R0P.SemSource.libraWeight, factored, low, all4, first3, first2, term] <;> ring


/-- The source libra_at contraction using the four optimised geometric blocks. -/
def factoredAt (r : List E) (alpha : Fin 10 → E) (a0 a1 : E) : E :=
  ∑ j : Fin 4, AspisFuture.StageD.eqw (RingHom.id E) r j.val *
    factored a0 a1 (alpha 8) (alpha 9) j

theorem libraAt_eq_factoredAt (r : List E) (alpha : Fin 10 → E) (a0 a1 : E) :
    libraAt r alpha a0 a1 = factoredAt r alpha a0 a1 := by
  unfold libraAt factoredAt
  simp_rw [libraBlock_eq_factored]

#print axioms libraBlock_eq_factored
#print axioms libraAt_eq_factoredAt
end AspisWeightsLibra
