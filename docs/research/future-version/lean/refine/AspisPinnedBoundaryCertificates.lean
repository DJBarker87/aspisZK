import AspisPinnedArithmeticCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower

theorem sum_step {K : Type} [AddMonoid K] (c a b : K) (cs : List K)
    (tail : cs.sum = a) (cell : c+a = b) : (c::cs).sum = b := by
  rw [List.sum_cons,tail,cell]

theorem horner_one {K : Type} [Semiring K] (cs : List K) : horner (1 : K) cs = cs.sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [horner,ih,one_mul,List.sum_cons]

theorem polynomial_zero {n : Nat} (c : Fin (n+1) → WideExact) :
    (AspisR1.OpeningPolynomialView.polynomial c).eval 0 = c 0 := by
  rw [polynomial_eval,List.ofFn_succ,horner,zero_mul,add_zero]

theorem polynomial_one {n : Nat} (c : Fin n → WideExact) :
    (AspisR1.OpeningPolynomialView.polynomial c).eval 1 = (List.ofFn c).sum := by
  rw [polynomial_eval,horner_one]

#print axioms sum_step
#print axioms horner_one
#print axioms polynomial_zero
#print axioms polynomial_one
end AspisRefine.PinnedArithmetic
