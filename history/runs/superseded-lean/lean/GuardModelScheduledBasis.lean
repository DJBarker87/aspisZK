import GuardModelScheduledPolynomial

/-! Distinct nodes and exact polynomial degrees supply scheduled charts.
The pivots are Mathlib's normalized prefix Lagrange polynomials. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.EndLink
attribute [local instance] Classical.propDecidable Classical.decEq

theorem scheduled_of_polynomial_degrees {k : Type*} [Field k] {n : Nat}
    (x : Fin n → k) (hx : Function.Injective x) (col : Fin n → Polynomial k)
    (hd : ∀ d, (col d).degree=d.val) :
    scheduledChart (fun d j => (col d).eval (x j)) := by
  apply scheduled_polynomial_chart x hx col
    (fun d => Lagrange.basis (Finset.Iic d) x d)
  · intro d; exact (hd d).le
  · intro d
    have hp : col d ≠ 0 := by
      intro h
      have he := hd d
      rw [h,degree_zero] at he
      exact WithBot.bot_ne_coe he
    have hnat : (col d).natDegree=d.val := natDegree_eq_of_degree_eq_some (hd d)
    rw [←hnat,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  · intro d
    have he := Lagrange.degree_basis (s:=Finset.Iic d) (v:=x) (i:=d)
      hx.injOn (Finset.mem_Iic.mpr le_rfl)
    simpa only [Fin.card_Iic,Nat.add_sub_cancel_right] using he.le
  · intro d
    exact Lagrange.eval_basis_self hx.injOn (Finset.mem_Iic.mpr le_rfl)
  · intro d j hj
    exact Lagrange.eval_basis_of_ne (Ne.symm (ne_of_lt hj)) (Finset.mem_Iic.mpr hj.le)

theorem smallest_polynomial_chart :
    scheduledChart (fun (_ _ : Fin 1) => (1:ZMod 3)) := by
  have h := scheduled_of_polynomial_degrees (fun _ : Fin 1 => (0:ZMod 3))
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => (1:Polynomial (ZMod 3))) (by
      intro d
      have hd : d=0 := Subsingleton.elim _ _
      subst d
      simp)
  simpa only [eval_one] using h

#print axioms scheduled_of_polynomial_degrees
#print axioms smallest_polynomial_chart
end PTOP.GuardModel
