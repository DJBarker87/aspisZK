import AspisSemanticSelectedMask
import AspisSemanticMaskSparsity
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators

/-- Only 27 symbolic coefficients: no concrete field computation or recurrence
normalization is used to identify Horner evaluation with the polynomial. -/
theorem maskHorner_sum (f : Fin 27 → QM31Exact) (x : QM31Exact) :
    maskHorner f x = ∑ e : Fin 27, x^e.val * f e := by
  simp [maskHorner,List.ofFn_succ,Fin.sum_univ_succ]
  ring

/-- Summing a single overwrite at a previously zero coordinate. -/
theorem coefficient_sum_write (f : Fin 27 → QM31Exact) (w : Fin 27 → QM31Exact)
    (j : Fin 27) (v : QM31Exact) (hz : f j = 0) :
    (∑ e, w e * (if e=j then v else f e)) = (∑ e, w e * f e) + w j * v := by
  have h (e : Fin 27) : w e * (if e=j then v else f e) =
      w e * f e + if e=j then w j*v else 0 := by
    by_cases he : e=j
    · subst e; simp [hz]
    · simp [he]
  simp only [h,Finset.sum_add_distrib]
  simp

/-- Disjoint writes contribute exactly their weighted sum. -/
theorem scatterApply_sum (terms : List (Fin 27 × QM31Exact))
    (f w : Fin 27 → QM31Exact)
    (hd : terms.Pairwise (fun a b => a.1 ≠ b.1))
    (hz : ∀ t ∈ terms, f t.1 = 0) :
    (∑ e, w e * scatterApply terms f e) = (∑ e, w e * f e) +
      (terms.map (fun t => w t.1 * t.2)).sum := by
  induction terms generalizing f with
  | nil => simp [scatterApply]
  | cons t ts ih =>
    obtain ⟨hne,hpair⟩ := List.pairwise_cons.mp hd
    have hz' : ∀ u ∈ ts, (if u.1=t.1 then t.2 else f u.1) = 0 := by
      intro u hu
      rw [if_neg (Ne.symm (hne u hu))]
      exact hz u (List.mem_cons_of_mem _ hu)
    change (∑ e, w e * scatterApply ts (fun e => if e=t.1 then t.2 else f e) e) = _
    rw [ih _ hpair hz', coefficient_sum_write f w t.1 t.2 (hz t (by simp))]
    simp only [List.map_cons,List.sum_cons]
    ring

#print axioms maskHorner_sum
#print axioms coefficient_sum_write
#print axioms scatterApply_sum
end AspisRefine.Semantic
