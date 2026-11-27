import AspisSemBRangeSum
set_option autoImplicit false
namespace AspisRefine.Semantic
open AspisV8R15.ExactTowerBase
open scoped BigOperators

/-- Symbolic regrouping of a sparse scatter, independent of registry size. -/
theorem semB_finite_scatter {α β γ : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (key : α → β) (group : β → γ) (g : γ) (value : α → QM31Exact) (low : β → QM31Exact) :
    (∑ c : β, if group c=g then (∑ i : α, if key i=c then value i else 0)*low c else 0)=
      ∑ i : α, if group (key i)=g then value i*low (key i) else 0 := by
  have dist (c : β) :
      (if group c=g then (∑ i : α, if key i=c then value i else 0)*low c else 0)=
        ∑ i : α, if key i=c then (if group c=g then value i*low c else 0) else 0 := by
    by_cases h : group c=g
    · simp only [if_pos h,Finset.sum_mul,ite_mul,zero_mul]
    · simp only [if_neg h,ite_self,Finset.sum_const_zero]
  simp_rw [dist]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    (∑ c : β, if key i=c then (if group c=g then value i*low c else 0) else 0)=
        (if key i=key i then (if group (key i)=g then value i*low (key i) else 0) else 0) := by
      apply Finset.sum_eq_single (key i)
      · intro c hc hn; rw [if_neg (Ne.symm hn)]
      · simp
    _=_ := by simp only [ite_true]

#check semB_finite_scatter
#print axioms semB_finite_scatter
end AspisRefine.Semantic
