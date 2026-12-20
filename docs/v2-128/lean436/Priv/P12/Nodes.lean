import Priv.P12.Degree

noncomputable section
namespace V2.ZK.Concrete.Fibre.Four
open Sound Sound.RO Honest.Trial Dependence MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable (p : Points)
attribute [local irreducible] column W L
theorem nodeEntry (i : Fin 416) (j : Fin 744) :
    Entry (fun x => maskMatrix (atNodes p x) i j) := by
  simp only [maskMatrix]
  split
  · exact weightEntry p _ _
  · obtain ⟨z,g,d,v⟩ := foldedEntry p ((i.val-92)/2) (column (fun t => !selected t) j.val)
    refine ⟨component (i.val%2) z,g,d,fun x => ?_⟩
    simp only [← componentValue,v]
    exact map_smul ((component (i.val%2)).restrictScalars M) _ _

variable (π : Equiv.Perm (Fin 21))
def reindex (i : Fin 416) : Fin 416 :=
  if i.val < 92 then ⟨shift π 8 i,rowBound π _ _ _ (by decide) i.isLt⟩
  else ⟨92+2*shift π 64 ((i.val-92)/2)+i.val%2,by
    have := rowBound π 64 ((i.val-92)/2) 162 (by decide) (by omega)
    omega⟩

local notation "s" => atNodes p (p.node ∘ π)
theorem move (i : Fin 416) (j : Fin 744) :
    maskMatrix s i j = maskMatrix p (reindex π i) j := by
  by_cases h : i.val < 92
  · simp only [maskMatrix,reindex,if_pos h,if_pos (rowBound π 8 _ 92 (by decide) h),
      moveW π p _ _ h]
  · let k := shift π 64 ((i.val-92)/2)
    have h₁ : ¬(92+2*k+i.val%2 < 92) := by omega
    have h₂ : (92+2*k+i.val%2-92)/2 = k := by omega
    have h₃ : (92+2*k+i.val%2)%2 = i.val%2 := by omega
    unfold k at h₁ h₂ h₃
    simp only [maskMatrix,reindex,if_neg h,if_neg h₁,h₂,h₃,moveL]

def allFour (u : Points) := minors u ∧ Minor (maskMatrix u) 319

theorem reorder (h : allFour s) : allFour p :=
  ⟨transfer π p h.1,moveMinor _ (move p π) h.2⟩

theorem testNodes (u : Nodes) (h : allFour (atNodes p u)) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 188190 ∧
      ∀ x, eval x f ≠ 0 → allFour (atNodes p x) := by
  obtain ⟨g,hg,dg,eg⟩ := Honest.Trial.polynomial p u h.1
  obtain ⟨b,hb,db,eb⟩ := witness (fun x => maskMatrix (atNodes p x)) (nodeEntry p) u h.2
  refine ⟨g*b,mul_ne_zero hg hb,(totalDegree_mul _ _).trans (Nat.add_le_add dg db),?_⟩
  intro x hx
  rw [map_mul] at hx
  obtain ⟨a,d⟩ := mul_ne_zero_iff.mp hx
  exact ⟨eg _ a,eb _ d⟩

#print axioms nodeEntry
#print axioms move
#print axioms reorder
#print axioms testNodes
end V2.ZK.Concrete.Fibre.Four
