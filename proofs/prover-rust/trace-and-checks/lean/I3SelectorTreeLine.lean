import I3SelectorTree
noncomputable section
namespace I3
open Polynomial
set_option linter.unusedSimpArgs false
variable {F : Type*} [CommRing F]

theorem selectorTree_congr (p q : Nat → F) (k r : Nat) (he : ∀ i, i<k → p i=q i) :
    selectorTree p k r=selectorTree q k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [selectorTree,selectorTree,ih (r/2) (by intro i hi; exact he i (by omega)),he k (by omega)]

theorem interval_indicator_sum (off n j : Nat) :
    (∑ i ∈ Finset.range n, if off+i=j then 1 else 0 : Nat)=if off≤j ∧ j<off+n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    split_ifs <;> omega

def selectorLine (base : Nat → F) (j i : Nat) : Polynomial F :=
  if i=j then X else C (base i)

theorem selectorTree_line_degree (base : Nat → F) (j off n r : Nat) :
    (selectorTree (fun i => selectorLine base j (off+i)) n r).natDegree≤
      if off≤j ∧ j<off+n then 1 else 0 := by
  have h := selectorTree_degree (fun i => selectorLine base j (off+i)) (fun i => if off+i=j then 1 else 0)
    (by
      intro i
      by_cases he : off+i=j
      · simp only [selectorLine,he,↓reduceIte]
        exact Polynomial.natDegree_X_le
      · simp only [selectorLine,he,↓reduceIte,Polynomial.natDegree_C,le_refl]) n r
  rwa [interval_indicator_sum] at h

#print axioms selectorTree_congr
#print axioms interval_indicator_sum
#print axioms selectorTree_line_degree
end I3
