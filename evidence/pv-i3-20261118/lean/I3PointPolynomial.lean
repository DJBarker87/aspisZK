import I3MLEPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Polynomial
variable {F : Type*} [Field F]
set_option linter.unusedSimpArgs false

def carryPolynomial (p : Fin 10 → Polynomial F) (i : Fin 10) : Polynomial F :=
  ∏ k : Fin 10, if i.val<k.val then p k else 1

def successorPolynomial (p : Fin 10 → Polynomial F) (i : Fin 10) : Polynomial F :=
  p i+carryPolynomial p i-2*(p i*carryPolynomial p i)

def xorPolynomial (p : Fin 10 → Polynomial F) (i : Fin 10) : Polynomial F :=
  if i.val=6 ∨ i.val=7 then 1-p i else p i

theorem carryPolynomial_degree (base : Fin 10 → F) (j i : Fin 10) :
    (carryPolynomial (coordinatePolynomial base j) i).natDegree ≤ if i.val<j.val then 1 else 0 := by
  unfold carryPolynomial
  by_cases hij : i.val<j.val
  · rw [ite_eq_left hij]
    apply (Polynomial.natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ k : Fin 10, (if k=j then 1 else 0 : Nat) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hik : i.val<k.val
        · simpa only [ite_eq_left hik] using coordinatePolynomial_degree base j k
        · simp only [ite_eq_right hik,Polynomial.natDegree_one]
          split_ifs <;> omega
      _ = 1 := by simp
  · rw [ite_eq_right hij]
    apply (Polynomial.natDegree_prod_le _ _).trans
    have hz : ∀ k : Fin 10,
        (if i.val<k.val then coordinatePolynomial base j k else 1).natDegree=0 := by
      intro k
      by_cases hik : i.val<k.val
      · have hkj : k≠j := by intro h; subst k; exact hij hik
        simp only [ite_eq_left hik,coordinatePolynomial,ite_eq_right hkj,Polynomial.natDegree_C]
      · simp only [ite_eq_right hik,Polynomial.natDegree_one]
    simp only [hz,Finset.sum_const_zero,le_refl]

theorem successorPolynomial_degree (base : Fin 10 → F) (j i : Fin 10) :
    (successorPolynomial (coordinatePolynomial base j) i).natDegree ≤
      if i.val≤j.val then 1 else 0 := by
  have hl := coordinatePolynomial_degree base j i
  have hc := carryPolynomial_degree base j i
  have hbudget : (if i=j then 1 else 0 : Nat)+(if i.val<j.val then 1 else 0) =
      if i.val≤j.val then 1 else 0 := by
    by_cases he : i=j
    · subst i; simp
    · have hev : i.val≠j.val := by intro h; exact he (Fin.ext h)
      split_ifs <;> omega
  have hmul := Polynomial.natDegree_mul_le (p:=coordinatePolynomial base j i)
    (q:=carryPolynomial (coordinatePolynomial base j) i)
  have hp : ((coordinatePolynomial base j i)*carryPolynomial (coordinatePolynomial base j) i).natDegree ≤
      if i.val≤j.val then 1 else 0 := by omega
  have htwo : (2 : Polynomial F).natDegree=0 := by change (C (2:F)).natDegree=0; simp
  have ht := Polynomial.natDegree_mul_le (p:=(2 : Polynomial F))
    (q:=coordinatePolynomial base j i*carryPolynomial (coordinatePolynomial base j) i)
  have hadd := Polynomial.natDegree_add_le (coordinatePolynomial base j i)
    (carryPolynomial (coordinatePolynomial base j) i)
  unfold successorPolynomial
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le <;> omega

theorem xorPolynomial_degree (base : Fin 10 → F) (j i : Fin 10) :
    (xorPolynomial (coordinatePolynomial base j) i).natDegree ≤ if i=j then 1 else 0 := by
  unfold xorPolynomial
  by_cases hsel : i.val=6 ∨ i.val=7
  · rw [ite_eq_left hsel]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by simpa only [Polynomial.natDegree_one] using (Nat.zero_le (if i=j then 1 else 0)))
        (coordinatePolynomial_degree base j i))
  · rw [ite_eq_right hsel]
    exact coordinatePolynomial_degree base j i

theorem count_le_sum (n k : Nat) :
    (∑ i ∈ Finset.range n, if i≤k then 1 else 0 : Nat)=min n (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    split_ifs <;> omega

theorem mle_successor_degree (table : Nat → F) (base : Fin 10 → F) (j : Fin 10) :
    (mlePolynomial table (successorPolynomial (coordinatePolynomial base j))).natDegree ≤ j.val+1 := by
  have hd := mlePolynomial_degree table (successorPolynomial (coordinatePolynomial base j))
    (fun i => if i.val≤j.val then 1 else 0) (successorPolynomial_degree base j)
  have hs : (∑ i : Fin 10, if i.val≤j.val then 1 else 0 : Nat)=j.val+1 := by
    change (∑ i : Fin 10, (fun k : Nat => (if k≤j.val then 1 else 0 : Nat)) i.val)=_
    rw [Fin.sum_univ_eq_sum_range (fun k : Nat => (if k≤j.val then 1 else 0 : Nat)) 10,count_le_sum]
    omega
  rwa [hs] at hd

theorem mle_xor_degree (table : Nat → F) (base : Fin 10 → F) (j : Fin 10) :
    (mlePolynomial table (xorPolynomial (coordinatePolynomial base j))).natDegree ≤ 1 := by
  have h := mlePolynomial_degree table (xorPolynomial (coordinatePolynomial base j))
    (fun i => if i=j then 1 else 0) (xorPolynomial_degree base j)
  simpa using h

#print axioms carryPolynomial_degree
#print axioms successorPolynomial_degree
#print axioms xorPolynomial_degree
#print axioms count_le_sum
#print axioms mle_successor_degree
#print axioms mle_xor_degree
end I3
