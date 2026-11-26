import GuardModelPolynomialClosure
import GuardBridgeEarlyDActual2

/-! G1 D-side degree, with arbitrary coefficient map and arbitrary source
column. Uses a coordinate polynomial and symbolic cube summation. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.EarlyRows
open PTOP.GuardBridgeEarlyDActual2
open scoped BigOperators

 def coordinatePolynomial {F : Type*} [Field F] (x s : List F) (j : Nat) : Polynomial F :=
  if j<x.length then C (x.getD j 0)
  else if j=x.length then X else C (s.getD (j-x.length-1) 0)

 theorem coordinatePolynomial_eval {F : Type*} [Field F]
    (x s : List F) (j : Nat) (t : F) :
    (coordinatePolynomial x s j).eval t = (x++t::s).getD j 0 := by
  unfold coordinatePolynomial
  split_ifs with hj he
  · simp [List.getD,List.getElem?_append,hj]
  · subst j
    simp [List.getD,List.getElem?_append]
  · rw [getD_after_current x s t x.length j rfl (by omega)]
    simp

 theorem coordinatePolynomial_degree {F : Type*} [Field F]
    (x s : List F) (j : Nat) : (coordinatePolynomial x s j).natDegree ≤ 1 := by
  unfold coordinatePolynomial
  split_ifs <;> simp

 def extraPolynomial {F : Type*} [Field F] (v : Fin 56 → F)
    (x s : List F) (j k : Nat) : Polynomial F :=
  ∑ i : Fin 28, (C (v ⟨i.val,by omega⟩)*(coordinatePolynomial x s j)^i.val+
    C (v ⟨28+i.val,by omega⟩)*(coordinatePolynomial x s k)^i.val)

 theorem coordinatePower_degree {F : Type*} [Field F]
    (a : F) (x s : List F) (j : Nat) (i : Fin 28) :
    (C a*(coordinatePolynomial x s j)^i.val).natDegree ≤ 27 := by
  have hc := coordinatePolynomial_degree x s j
  have hp := Polynomial.natDegree_pow_le (p:=coordinatePolynomial x s j) (n:=i.val)
  have hm := Polynomial.natDegree_mul_le (p:=C a) (q:=(coordinatePolynomial x s j)^i.val)
  simp only [Polynomial.natDegree_C,zero_add] at hm
  have hh : i.val*(coordinatePolynomial x s j).natDegree ≤ i.val*1 :=
    Nat.mul_le_mul_left i.val hc
  omega

 theorem extraPolynomial_degree {F : Type*} [Field F]
    (v : Fin 56 → F) (x s : List F) (j k : Nat) :
    (extraPolynomial v x s j k).natDegree < 28 := by
  apply lt_of_le_of_lt (show (extraPolynomial v x s j k).natDegree ≤ 27 from ?_) (by omega)
  unfold extraPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (coordinatePower_degree _ x s j i) (coordinatePower_degree _ x s k i))

 theorem extraPolynomial_eval {F : Type*} [Field F] {n : Nat}
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (C : Column F n)
    (x s : List F) (j k : Nat) (t : F) :
    (extraPolynomial (dc C) x s j k).eval t =
      extraL dc ((x++t::s).getD j 0) ((x++t::s).getD k 0) C := by
  rw [extraPolynomial,PTOP.GuardBridgeEarlyDRounds2.eval_finset_sum]
  simp [extraL,coordinatePolynomial_eval]

 theorem prefixDegree_extra {F : Type*} [Field F] {n : Nat}
    (dc : Column F n →ₗ[F] (Fin 56 → F)) (C : Column F n)
    (j k : Nat) :
    PrefixDegree n (fun x => extraL dc (x.getD j 0) (x.getD k 0) C) := by
  intro x q hx
  apply cube_polynomial q
  intro s
  exact ⟨extraPolynomial (dc C) x s j k,extraPolynomial_degree _ x s j k,
    extraPolynomial_eval dc C x s j k⟩

#print axioms coordinatePolynomial_eval
#print axioms coordinatePolynomial_degree
#print axioms extraPolynomial_degree
#print axioms extraPolynomial_eval
#print axioms prefixDegree_extra
end PTOP.GuardModel
