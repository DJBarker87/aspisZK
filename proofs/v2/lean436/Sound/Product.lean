import Sound.QueryBinding
import Mathlib.Data.Fin.VecNotation

open Polynomial Finset
open scoped Classical
noncomputable section
namespace V2.Sound.IOP

variable {B E K I J : Type} [Field B] [Field E] [Field K]

/-- Product of the primal and reversed dual cubics in one block. -/
def blockPoly (u w : Lane → K) : K[X] :=
  ofFn 7 ![u 0*w 0/4, (u 0*w 3+u 1*w 0)/4, (u 0*w 2+u 1*w 3+u 2*w 0)/4,
    (u 0*w 1+u 1*w 2+u 2*w 3+u 3*w 0)/4, (u 1*w 1+u 2*w 2+u 3*w 3)/4,
    (u 2*w 1+u 3*w 2)/4, u 3*w 1/4]

theorem block_in (four : (4 : K) ≠ 0) (u w : Lane → K) :
    foldIn (blockPoly u w) = dot u w := by
  unfold foldIn blockPoly dot
  rw [ofFn_coeff_eq_val_of_lt _ (by decide : 0 < 7),
    ofFn_coeff_eq_val_of_lt _ (by decide : 4 < 7)]
  simp [Lane,Fin.sum_univ_succ]
  field_simp
  ring

def productPoly [Fintype I] (u w : Block I K) :=
  ∑ i : I, blockPoly (fun j => u (i,j)) (fun j => w (i,j))

theorem product_in [Fintype I] (four : (4 : K) ≠ 0) (u w : Block I K) :
    foldIn (productPoly u w) = dot u w := by
  unfold dot
  rw [Fintype.sum_prod_type]
  unfold foldIn productPoly
  rw [finsetSum_coeff,finsetSum_coeff,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => block_in four (fun j => u (i,j)) (fun j => w (i,j))

theorem product_at [Fintype I] (a : K) (u w : Block I K) :
    (productPoly u w).eval a = dot (fold a u) (dual a w) := by
  unfold productPoly dot
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  simp [blockPoly,fold,dual,Lane,ofFn_eq_sum_monomial,
    eval_monomial,Fin.sum_univ_succ]
  ring

theorem fold_binding [Fintype I] {a : K} {u w : Block I K} {s : K[X]}
    (four : (4 : K) ≠ 0) {r : Polys K 469 6} (safe : ¬ cancel r a)
    (reg : Recorded r (s - productPoly u w))
    (h : s.eval a = dot (fold a u) (dual a w)) : foldIn s = dot u w := by
  rw [← product_at] at h
  rw [sub_eq_zero.mp (keep safe reg (by rw [eval_sub,h,sub_self])), product_in four]

#print axioms fold_binding
end V2.Sound.IOP
