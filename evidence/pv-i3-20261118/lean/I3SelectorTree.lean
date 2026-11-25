import I3PointClaims
noncomputable section
namespace I3
open Polynomial
set_option linter.unusedSimpArgs false
variable {F : Type*} [CommRing F]

def selectorTree (p : Nat → F) : Nat → Nat → F
  | 0, r => if r=0 then 1 else 0
  | k+1, r => selectorTree p k (r/2)*(if r%2=0 then 1-p k else p k)

theorem selectorTree_eval (p : Nat → Polynomial F) (k r : Nat) (x : F) :
    (selectorTree p k r).eval x=selectorTree (fun i => (p i).eval x) k r := by
  induction k generalizing r with
  | zero => simp only [selectorTree]; split_ifs <;> simp
  | succ k ih =>
    simp only [selectorTree,Polynomial.eval_mul,ih]
    split_ifs <;> simp

theorem selectorTree_degree (p : Nat → Polynomial F) (d : Nat → Nat)
    (hp : ∀ i, (p i).natDegree≤d i) (k r : Nat) :
    (selectorTree p k r).natDegree≤∑ i ∈ Finset.range k, d i := by
  induction k generalizing r with
  | zero => simp only [selectorTree]; split_ifs <;> simp
  | succ k ih =>
    simp only [selectorTree]
    have hlast : (if r%2=0 then 1-p k else p k).natDegree≤d k := by
      split_ifs
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hp k))
      · exact hp k
    exact Polynomial.natDegree_mul_le.trans (by rw [Finset.sum_range_succ]; exact Nat.add_le_add (ih _) hlast)

theorem selectorTree_zero_outside (p : Nat → F) (k r : Nat) (hr : 2^k≤r) :
    selectorTree p k r=0 := by
  induction k generalizing r with
  | zero => simp only [pow_zero] at hr; simp [selectorTree,show r≠0 by omega]
  | succ k ih =>
    have hhalf : 2^k≤r/2 := by rw [pow_succ] at hr; omega
    rw [selectorTree,ih _ hhalf,zero_mul]

#print axioms selectorTree_eval
#print axioms selectorTree_degree
#print axioms selectorTree_zero_outside
end I3
