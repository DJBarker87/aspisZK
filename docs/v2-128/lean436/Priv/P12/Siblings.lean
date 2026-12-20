import Priv.P12.Leaves
import Priv.P9.Order

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Honest Trial.Domain
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def nextX (x : M) := 2*x^2-1

attribute [local irreducible] power rev
theorem twice (n : ℕ) : nextX (power n).1 = (power (2*n)).1 := by
  rw [two_mul,powerAdd]
  have h := onCircle n
  unfold unit at h
  simp only [nextX,mul]
  linear_combination h

theorem periodic (n k : ℕ) : power (k*2^31+n) = power n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_right_comm, powerAdd,full,ih]
    simp [mul]

theorem fourth (j : Line₁) :
    nextX (nextX (node j)) = (power (1024 + 4096*rev 19 j.1.val)).1 := by
  rw [double,twice,twice]
  have eq : (Exchange.line j).val / 2^2 = j.1.val := by
    simp [Exchange.line,finProdFinEquiv]; omega
  rw [revAdd 2 19,eq]
  rw [show 2*(2*(2*(128+512*(rev 2 (Exchange.line j).val*2^19+rev 19 j.1.val)))) =
    rev 2 (Exchange.line j).val*2^31 + (1024+4096*rev 19 j.1.val) by ring,periodic]

theorem siblingLine (x y : M) (h : nextX (nextX x) = nextX (nextX y)) (i : ℕ) :
    Concrete.line x (4*i) 8 = Concrete.line y (4*i) 8 := by
  unfold Concrete.line
  apply Finset.prod_congr rfl
  intro k _
  split
  next hk =>
    have a : 2 ≤ k := by
      have t := Nat.testBit_two_pow_mul (i := 2) (a := i) (j := k)
      change (4*i).testBit k = _ at t
      rw [t,Bool.and_eq_true] at hk
      exact of_decide_eq_true hk.1
    rw [show k = k-2+2 by omega,Function.iterate_add_apply,Function.iterate_add_apply]
    exact congrArg (nextX^[k-2]) h
  · rfl

#print axioms periodic
#print axioms fourth
#print axioms siblingLine
end V2.ZK.Campaign.Seeded.Online.Wire
