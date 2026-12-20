import Priv.P9.Order

noncomputable section
namespace V2.ZK.Honest.Trial.Domain
open V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete
attribute [local irreducible] power

theorem revBound (n u : ℕ) : rev n u < 2^n := by
  induction n generalizing u with
  | zero => simp [rev]
  | succ n ih =>
    rw [rev,pow_succ]
    have h := ih (u/2)
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with e|e <;> rw [e] <;> omega

theorem revInj (n u v : ℕ) (hu : u < 2^n) (hv : v < 2^n) (e : rev n u = rev n v) :
    u = v := by
  induction n generalizing u v with
  | zero => omega
  | succ n ih =>
    rw [rev,rev] at e
    rw [pow_succ] at hu hv
    have l := revBound n (u/2)
    have r := revBound n (v/2)
    have step := ih (u/2) (v/2) (by omega) (by omega)
    rcases (show u%2 = 0 ∨ u%2 = 1 by omega) with a|a <;>
      rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with b|b <;>
      rw [a,b] at e <;> omega

theorem inv (i : ℕ) : mul (power i) ((power i).1,-(power i).2) = (1,0) := by
  have h := onCircle i
  unfold unit at h
  apply Prod.ext <;> simp only [mul]
  · linear_combination h
  · ring

theorem exponents (i j : ℕ) (hi : i < 2^31) (hj : j < 2^31)
    (eq : power i = power j) : i = j := by
  have e : power (i+(2^31-j)) = (1,0) := by
    rw [powerAdd,eq,← powerAdd,Nat.add_sub_of_le hj.le,full]
  obtain ⟨k,hk⟩ := period _ e
  omega

theorem cosines (u v : ℕ) (hu : u < 2^21) (hv : v < 2^21)
    (eq : (power (2*(128+512*u))).1 = (power (2*(128+512*v))).1) : u = v := by
  let i := 2*(128+512*u)
  let j := 2*(128+512*v)
  change (power i).1 = (power j).1 at eq
  have s := onCircle i
  have t := onCircle j
  unfold unit at s t
  rw [eq] at s
  have sq := add_left_cancel (s.trans t.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · have z := exponents i j (by unfold i; omega) (by unfold j; omega) (Prod.ext eq e)
    unfold i j at z
    omega
  · have z : power (j+i) = (1,0) := by
      rw [powerAdd,show power i = ((power j).1,-(power j).2) from Prod.ext eq e]
      exact inv j
    obtain ⟨k,hk⟩ := period _ z
    unfold i j at hk
    omega

attribute [local irreducible] rev
theorem injective : Function.Injective node := by
  intro i j eq
  rw [double,double] at eq
  exact Exchange.line.injective (Fin.ext (revInj 21 _ _ (Exchange.line i).isLt
    (Exchange.line j).isLt (cosines _ _ (revBound _ _) (revBound _ _) eq)))

#print axioms revInj
#print axioms exponents
#print axioms cosines
#print axioms injective
end V2.ZK.Honest.Trial.Domain
