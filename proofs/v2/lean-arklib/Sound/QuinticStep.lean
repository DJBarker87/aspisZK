import Sound.Field
import Mathlib.Tactic.Ring

namespace V2.Sound.Certificate

/-- Coefficients in increasing order. Products have degree at most eight,
so one substitution of X⁵ = X + 6 suffices. -/
structure Vec where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def mul (u v : Vec) : Vec :=
  let s := u.b*v.e + u.c*v.d + u.d*v.c + u.e*v.b
  let t := u.c*v.e + u.d*v.d + u.e*v.c
  let r := u.d*v.e + u.e*v.d
  let q := u.e*v.e
  ⟨(u.a*v.a + 6*s) % p,
   (u.a*v.b + u.b*v.a + s + 6*t) % p,
   (u.a*v.c + u.b*v.b + u.c*v.a + t + 6*r) % p,
   (u.a*v.d + u.b*v.c + u.c*v.b + u.d*v.a + r + 6*q) % p,
   (u.a*v.e + u.b*v.d + u.c*v.c + u.d*v.b + u.e*v.a + q) % p⟩

variable {K : Type} [Field K] (x : K)

def val (v : Vec) : K := v.a + v.b*x + v.c*x^2 + v.d*x^3 + v.e*x^4

def inc (v : Vec) : Vec := {v with a := v.a + 1}

theorem increase (v : Vec) : val x (inc v) = val x v + 1 := by
  simp only [val, inc, Nat.cast_add, Nat.cast_one]
  ring

def indet : Vec := ⟨0,1,0,0,0⟩

theorem start : x^(2^(0:ℕ) : ℕ) = val x indet := by simp [val, indet]

variable [CharP K p] (hx : x^5 = x+6)
include hx

theorem product (u v : Vec) : val x (mul u v) = val x u * val x v := by
  simp only [mul, val, ← CharP.cast_eq_mod K p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  symm
  calc
    _ = (u.a:K)*v.a + ((u.a:K)*v.b + (u.b:K)*v.a)*x +
        ((u.a:K)*v.c + (u.b:K)*v.b + (u.c:K)*v.a)*x^2 +
        ((u.a:K)*v.d + (u.b:K)*v.c + (u.c:K)*v.b + (u.d:K)*v.a)*x^3 +
        ((u.a:K)*v.e + (u.b:K)*v.d + (u.c:K)*v.c + (u.d:K)*v.b + (u.e:K)*v.a)*x^4 +
        x^5 * (((u.b:K)*v.e + (u.c:K)*v.d + (u.d:K)*v.c + (u.e:K)*v.b) +
          ((u.c:K)*v.e + (u.d:K)*v.d + (u.e:K)*v.c)*x +
          ((u.d:K)*v.e + (u.e:K)*v.d)*x^2 + (u.e:K)*v.e*x^3) := by ring
    _ = _ := by rw [hx]; ring

theorem square {n : ℕ} {u : Vec} (v : Vec) (prev : x^(2^n : ℕ) = val x u)
    (cell : mul u u = v) : x^(2^(n+1) : ℕ) = val x v := by
  rw [pow_succ, pow_mul, prev, sq, ← cell, product x hx]

theorem separate {u v : Vec} (a c : Vec)
    (left : x^(2^62 : ℕ) = val x u) (right : x^(2^32 : ℕ) = val x v)
    (lo : mul a v = c) (hi : mul a u = inc c) :
    x^(2^62 : ℕ) ≠ x^(2^32 : ℕ) := by
  intro eq
  have e : val x (inc c) = val x c := by
    rw [← hi, product x hx, ← left, eq, right, ← lo, product x hx]
  rw [increase] at e
  exact one_ne_zero (add_left_cancel (e.trans (add_zero _).symm))

#print axioms square
#print axioms separate
end V2.Sound.Certificate
