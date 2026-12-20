import Priv.P9.Channels

noncomputable section
namespace V2.ZK.Concrete.Dependence
open Sound Finset
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def tap (w : ℕ → G) (t d : ℕ) : G :=
  if t ≤ d ∧ d < t+4 then w ((t+8-d)%4)/4 else 0

def dualAt (w : ℕ → G) (x : G) : G :=
  (∑ h ∈ range 4, w h * x^((4-h)%4))/4

theorem boundary (w : ℕ → G) (t : ℕ) (ht : t < 4) :
    tap w t 0 + tap w t 4 = w t / 4 := by
  interval_cases t <;> norm_num [tap]

theorem specialise (w : ℕ → G) (x : G) (t : ℕ) (ht : t < 4) :
    ∑ d ∈ range 7, x^d * tap w t d = x^t * dualAt w x := by
  interval_cases t <;> norm_num [sum_range_succ,tap,dualAt] <;> ring

def C (d : ℕ) := 240+2*d
def E (d : ℕ) := 241+2*d
variable (p : Points)
local notation "v" => Matrix.col (unrestricted p)
def w₀ (j h : ℕ) := dualWeight p (4*(j/4)+h)
def w₁ (j h : ℕ) := dual p (4*(j/16)+h)

theorem cEntry (j : Fin 1024) (d : ℕ) (hd : d < 7) :
    read (C d) (v j) = tap (w₀ p j) (j.val%4) d := by
  unfold C
  rw [high p j _ (by omega) (by omega),L,if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show (240+2*d-92-148)/2 = d by omega]
  rfl

theorem eEntry (j : Fin 1024) (d : ℕ) (hd : d < 7) :
    read (E d) (v j) = p.alpha^(j.val%4) * tap (w₁ p j) (j.val/4%4) d := by
  unfold E
  rw [high p j _ (by omega) (by omega),L,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),show (241+2*d-92-148)/2 = d by omega,Nat.div_div_eq_div_mul]
  unfold tap w₁
  split
  · rw [mul_div_assoc]
  · rw [mul_zero]

theorem cValue (j : Fin 1024) :
    dot 7 (p.alpha ^ ·) C (v j) = p.alpha^(j.val%4) * dual p (j.val/4) := by
  rw [applyDot]
  refine Eq.trans (sum_congr rfl (fun d hd => congrArg (p.alpha^d * ·)
    (cEntry p j d (mem_range.mp hd)))) ?_
  exact specialise (w₀ p j) p.alpha _ (by omega)

theorem eValue (j : Fin 1024) :
    dot 7 (p.beta ^ ·) E (v j) =
      p.alpha^(j.val%4) * (p.beta^(j.val/4%4) * dualAt (w₁ p j) p.beta) := by
  rw [applyDot,← specialise _ _ _ (by omega),mul_sum]
  refine sum_congr rfl ?_
  intro d hd
  rw [eEntry p j _ (mem_range.mp hd),mul_left_comm]

theorem firstBoundary (y : U p) :
    read (C 0) y.val + read (C 4) y.val =
      (dot 8 ((algebraMap F G p.kappa) ^ ·) id y.val) / 4 := by
  suffices h : (read (C 0)+read (C 4)) y.val =
      ((4:G)⁻¹ • dot 8 ((algebraMap F G p.kappa) ^ ·) id) y.val by
    simpa only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  apply lift
  intro j
  rw [LinearMap.add_apply,cEntry _ _ _ (by decide),cEntry _ _ _ (by decide),
    boundary _ _ (by omega),LinearMap.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  unfold w₀
  rw [show 4*(j.val/4)+j.val%4 = j.val by omega,dualWeight,map_sum,applyDot]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [id,low p j _ (by have := mem_range.mp hd; omega),map_mul,map_pow]

theorem secondBoundary (y : U p) :
    read (E 0) y.val + read (E 4) y.val = (dot 7 (p.alpha ^ ·) C y.val) / 4 := by
  suffices h : (read (E 0)+read (E 4)) y.val = ((4:G)⁻¹ • dot 7 (p.alpha ^ ·) C) y.val by
    simpa only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  apply lift
  intro j
  rw [LinearMap.add_apply,eEntry _ _ _ (by decide),eEntry _ _ _ (by decide),
    ← mul_add,boundary _ _ (by omega),LinearMap.smul_apply,smul_eq_mul,cValue]
  unfold w₁
  rw [show 4*(j.val/16)+j.val/4%4 = j.val/4 by omega]
  ring

def lastDual (i : ℕ) := dualAt (fun h => dual p (4*i+h)) p.beta

theorem finalEvaluation (y : U p) :
    dot 7 (p.beta ^ ·) E y.val = dot 64 (lastDual p) msg y.val := by
  apply lift
  intro j
  rw [eValue,isolated (by omega : j.val/16 < 64) _ msg _ _ (finalEntry p j)]
  unfold lastDual w₁
  ring

#print axioms specialise
#print axioms firstBoundary
#print axioms secondBoundary
#print axioms finalEvaluation
end V2.ZK.Concrete.Dependence
