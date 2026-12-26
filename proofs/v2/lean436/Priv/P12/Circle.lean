import Priv.P12.Parameters

noncomputable section
namespace V2.ZK.Packed.Eval.Five
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "p" => Base.sample Packed.vector

def den (j : ℕ) := one + mul (param j) (param j)
def inverse (j : ℕ) : Q :=
  if j = 0 then (146426313,1722282448,757424480,464321155,671768013)
  else if j = 1 then (955748760,1651806628,1154165029,629375087,1721638099)
  else (1773018801,983068764,741584215,27585711,1851544942)

theorem inverse_ok (i : Fin 3) : mul (den i) (inverse i) = one := by
  fin_cases i <;> decide +kernel

theorem den_eq (i : Fin 3) : inj (den i) = 1 + ((p).t i)^2 := by
  rw [den,plus,unit,times,tt,pow_two]

theorem inv_eq (i : Fin 3) : inj (inverse i) = (1 + ((p).t i)^2)⁻¹ := by
  have h := congrArg inj (inverse_ok i)
  rw [times,den_eq,unit] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

def sq (u : Q) : ℕ → Q
  | 0 => u
  | n+1 => mul (sq u n) (sq u n)

theorem sq_eq (u : Q) (n : ℕ) : inj (sq u n) = inj u ^ (2^n) := by
  induction n with
  | zero => simp [sq]
  | succ n ih => rw [sq,times,ih,pow_succ,pow_mul,pow_two]

def stepQ (u : Q) : ℕ → Q
  | 0 => u
  | n+1 => let v := stepQ u n
           mul v v + mul v v - one

theorem step_eq (u : Q) (n : ℕ) :
    inj (stepQ u n) = (fun z : F => 2*z^2-1)^[n] (inj u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stepQ,minus,plus,times,unit,ih,Function.iterate_succ_apply',pow_two,two_mul]

def lineQ (u : Q) (j : ℕ) :=
  prodQ (fun k => if j.testBit k then stepQ u k else one) 9

theorem line_eq (u : Q) (j : ℕ) : inj (lineQ u j) = line (inj u) j 9 := by
  simp only [lineQ,prod_eq,apply_ite inj,step_eq,unit,line]

def lateQ (r j : ℕ) :=
  let i := (r-4)%3
  let t := param i
  let a := mul (one - mul t t) (inverse i)
  let b := mul (t+t) (inverse i)
  mul (sq (den i) 9) (mul (lineQ a (j/2)) (if j%2 = 0 then one else b))

theorem lateQ_eq (r j : ℕ) (lo : 4 ≤ r) (hi : r < 7) :
    scale p (r+1) * weights p r j = inj (lateQ r j) := by
  let i : Fin 3 := ⟨(r-4)%3,by omega⟩
  have d : inj (den ((r-4)%3)) = 1+((p).t i)^2 := den_eq i
  have v : inj (inverse ((r-4)%3)) = (1+((p).t i)^2)⁻¹ := inv_eq i
  have t : inj (param ((r-4)%3)) = (p).t i := (tt i).symm
  simp only [scale,if_pos (by omega : 5 ≤ r+1 ∧ r+1 < 8),Nat.add_sub_cancel,Circle.den,
    weights,if_neg (by omega : ¬r < 3),if_neg (by omega : r ≠ 3),lateQ,times,sq_eq,line_eq,
    apply_ite inj,unit,plus,minus,d,v,t,div_eq_mul_inv,pow_two,two_mul]
  rfl

#print axioms inverse_ok
#print axioms inv_eq
#print axioms step_eq
#print axioms lateQ_eq
end V2.ZK.Packed.Eval.Five
