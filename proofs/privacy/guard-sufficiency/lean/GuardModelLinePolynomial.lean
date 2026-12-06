import GuardModelDefs
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Symbolic polynomial degree for the natural binary line basis. The
recursion is on its index; no concrete chart or rank is evaluated. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial

def linePolynomial {F : Type*} [Field F] (n : Nat) : Polynomial F :=
  if n=0 then 1 else (if n%2=0 then 1 else X) *
    (linePolynomial (n/2)).comp (C 2*X^2-1)
termination_by n

theorem linePolynomial_eval {F : Type*} [Field F] (n : Nat) (x : F) :
    (linePolynomial n).eval x=PTOP.ProtocolRecords.lineBasis n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [linePolynomial,PTOP.ProtocolRecords.lineBasis]
    by_cases hn : n=0
    · simp [hn]
    · rw [if_neg hn,if_neg hn,eval_mul,eval_comp]
      have he := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one]
      rw [he]
      by_cases hm : n%2=0 <;> simp [hm,pow_two,mul_assoc]

theorem linePolynomial_degree {F : Type*} [Field F] (h2 : (2:F)≠0) (n : Nat) :
    (linePolynomial (F:=F) n).degree=n := by
  have hcheb : (C (2:F)*X^2-1 : Polynomial F).degree=2 := by
    rw [degree_sub_eq_left_of_degree_lt]
    · exact degree_C_mul_X_pow 2 h2
    · rw [degree_one,degree_C_mul_X_pow 2 h2]
      norm_num
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [linePolynomial]
    by_cases hn : n=0
    · simp [hn]
    · rw [if_neg hn]
      have hcomp : ((linePolynomial (F:=F) (n/2)).comp (C 2*X^2-1)).degree =
          ((n/2)*2 : Nat) := by
        rw [degree_comp (by rw [hcheb]; norm_num),
          ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)),hcheb]
        norm_cast
      rw [degree_mul,hcomp]
      by_cases hm : n%2=0
      · rw [if_pos hm,degree_one,zero_add]
        norm_cast
        omega
      · rw [if_neg hm,degree_X]
        norm_cast
        omega

theorem lineBasis_four_mul {F : Type*} [Field F] (d : Nat) (x : F) :
    PTOP.ProtocolRecords.lineBasis (4*d) x =
      PTOP.ProtocolRecords.lineBasis d (2*(2*x*x-1)*(2*x*x-1)-1) := by
  by_cases hd : d=0
  · subst d
    have hz (y : F) : PTOP.ProtocolRecords.lineBasis 0 y = 1 := by
      rw [PTOP.ProtocolRecords.lineBasis,if_pos rfl]
    simp only [Nat.mul_zero,hz]
  · rw [PTOP.ProtocolRecords.lineBasis,if_neg (by omega : 4*d≠0),
      if_pos (by omega : 4*d%2=0),one_mul,show 4*d/2=2*d by omega]
    rw [PTOP.ProtocolRecords.lineBasis,if_neg (by omega : 2*d≠0),
      if_pos (by omega : 2*d%2=0),one_mul,show 2*d/2=d by omega]

#print axioms linePolynomial_eval
#print axioms linePolynomial_degree
#print axioms lineBasis_four_mul
end PTOP.GuardModel
