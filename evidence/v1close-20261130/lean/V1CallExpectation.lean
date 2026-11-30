import CallLaw31V

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.CallLawPivot PTOP.ComposeTerminal31P
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Retry composition by expectations, allowing a full publication type with
no artificial Fintype instance. Each attempt supplies its finite expectation. -/
def callExpectation {O : Type} (attempt : Nat → (O → ℚ) → ℚ) (retry : O → Prop) :
    (n k : Nat) → (PTOP.CallLawPivot.Publication O n → ℚ) → ℚ
  | 0,_,test => test none
  | n+1,k,test => attempt k (fun o => if retry o then
      callExpectation attempt retry n (k+1) (fun z => test (z.map (fun p => (p.1.succ,p.2))))
    else test (some (0,o)))

theorem expect_callLaw_succ {O : Type} [Fintype O] (v : Nat → O → ℚ) (retry : O → Prop)
    (n k : Nat) (test : PTOP.CallLawPivot.Publication O (n+1) → ℚ) :
    expect (callLaw31 v retry (n+1) k) test =
      (∑ o, if retry o then 0 else v k o * test (some (0,o))) +
      rho (v k) retry * expect (callLaw31 v retry n (k+1))
        (fun z => test (z.map (fun p => (p.1.succ,p.2)))) := by
  unfold expect
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_succ,callLaw31,
    Fin.cases_zero,Fin.cases_succ,Option.map_none,Option.map_some,ite_mul,zero_mul]
  simp only [Finset.mul_sum,mul_add,mul_assoc]
  ring

/-- Pure scalar step, with the recursive tail kept as a rational parameter. -/
theorem expect_retry_split {O : Type} [Fintype O] (v : O → ℚ) (retry : O → Prop)
    (tail : ℚ) (test : O → ℚ) :
    (∑ o, if retry o then 0 else v o * test o) + rho v retry * tail =
      expect v (fun o => if retry o then tail else test o) := by
  unfold expect rho mass
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o ho
  by_cases hr : retry o <;> simp [hr]

theorem expect_callLaw {O : Type} [Fintype O] (v : Nat → O → ℚ) (retry : O → Prop) :
    ∀ (n k : Nat) (test : PTOP.CallLawPivot.Publication O n → ℚ),
    expect (callLaw31 v retry n k) test = callExpectation (fun j => expect (v j)) retry n k test := by
  intro n
  induction n with
  | zero =>
    intro k test
    simp only [expect,Fintype.sum_option,callLaw31,one_mul,callExpectation]
    simp
  | succ n ih =>
    intro k test
    rw [expect_callLaw_succ,ih]
    conv_rhs => rw [callExpectation]
    exact expect_retry_split (v k) retry
      (callExpectation (fun j => expect (v j)) retry n (k+1)
        (fun z => test (z.map (fun p => (p.1.succ,p.2))))) (fun o => test (some (0,o)))

/-- A pointwise outcome map commutes with the complete retry composition. -/
theorem callExpectation_map {O P : Type} (f : O → P)
    (attempt : Nat → (O → ℚ) → ℚ) (attempt' : Nat → (P → ℚ) → ℚ)
    (retry : O → Prop) (retry' : P → Prop)
    (ha : ∀ k test, attempt k (test ∘ f) = attempt' k test)
    (hr : ∀ o, retry o ↔ retry' (f o)) :
    ∀ (n k : Nat) (test : PTOP.CallLawPivot.Publication P n → ℚ),
      callExpectation attempt retry n k (fun z => test (z.map (fun p => (p.1,f p.2)))) =
      callExpectation attempt' retry' n k test := by
  intro n
  induction n with
  | zero => intro k test; rfl
  | succ n ih =>
    intro k test
    simp only [callExpectation]
    rw [← ha k]
    congr 1
    funext o
    simp only [Function.comp_apply,Option.map_some]
    by_cases h : retry o
    · simp only [h,(hr o).mp h,ite_true]
      rw [← ih (k+1)]
      congr 1
      funext z
      cases z <;> rfl
    · simp only [h,not_iff_not.mpr (hr o) |>.mp h,ite_false]

#print axioms expect_retry_split
#print axioms expect_callLaw_succ
#print axioms expect_callLaw
#print axioms callExpectation_map
end V1Close
