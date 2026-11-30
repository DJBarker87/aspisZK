import CallLaw31V

noncomputable section
open Classical
namespace V1Close
open PTOP.T1AssemblyPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.CallLawPivot PTOP.CallLaw31V
open scoped BigOperators
set_option autoImplicit false

theorem callLaw_first_point {O : Type} [Fintype O] (v : Nat → O → ℚ) (retry : O → Prop)
    (n k : Nat) (tag : O) (hv : v k = fun o => indicator (tag = o)) (hr : ¬retry tag)
    (test : Publication O (n+1) → Prop) :
    mass (PTOP.ComposeTerminal31P.callLaw31 v retry (n+1) k) test =
      indicator (test (some (0,tag))) := by
  rw [mass_callLaw31_succ, hv]
  have hstop : rho (fun o => indicator (tag = o)) retry = 0 := by
    unfold rho mass
    apply Finset.sum_eq_zero
    intro o _
    by_cases h : tag = o
    · subst o
      simp only [hr, ite_false]
    · simp only [indicator, h, ite_false]
  rw [hstop, zero_mul, add_zero]
  have he : ∀ o, (if retry o then 0 else if test (some (0,o)) then indicator (tag = o) else 0) =
      (if tag = o then indicator (test (some (0,tag))) else 0) := by
    intro o
    by_cases h : tag = o
    · subst o
      simp only [hr, ite_false, indicator, ite_true]
    · simp only [indicator, h, ite_false, ite_self]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

#print axioms callLaw_first_point
end V1Close
