import ValueEntries

/-! Pure checked-add fee arithmetic. This does not supply an implementation law
for the translated external Option.and_then primitive. -/
namespace I1.CheckedFeeSumS7Core
open Aeneas Aeneas.Std
set_option autoImplicit false

theorem checked_sum3 (a b fee total : U32)
    (h : (U32.checked_add a b).bind (fun ab => U32.checked_add ab fee) = some total) :
    a.val + b.val + fee.val = total.val := by
  cases hab : U32.checked_add a b with
  | none =>
    rw [hab] at h
    cases h
  | some ab =>
    simp only [hab,Option.bind_some] at h
    have h1 := U32.checked_add_bv_spec a b
    have h2 := U32.checked_add_bv_spec ab fee
    rw [hab] at h1
    rw [h] at h2
    dsimp only at h1 h2
    exact (congrArg (fun n : Nat => n+fee.val) h1.2.1.symm).trans h2.2.1.symm

#print axioms checked_sum3
end I1.CheckedFeeSumS7Core
