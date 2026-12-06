import ProgramFiniteBind

/-! A finite dependent product of list laws. Unequal support sizes are retained
as conditional laws rather than pretending the dependent sigma is uniform. -/
set_option autoImplicit false
noncomputable section
namespace ManySpend.Multi
open HonestCall ManySpend.FiniteLaw

def piLaw : (n : Nat) → (T : Fin n → Type) → (∀ i, Law (T i)) → Law (∀ i, T i)
  | 0, _, _ => point (fun i => Fin.elim0 i)
  | n+1, T, draws => bind (draws 0) (fun head =>
      push (piLaw n (fun i => T i.succ) (fun i => draws i.succ))
        (fun tail => Fin.cases head tail))

/-- Every coordinate has its prescribed marginal, including dependent types. -/
theorem piLaw_coordinate : ∀ (n : Nat) (T : Fin n → Type) (draws : ∀ i, Law (T i))
    (i : Fin n) (test : T i → ℚ),
    expectation (piLaw n T draws) (fun values => test (values i)) =
      expectation (draws i) test := by
  intro n
  induction n with
  | zero => intro T draws i; exact Fin.elim0 i
  | succ n ih =>
    intro T draws i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro test
      simp only [piLaw,expectation_bind,expectation_push,Fin.cases_zero,expectation_const]
    · intro test
      simp only [piLaw,expectation_bind,expectation_push,Fin.cases_succ]
      rw [ih,expectation_const]

end ManySpend.Multi
end
#print axioms ManySpend.Multi.piLaw_coordinate
