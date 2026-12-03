import V1CallExpectation

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open V1Close PTOP.ComposeTerminal31P
set_option autoImplicit false

/-- Independent draws with an explicit one-draw expectation. This keeps the
law of a dependent public seed separate from uniformity of its sigma type. -/
def tapeExpect {S : Type} (draw : (S → ℚ) → ℚ) :
    (n : Nat) → ((Fin n → S) → ℚ) → ℚ
  | 0,test => test Fin.elim0
  | n+1,test => draw (fun head => tapeExpect draw n (fun tail => test (Fin.cons head tail)))

theorem tapeExpect_const {S : Type} (draw : (S → ℚ) → ℚ)
    (normalized : ∀ q, draw (fun _ => q) = q) (n : Nat) (q : ℚ) :
    tapeExpect draw n (fun _ => q) = q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tapeExpect,ih,normalized]

/-- A deterministic retry runner, preserving the first nonretry index and
the complete terminal/publication outcome, including exhaustion. -/
abbrev runRetry {S O : Type} (step : Nat → S → O) (retry : O → Prop) :=
  PTOP.ComposeTerminal31P.call31 step retry

/-- Full joint law, for arbitrary rational tests of the returned indexed
outcome. The only generic assumption is normalization of one draw. -/
theorem runRetry_law {S O : Type} (draw : (S → ℚ) → ℚ)
    (normalized : ∀ q, draw (fun _ => q) = q)
    (step : Nat → S → O) (retry : O → Prop) :
    ∀ (n k : Nat) (test : PTOP.CallLawPivot.Publication O n → ℚ),
      tapeExpect draw n (fun tape => test (runRetry step retry n k tape)) =
      callExpectation (fun j test => draw (fun seed => test (step j seed))) retry n k test := by
  intro n
  induction n with
  | zero => intro k test; rfl
  | succ n ih =>
    intro k test
    simp only [tapeExpect,runRetry,call31,Fin.cons_zero,Fin.tail_cons,callExpectation]
    apply congrArg draw
    funext head
    by_cases h : retry (step k head)
    · simp only [h,ite_true]
      exact ih (k+1) (fun z => test (z.map (fun p => (p.1.succ,p.2))))
    · simp only [h,ite_false]
      exact tapeExpect_const draw normalized n _

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.tapeExpect_const
#print axioms ManySpend.PublicSampler.runRetry_law
