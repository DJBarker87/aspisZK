import ValidJoin45e
import ValidJoin45e0

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.ProtocolRecords
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] actualTerminalPolynomial encodeColumns42

theorem extra_line_eval45 (dc : Column QM31Exact 10 →ₗ[QM31Exact] Vec QM31Exact 56)
    (v : Column QM31Exact 10) (coord : Nat → Polynomial QM31Exact)
    (point : List QM31Exact) (x : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval x = point.getD i.val 0) :
    (extraLine45 dc v coord).eval x = extraL dc (point.getD 8 0) (point.getD 9 0) v := by
  rw [extraL_apply45]
  unfold extraLine45
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow,
    hc ⟨8, by decide⟩, hc ⟨9, by decide⟩]

#print axioms extra_line_eval45
end I3
