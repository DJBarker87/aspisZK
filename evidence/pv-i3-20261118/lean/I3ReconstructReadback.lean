import I3ReconstructLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem reconstruct_10_polynomial (platform : I1.PlatformWord64) (view : SixteenQ)
    (cv : ∀ q ∈ view.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 16 → (p j).eval x=absQM31 view[j]!)
    (out : aspis_core.field.QM31)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 view=ok out) :
    CanonQM31 out ∧ absQM31 out=(reconstructionPolynomial p 10).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 at success
  obtain ⟨initial,hi,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨ci,ei⟩ := selector_index_polynomial view cv p x ep 9#usize (by decide) initial hi
  obtain ⟨co,eo⟩ := reconstruct_loop_readback platform view initial out 9#usize (by decide) ci cv p x ep success
  refine ⟨co,?_⟩
  rw [eo]
  rw [show 10=9+1 from rfl,reconstructionPolynomial_succ,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  rw [ei]
  change (p 9).eval x*2^9+(reconstructionPolynomial p 9).eval x=_
  ring

#print axioms reconstruct_10_polynomial
end I3
