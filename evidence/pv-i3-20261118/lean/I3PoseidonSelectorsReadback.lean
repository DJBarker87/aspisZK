import I3HighRangesReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem poseidon_selectors_polynomial (cloneRow : StdRangeCloneUsize19)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (out : aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q)
    (high : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors selectors=ok out) :
    out.local=selectors.low ∧ CanonQM31 out.block ∧ absQM31 out.block=(highRangePolynomial high 0 57).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors at success
  simp only [lift,bind_ok] at success
  obtain ⟨block,hblock,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨cb,eb⟩ := sum_high_polynomial cloneRow selectors _ block ch (by
    intro r hr
    simp only [Array.to_slice,Slice.from_val,Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at hr
    subst r
    decide +kernel) high x eh hblock
  refine ⟨rfl,cb,?_⟩
  simpa [highRangesPolynomial,rangeAt,Array.to_slice,Slice.from_val,Finset.sum_range_succ] using eb

#print axioms poseidon_selectors_polynomial
end I3
