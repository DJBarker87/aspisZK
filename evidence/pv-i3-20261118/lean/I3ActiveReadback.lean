import I3ActiveStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem active_selector_polynomial (platform : I1.PlatformWord64)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (out : aspis_core.field.QM31)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active selectors=ok out) :
    CanonQM31 out ∧ absQM31 out=(activePrefixPolynomial high low 64).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.1=selectors ∧ s.2.2.val≤64 ∧ CanonQM31 s.2.1 ∧
      absQM31 s.2.1=(activePrefixPolynomial high low s.2.2.val).eval x)
    (fun q => CanonQM31 q ∧ absQM31 q=(activePrefixPolynomial high low 64).eval x) ?_
    (selectors,aspis_core.field.QM31.ZERO,0#usize) ?_ out success
  · rintro ⟨sel,sum,block⟩ ⟨hsel,hb,cs,es⟩ cf hh
    dsimp only at hsel hb cs es
    subst sel
    by_cases hlt : block.val<64
    · cases cf with
      | done value =>
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body at hh
        have cond : block<64#usize := hlt
        simp only [cond,↓reduceIte,lift,bind_ok] at hh
        obtain ⟨mask,hm,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨pair,hp,hh⟩ := I1.bind_returns _ _ _ hh
        cases pair
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨sel',sum',next⟩
        obtain ⟨hes,hn,co,eo⟩ := active_selector_step platform selectors sel' sum sum' block next hlt ch cl cs high low x eh el hh
        dsimp only
        refine ⟨hes,by omega,co,?_⟩
        rw [eo,es,hn]
        simp only [activePrefixPolynomial,Finset.sum_range_succ,Polynomial.eval_add]
    · unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body at hh
      have cond : ¬block<64#usize := hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      exact ⟨cs,by simpa only [show block.val=64 by omega] using es⟩
  · dsimp only
    refine ⟨rfl,by simp,qm31_zero_canon,?_⟩
    simp only [activePrefixPolynomial,show (0#usize).val=0 from rfl,Finset.range_zero,Finset.sum_empty,
      absQM31_zero,Polynomial.eval_zero]

#print axioms active_selector_polynomial
end I3
