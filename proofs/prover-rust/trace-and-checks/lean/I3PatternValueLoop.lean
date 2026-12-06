import I3PatternStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pattern_value_loop (platform : I1.PlatformWord64)
    (openings powers : Array aspis_core.field.QM31 16#usize)
    (pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern)
    (out : aspis_core.field.QM31) (last : Usize)
    (co : ∀ q ∈ openings.val, CanonQM31 q) (cp : ∀ q ∈ powers.val, CanonQM31 q)
    (cf : ∀ q ∈ pattern.offsets.val, CanonM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (ep : ∀ j, (p j).eval x=absQM31 openings[j]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
      openings powers 0#usize pattern aspis_core.field.QM31.ZERO=ok (last,out)) :
    last.val=16 ∧ CanonQM31 out ∧ absQM31 out=(patternPrefixPolynomial p powers pattern 16).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0 at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body openings powers pattern s.1 s.2)
    (fun s => s.1.val≤16 ∧ CanonQM31 s.2 ∧ absQM31 s.2=(patternPrefixPolynomial p powers pattern s.1.val).eval x)
    (fun pair => pair.1.val=16 ∧ CanonQM31 pair.2 ∧ absQM31 pair.2=(patternPrefixPolynomial p powers pattern 16).eval x) ?_
    (0#usize,aspis_core.field.QM31.ZERO) ?_ (last,out) success
  · rintro ⟨i,value⟩ ⟨hi,cv,ev⟩ flow hh
    dsimp only at hi cv ev
    by_cases hlt : i.val<16
    · cases flow with
      | done pair =>
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body at hh
        have cond : i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by
          change i.val<(aspis_statement.poseidon2.POSEIDON2_WIDTH).val
          simpa only [aspis_statement.poseidon2.POSEIDON2_WIDTH,show (16#usize).val=16 from rfl] using hlt
        simp only [cond,↓reduceIte,lift,bind_ok] at hh
        obtain ⟨kind,hkind,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨value1,hvalue1,hh⟩ := I1.bind_returns _ _ _ hh
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨next,value1⟩
        obtain ⟨hn,cv1,ev1⟩ := pattern_value_step platform openings powers pattern value value1 i next hlt co cp cf cv p x ep hh
        dsimp only
        refine ⟨by omega,cv1,?_⟩
        rw [ev1,ev,hn]
        simp only [patternPrefixPolynomial,Finset.sum_range_succ,Polynomial.eval_add]
    · unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body at hh
      have cond : ¬i<aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        change ¬i.val<(aspis_statement.poseidon2.POSEIDON2_WIDTH).val
        simpa only [aspis_statement.poseidon2.POSEIDON2_WIDTH,show (16#usize).val=16 from rfl] using hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      dsimp only
      exact ⟨by omega,cv,by simpa only [show i.val=16 by omega] using ev⟩
  · dsimp only
    refine ⟨by simp,qm31_zero_canon,?_⟩
    simp only [patternPrefixPolynomial,show (0#usize).val=0 from rfl,Finset.range_zero,Finset.sum_empty,
      absQM31_zero,Polynomial.eval_zero]

#print axioms pattern_value_loop
end I3
