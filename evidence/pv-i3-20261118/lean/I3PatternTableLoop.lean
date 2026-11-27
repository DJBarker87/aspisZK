import I3PatternTableStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem pattern_table_loop (platform : I1.PlatformWord64)
    (openings powers : Array aspis_core.field.QM31 16#usize)
    (out : Array aspis_core.field.QM31 14#usize) (limb : Usize)
    (co : ∀ q ∈ openings.val, CanonQM31 q) (cp : ∀ q ∈ powers.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (ep : ∀ j, (p j).eval x=absQM31 openings[j]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1 openings powers limb
      (Array.repeat 14#usize aspis_core.field.QM31.ZERO) 0#usize=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 14,
      absQM31 out[j.val]! =(patternPrefixPolynomial p powers copyPatterns[j.val]! 16).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1 at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body openings powers s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val≤14 ∧ (∀ q ∈ s.2.1.val, CanonQM31 q) ∧ ∀ j : Fin 14, j.val<s.2.2.val →
      absQM31 s.2.1[j.val]! =(patternPrefixPolynomial p powers copyPatterns[j.val]! 16).eval x)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 14,
      absQM31 b[j.val]! =(patternPrefixPolynomial p powers copyPatterns[j.val]! 16).eval x) ?_
    (limb,Array.repeat 14#usize aspis_core.field.QM31.ZERO,0#usize) ?_ out success
  · rintro ⟨l,b,index⟩ ⟨hi,cb,eb⟩ flow hh
    dsimp only at hi cb eb
    by_cases hlt : index.val<14
    · cases flow with
      | done value =>
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body at hh
        have cond : index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1 := by
          change index.val<_
          simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1,
            show (14#usize).val=14 from rfl] using hlt
        simp only [cond,↓reduceIte,lift,bind_ok] at hh
        obtain ⟨pattern,hpattern,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
        cases pair
        obtain ⟨updated,hupdated,hh⟩ := I1.bind_returns _ _ _ hh
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨l1,b1,next⟩
        obtain ⟨hn,cb1,eb1⟩ := pattern_table_step platform openings powers b b1 l l1 index next hlt co cp cb p x ep hh
        dsimp only
        refine ⟨by omega,cb1,?_⟩
        intro j hj
        rw [eb1 j]
        by_cases he : j.val=index.val
        · simp only [he,↓reduceIte]
        · rw [ite_eq_right he,eb j (by omega)]
    · unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body at hh
      have cond : ¬index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1 := by
        change ¬index.val<_
        simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1,
          show (14#usize).val=14 from rfl] using hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      exact ⟨cb,by intro j; exact eb j (by omega)⟩
  · dsimp only
    refine ⟨by simp,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,?_⟩
    intro j hj
    have : ¬j.val<0 := by omega
    exact False.elim (this hj)

#print axioms pattern_table_loop
end I3
