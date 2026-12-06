import SourceConstructorDigitLoop

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The actual semantic-factor constructor, for all three kinds. -/
theorem constructor_semantic_factors {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (points : Array (Array K 10#usize) 3#usize) (initial : ValueFactors)
    (hp : ∀ k i, k < 3 → i < 10 → ValueCanonical points.val[k]!.val[i]!) :
    ∃ out, weights.Weights.new_loop0 { start := 0#usize,«end» := 3#usize }
        points initial = ok out ∧
      ∀ k : Fin 3, ∀ d b, SemanticFactorLaw D points out k.val d b := by
  let Inv : core.ops.range.Range Usize × ValueFactors → Prop := fun s =>
    s.1.«end» = 3#usize ∧ s.1.start.val ≤ 3 ∧
    ∀ k : Fin 3, k.val < s.1.start.val → ∀ d b, SemanticFactorLaw D points s.2 k.val d b
  let Post : ValueFactors → Prop := fun out =>
    ∀ k : Fin 3, ∀ d b, SemanticFactorLaw D points out k.val d b
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop0.body points s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 3-t.1.start.val < 3-s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨k,stop⟩,factors⟩ ⟨hstop,hk,hprev⟩
    dsimp only at hstop hk hprev
    subst stop
    by_cases hit : k.val < 3
    · obtain ⟨next,hn,hrange⟩ := range_next_small word64 k 3#usize (by scalar_tac) (by scalar_tac)
      obtain ⟨out,he,hout,hframe⟩ := constructor_digit_loop word64 D mulRef points factors k hit
        (fun i hi => hp k.val i hit hi)
      refine ⟨.cont ({ start := next,«end» := 3#usize },out),?_,?_,by dsimp only; omega⟩
      · simp only [weights.Weights.new_loop0.body,hrange,bind_ok,uncurry_apply_pair,he]
      · refine ⟨rfl,by dsimp only; omega,?_⟩
        intro t ht d b
        change t.val < next.val at ht
        by_cases htk : t.val = k.val
        · simpa only [htk] using hout d b
        · unfold SemanticFactorLaw
          rw [hframe t.val htk]
          exact hprev t (by omega) d b
    · have hnot : ¬ k < 3#usize := by scalar_tac
      have he := range_next_done k 3#usize hnot
      have hkeq : k.val = 3 := by omega
      refine ⟨.done factors,?_,?_⟩
      · simp only [weights.Weights.new_loop0.body,he,bind_ok,uncurry_apply_pair]
      · intro t d b
        exact hprev t (by rw [hkeq]; exact t.isLt) d b
  apply loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors => weights.Weights.new_loop0.body points s.1 s.2)
    Inv (fun s => 3-s.1.start.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) ({ start := 0#usize,«end» := 3#usize },initial)
  exact ⟨rfl,by change 0 ≤ 3; omega,by intro k hk; change k.val < 0 at hk; omega⟩

#print axioms constructor_semantic_factors
end PVSim.SourceGuard
