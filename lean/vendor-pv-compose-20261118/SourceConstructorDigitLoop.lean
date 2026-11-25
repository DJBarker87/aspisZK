import SourceConstructorPair

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

noncomputable def SemanticFactorLaw {Q : Type} [Mul Q] (D : K → Q)
    (points : Array (Array K 10#usize) 3#usize) (factors : ValueFactors)
    (k : Nat) (d : Fin 5) (b : Fin 4) : Prop :=
  ValueCanonical factors.val[k]!.val[d.val]!.val[b.val]! ∧
    D factors.val[k]!.val[d.val]!.val[b.val]! =
      pointPairValue D points.val[k]! (PVSim.Guard.tau d) b.val

/-- All five constructor digits for one semantic kind, with other kinds framed. -/
theorem constructor_digit_loop {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (points : Array (Array K 10#usize) 3#usize) (initial : ValueFactors) (k : Usize)
    (hk : k.val < 3)
    (hp : ∀ i, i < 10 → ValueCanonical points.val[k.val]!.val[i]!) :
    ∃ out, weights.Weights.new_loop0_loop0 { start := 0#usize,«end» := 5#usize }
        points initial k = ok out ∧
      (∀ d b, SemanticFactorLaw D points out k.val d b) ∧
      (∀ r, r ≠ k.val → out.val[r]! = initial.val[r]!) := by
  let Inv : core.ops.range.Range Usize × ValueFactors → Prop := fun s =>
    s.1.«end» = 5#usize ∧ s.1.start.val ≤ 5 ∧
    (∀ d : Fin 5, d.val < s.1.start.val → ∀ b, SemanticFactorLaw D points s.2 k.val d b) ∧
    (∀ r, r ≠ k.val → s.2.val[r]! = initial.val[r]!)
  let Post : ValueFactors → Prop := fun out =>
    (∀ d b, SemanticFactorLaw D points out k.val d b) ∧
      (∀ r, r ≠ k.val → out.val[r]! = initial.val[r]!)
  have step : ∀ s, Inv s → ∃ cf,
      weights.Weights.new_loop0_loop0.body points k s.1 s.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 5-t.1.start.val < 5-s.1.start.val
      | .done out => Post out := by
    rintro ⟨⟨d,stop⟩,factors⟩ ⟨hstop,hd,hprev,hframe⟩
    dsimp only at hstop hd hprev hframe
    subst stop
    by_cases hit : d.val < 5
    · obtain ⟨next,block,out,hn,he,hout,hblock⟩ := constructor_pair_step word64 D mulRef
        points factors k d hk hit hp
      refine ⟨.cont ({ start := next,«end» := 5#usize },out),he,?_,by dsimp only; omega⟩
      refine ⟨rfl,by dsimp only; omega,?_,?_⟩
      · intro t ht b
        change t.val < next.val at ht
        unfold SemanticFactorLaw
        rw [hout,set_at factors k _ (by simp; omega)]
        by_cases htd : t.val = d.val
        · have htf : t = ⟨d.val,hit⟩ := Fin.ext htd
          subst t
          rw [set_at _ d block (by simpa using hit)]
          exact hblock b
        · rw [set_ne _ d t.val block htd]
          exact hprev t (by omega) b
      · intro r hr
        rw [hout,set_ne factors k r _ hr]
        exact hframe r hr
    · have hnot : ¬ d < 5#usize := by scalar_tac
      have he := range_next_done d 5#usize hnot
      have hdeq : d.val = 5 := by omega
      refine ⟨.done factors,?_,?_,hframe⟩
      · simp only [weights.Weights.new_loop0_loop0.body,he,bind_ok,uncurry_apply_pair]
      · intro t b
        exact hprev t (by rw [hdeq]; exact t.isLt) b
  apply loop_total
    (fun s : core.ops.range.Range Usize × ValueFactors => weights.Weights.new_loop0_loop0.body points k s.1 s.2)
    Inv (fun s => 5-s.1.start.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hv
      | done a => exact hv) ({ start := 0#usize,«end» := 5#usize },initial)
  exact ⟨rfl,by change 0 ≤ 5; omega,by intro d hd; change d.val < 0 at hd; omega,by intro r _; rfl⟩

#print axioms constructor_digit_loop
end PVSim.SourceGuard
