import I3PackedGroupStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem packed_group_loop (platform : I1.PlatformWord64) (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 16#usize) (out : Array aspis_core.field.QM31 4#usize)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i<16 → (p i).eval x=absQM31 input[i]!)
    (success : aspis_statement.state_only_poseidon.external_linear_packed_loop input
      (Array.repeat 4#usize aspis_core.field.QM31.ZERO) 0#usize=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 4, absQM31 out[j.val]! =(packedGroupPolynomial p j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.external_linear_packed_loop at success
  apply I1.loop_return_invariant
    (fun s => aspis_statement.state_only_poseidon.external_linear_packed_loop.body input s.1 s.2)
    (fun s => s.2.val≤4 ∧ (∀ q ∈ s.1.val, CanonQM31 q) ∧ ∀ j : Fin 4, j.val<s.2.val →
      absQM31 s.1[j.val]! =(packedGroupPolynomial p j.val).eval x)
    (fun b => (∀ q ∈ b.val, CanonQM31 q) ∧ ∀ j : Fin 4, absQM31 b[j.val]! =(packedGroupPolynomial p j.val).eval x) ?_
    (Array.repeat 4#usize aspis_core.field.QM31.ZERO,0#usize) ?_ out success
  · rintro ⟨b,group⟩ ⟨hg,cb,eb⟩ flow hh
    dsimp only at hg cb eb
    by_cases hlt : group.val<4
    · cases flow with
      | done value =>
        unfold aspis_statement.state_only_poseidon.external_linear_packed_loop.body at hh
        have cond : group<4#usize := hlt
        simp only [cond,↓reduceIte,lift,bind_ok] at hh
        repeat obtain ⟨_,_,hh⟩ := I1.bind_returns _ _ _ hh
        cases Result.ok_injective hh
      | cont state =>
        rcases state with ⟨b1,next⟩
        obtain ⟨hn,cb1,eb1⟩ := packed_group_step platform mapRow input b b1 group next hlt ci cb p x ep hh
        dsimp only
        refine ⟨by omega,cb1,?_⟩
        intro j hj
        rw [eb1 j]
        by_cases he : j.val=group.val
        · simp only [he,↓reduceIte]
        · rw [ite_eq_right he,eb j (by omega)]
    · unfold aspis_statement.state_only_poseidon.external_linear_packed_loop.body at hh
      have cond : ¬group<4#usize := hlt
      simp only [cond,↓reduceIte] at hh
      cases Result.ok_injective hh
      exact ⟨cb,by intro j; exact eb j (by omega)⟩
  · dsimp only
    refine ⟨by simp,I1.array_repeat_preserves CanonQM31 _ _ qm31_zero_canon,?_⟩
    intro j hj
    have : ¬j.val<0 := by omega
    exact False.elim (this hj)

#print axioms packed_group_loop
end I3
