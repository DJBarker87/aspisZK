import RegistrySearch10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem first_kind_read12 legacy kind found
    (h : first_link_of_kind legacy kind = ok (some found)) :
    ∃ hb : found.val < legacy.val.length, (legacy.val[found.val]'hb).kind = kind := by
  have result : ∀ o, first_link_of_kind_loop legacy kind 0#usize = ok o →
      ∀ f, o = some f → ∃ hb : f.val < legacy.val.length, (legacy.val[f.val]'hb).kind = kind := by
    intro o h
    apply I1.loop_return_invariant
      (fun i => first_link_of_kind_loop.body legacy kind i)
      (fun _ => True)
      (fun o => ∀ f, o = some f → ∃ hb : f.val < legacy.val.length, (legacy.val[f.val]'hb).kind = kind)
      ?_ 0#usize trivial o h
    intro index _ cf hh
    unfold first_link_of_kind_loop.body at hh
    dsimp only at hh
    split at hh
    · rename_i hb
      obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
      rw [native_kind_eq10] at hh
      simp only [bind_ok] at hh
      split at hh
      · rename_i he
        cases Result.ok_injective hh
        intro f hf
        cases Option.some.inj hf
        have sp := Slice.index_usize_spec legacy index hb
        rw [hx] at sp
        have hr := (Aeneas.Std.WP.spec_ok x).mp sp
        have hk : x.kind = kind := of_decide_eq_true he
        refine ⟨hb,?_⟩
        rw [←hr]
        exact hk
      · simp only [lift,bind_ok] at hh
        cases Result.ok_injective hh
        trivial
    · cases Result.ok_injective hh
      intro f hf
      contradiction
  exact result _ h found rfl

#print axioms first_kind_read12
end I2
