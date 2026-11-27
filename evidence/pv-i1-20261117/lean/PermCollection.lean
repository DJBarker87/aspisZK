import RecordsClosure
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem perm_rounds_loop_return (platform : PlatformWord64)
    (rounds : Array (Array U32 16#usize) 11#usize) state k out
    (hc : ∀ d ∈ rounds.val, CanonArray d)
    (h : aspis_r0_poseidon_copy.perm_rounds_loop rounds state k = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply loop_return_invariant
    (fun p => aspis_r0_poseidon_copy.perm_rounds_loop.body p.1 p.2.1 p.2.2)
    (fun p => ∀ d ∈ p.1.val, CanonArray d) (fun a => ∀ d ∈ a.val, CanonArray d)
    ?_ (rounds, state, k) hc out h
  rintro ⟨rounds, state, k⟩ hc r hr
  unfold aspis_r0_poseidon_copy.perm_rounds_loop.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨a, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨s, hs, hr⟩ := bind_returns _ _ _ hr
    have cs := apply_round_return platform _ _ _ hs
    obtain ⟨rounds', hu, hr⟩ := bind_returns _ _ _ hr
    have cr := array_update_preserves CanonArray _ hc _ _ cs _ hu
    have he := Result.ok_injective hr
    subst r
    exact cr
  · have he := Result.ok_injective hr
    subst r
    exact hc

theorem perm_rounds_return (platform : PlatformWord64) pre ab out
    (h : aspis_r0_poseidon_copy.perm_rounds pre ab = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  unfold aspis_r0_poseidon_copy.perm_rounds at h
  obtain ⟨c0, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨c1, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨state, hs, h⟩ := bind_returns _ _ _ h
  have cs := leading_pair_return platform _ _ _ _ _ hs
  obtain ⟨rounds, hu, h⟩ := bind_returns _ _ _ h
  have cz := array_repeat_canonical 16#usize 0#u32 (by simp [CanonM])
  have cr := array_repeat_preserves (fun d : Array U32 16#usize => CanonArray d) 11#usize _ cz
  have cu := array_update_preserves CanonArray _ cr _ _ cs _ hu
  exact perm_rounds_loop_return platform _ _ _ _ cu h

theorem perm_return (platform : PlatformWord64) pre ab out
    (h : aspis_statement.pool_v1.pair_forest_copy_builder.perm pre ab = ok out) :
    ∀ d ∈ out.val, CanonArray d := perm_rounds_return platform _ _ _ h

theorem sponge_step_return (platform : PlatformWord64) pre chunk clen out
    (h : aspis_statement.pool_v1.pair_forest_copy_builder.sponge_step pre chunk clen = ok out) :
    CanonArray out := by
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.sponge_step at h
  obtain ⟨ab, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨rounds, hr, h⟩ := bind_returns _ _ _ h
  exact array_index_preserves CanonArray _ (perm_return platform _ _ _ hr) _ _ h

#print axioms perm_rounds_loop_return
#print axioms perm_rounds_return
#print axioms perm_return
#print axioms sponge_step_return
end I1
