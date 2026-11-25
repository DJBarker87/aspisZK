import CompilerRowEmptyChain28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The recurrence `pair_empty_roots` computes, read symbolically (no hash is evaluated): the first root is the parent of
two zero digests and root `k + 1` is the parent of root `k` with itself, for the 20 levels the walk uses. -/
theorem empty_roots_chain28 (platform : I1.PlatformWord64) roots
    (h : pair_trace.pair_empty_roots = ok roots) :
    (∃ a, format.pool_v1_tree_parent (Array.repeat 8#usize aspis_core.field.M31.ZERO)
        (Array.repeat 8#usize aspis_core.field.M31.ZERO) = ok a ∧ roots[0]! = a) ∧
    ∀ k, k < 20 → ∃ b, format.pool_v1_tree_parent roots[k]! roots[k]! = ok b ∧ roots[k + 1]! = b := by
  unfold pair_trace.pair_empty_roots at h
  obtain ⟨a, hp, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨seed, hu, h⟩ := I1.bind_returns _ _ _ h
  have hseed0 : seed[0]! = a := by
    have := update_read_written _ seed 0#usize a (by simp [Array.length]) hu
    simpa using this
  let post : Array (Array aspis_core.field.M31 8#usize) 21#usize → Prop := fun out =>
    out[0]! = a ∧ ∀ k, k < 20 → ∃ b, format.pool_v1_tree_parent out[k]! out[k]! = ok b ∧ out[k + 1]! = b
  let inv : (core.ops.range.Range Usize × Array (Array aspis_core.field.M31 8#usize) 21#usize) → Prop := fun x =>
    x.1.end.val = 20 ∧ x.1.start.val ≤ 20 ∧ x.2[0]! = a ∧
    ∀ k, k < x.1.start.val → ∃ b, format.pool_v1_tree_parent x.2[k]! x.2[k]! = ok b ∧ x.2[k + 1]! = b
  have hloop := I1.loop_return_invariant
    (fun p => pair_trace.pair_empty_roots_loop.body p.1 p.2) inv post ?_
  · have hinit : inv ({ start := 0#usize, «end» := pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH }, seed) := by
      refine ⟨?_, by simp, hseed0, fun k hk => by simp at hk⟩
      simp [pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH]
    unfold pair_trace.pair_empty_roots_loop at h
    have := hloop _ hinit roots h
    exact ⟨⟨a, hp, this.1⟩, this.2⟩
  · rintro ⟨iter, rs⟩ ⟨he, hs, h0, hch⟩ r hr
    dsimp only at he hs h0 hch
    unfold pair_trace.pair_empty_roots_loop.body at hr
    obtain ⟨⟨o, iter'⟩, hn, hr⟩ := I1.bind_returns _ _ _ hr
    cases o with
    | none =>
      have hst := range20_none28 platform iter iter' he hs hn
      have he' := Result.ok_injective hr
      subst r
      exact ⟨h0, fun k hk => hch k (by omega)⟩
    | some level =>
      obtain ⟨hl, hst', hend, hlt⟩ := range20_some28 platform iter iter' level he hs hn
      obtain ⟨x, hx, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨x1, hx1, hr⟩ := I1.bind_returns _ _ _ hr
      simp only [lift, bind_ok] at hr
      obtain ⟨out, hu2, hr⟩ := I1.bind_returns _ _ _ hr
      have he' := Result.ok_injective hr
      subst r
      subst hl
      have iv : (Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
        wrap_add_small platform iter.start 1#usize (by simp; omega)
      have xr : x = rs[iter.start.val]! := index_read _ _ _ hx
      have hw : out[iter.start.val + 1]! = x1 := by
        have := update_read_written rs out (Usize.wrapping_add iter.start 1#usize) x1 (by simp [Array.length, iv]; omega) hu2
        rwa [iv] at this
      have fr : ∀ j, j ≠ iter.start.val + 1 → out[j]! = rs[j]! := fun j hj =>
        update_read_frame rs out _ x1 j (by rw [iv]; omega) hu2
      change inv (iter', out)
      refine ⟨?_, ?_, ?_, ?_⟩
      · show iter'.end.val = 20
        rw [hend]; exact he
      · show iter'.start.val ≤ 20
        omega
      · show out[0]! = a
        rw [fr 0 (by omega)]; exact h0
      · intro k hk
        have hk : k < iter'.start.val := hk
        have hk2 : k < iter.start.val + 1 := by omega
        by_cases hk' : k < iter.start.val
        · obtain ⟨b, hb, hbe⟩ := hch k hk'
          refine ⟨b, ?_, ?_⟩
          · rw [fr k (by omega)]; exact hb
          · rw [fr (k + 1) (by omega)]; exact hbe
        · have hke : k = iter.start.val := by omega
          subst hke
          refine ⟨x1, ?_, hw⟩
          rw [fr _ (by omega), ← xr]
          exact hx1

#print axioms empty_roots_chain28
end I2
