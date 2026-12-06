import PathInitial
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem sponge_absorb_read12 (platform : I1.PlatformWord64) chunk len ab
    (h : sponge_absorb chunk len = ok ab) :
    ∀ k, k < 8 → k < len.val → ab[k]! = chunk[k]! := by
  unfold sponge_absorb sponge_absorb_loop at h
  apply I1.loop_return_invariant
    (fun s => sponge_absorb_loop.body chunk len s.1 s.2)
    (fun s => s.2.val ≤ 8 ∧ ∀ k, k < s.2.val → k < len.val → s.1[k]! = chunk[k]!)
    (fun out => ∀ k, k < 8 → k < len.val → out[k]! = chunk[k]!)
    ?_ (_,0#usize) ⟨by simp,by intro k hk; simp at hk⟩ ab h
  rintro ⟨b,i⟩ ⟨hi,old⟩ cf hh
  dsimp only at hi old
  unfold sponge_absorb_loop.body at hh
  by_cases hit : i < 8#usize
  · simp only [hit,↓reduceIte] at hh
    obtain ⟨b',hb,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have step := wrap_add_small platform i 1#usize (by simp; change i.val < 8 at hit; omega)
    refine ⟨by rw [step]; change i.val+1 ≤ 8; change i.val < 8 at hit; omega,?_⟩
    intro k hk hlen
    rw [step] at hk
    change k < i.val+1 at hk
    by_cases use : i < len
    · simp only [use,↓reduceIte] at hb
      obtain ⟨x,hx,hb⟩ := I1.bind_returns _ _ _ hb
      by_cases eq : k = i.val
      · subst k
        exact (update_read_written b b' i x (by simpa [Array.length] using (show i.val < 16 by change i.val < 8 at hit; omega)) hb).trans (index_read _ _ _ hx)
      · exact (update_read_frame b b' i x k (by omega) hb).trans (old k (by omega) hlen)
    · simp only [use,↓reduceIte] at hb
      cases Result.ok_injective hb
      exact old k (by change ¬i.val < len.val at use; omega) hlen
  · simp only [hit,↓reduceIte] at hh
    cases Result.ok_injective hh
    intro k hk hlen
    exact old k (by change ¬i.val < 8 at hit; omega) hlen

theorem writer_sponge_inputs12 (platform : I1.PlatformWord64) w p h block
    (hkind : node_kind h = ok false) (hzero : zero_kind p h = ok false)
    (hwrite : rust_writer_chain w p h = ok block) :
    ∃ pre chunk len ab rounds,
      sponge_pre w p h = ok pre ∧ schunk w p h = ok chunk ∧ sclen h = ok len ∧
      sponge_absorb chunk len = ok ab ∧ perm pre ab = ok rounds ∧
      (∀ k, k < 16 → block[k]! = pre[k]!) ∧
      (∀ k, k < 8 → k < len.val → block[192+k]! = chunk[k]!) := by
  unfold rust_writer_chain at hwrite
  simp only [hkind,hzero,bind_ok,Bool.false_eq_true,↓reduceIte] at hwrite
  obtain ⟨pre,hpre,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨chunk,hchunk,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨len,hlen,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨ab,hab,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨rounds,hperm,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  have reads := block_ends_read platform pre ab rounds block hwrite
  exact ⟨pre,chunk,len,ab,rounds,hpre,hchunk,hlen,hab,hperm,
    fun k hk => (reads k hk).1,
    fun k hk hlen => (reads k (by omega)).2.trans (sponge_absorb_read12 platform chunk len ab hab k hk hlen)⟩

#print axioms sponge_absorb_read12
#print axioms writer_sponge_inputs12
end I2
