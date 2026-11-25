import DigestOutput
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem writer_sponge_digest_read (platform : I1.PlatformWord64) w p h block digest
    (hkind : node_kind h = ok false) (hzero : zero_kind p h = ok false)
    (hwrite : rust_writer_chain w p h = ok block)
    (hdigest : note_digest_r w p h = ok digest) :
    ∀ k, k < 8 → block[176+k]! = digest[k]! := by
  unfold rust_writer_chain at hwrite
  simp only [hkind,hzero,bind_ok,Bool.false_eq_true,↓reduceIte] at hwrite
  obtain ⟨pre,hpre,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨chunk,hchunk,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨len,hlen,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨ab,hab,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨rounds,hperm,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  unfold note_digest_r at hdigest
  rw [hpre] at hdigest
  simp only [bind_ok] at hdigest
  rw [hchunk] at hdigest
  simp only [bind_ok] at hdigest
  rw [hlen] at hdigest
  simp only [bind_ok] at hdigest
  unfold sponge_digest_r at hdigest
  rw [hab] at hdigest
  simp only [bind_ok] at hdigest
  exact block_digest_output_read platform pre ab rounds block digest hperm hwrite hdigest

theorem path_initial_writer (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) block
    (hk : node_kind 3#usize = ok false) (hz : zero_kind p 3#usize = ok false)
    (hw : rust_writer_chain w p 3#usize = ok block) :
    ∀ k, k < 8 → block[176+k]! = (cur[0]!)[k]! := by
  have hc := path_arrays_current_read w p cur left right h 0#usize (by decide)
  rw [tree_cur_r] at hc
  simp only [↓reduceIte] at hc
  change note_digest_r w p 3#usize = ok cur[0]! at hc
  exact writer_sponge_digest_read platform w p 3#usize block cur[0]! hk hz hw hc

#print axioms path_initial_writer
end I2
