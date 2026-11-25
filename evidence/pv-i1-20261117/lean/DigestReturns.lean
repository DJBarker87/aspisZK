import PermCollection
import RecordFinal
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem digest8_return (a : Array U32 16#usize) out (ha : CanonArray a)
    (h : digest8 a = ok out) : CanonArray out := by
  unfold digest8 at h
  apply std_from_fn_preserves _ _ _ _ CanonM CanonArray a out ha ?_ h
  intro c i x c' hc he
  change (do
    let v ← Array.index_usize c i
    ok (v, c)) = ok (x, c') at he
  obtain ⟨v, hv, he⟩ := bind_returns _ _ _ he
  have cv := array_index_preserves CanonM _ hc _ _ hv
  have eq := Result.ok_injective he
  cases eq
  exact ⟨cv, hc⟩

theorem block_digest_return (platform : PlatformWord64) pre ab out
    (h : block_digest_r pre ab = ok out) : CanonArray out := by
  unfold block_digest_r at h
  obtain ⟨rounds, hr, h⟩ := bind_returns _ _ _ h
  have cr := perm_return platform _ _ _ hr
  obtain ⟨last, hl, h⟩ := bind_returns _ _ _ h
  exact digest8_return _ _ (array_index_preserves CanonArray _ cr _ _ hl) h

theorem sponge_digest_r_return (platform : PlatformWord64) pre chunk clen out
    (h : sponge_digest_r pre chunk clen = ok out) : CanonArray out := by
  unfold sponge_digest_r at h
  obtain ⟨a0, _, h⟩ := bind_returns _ _ _ h
  exact block_digest_return platform _ _ _ h

theorem owner_d_return (platform : PlatformWord64) w out
    (h : owner_d w = ok out) : CanonArray out := by
  unfold owner_d at h
  obtain ⟨a0, _, h⟩ := bind_returns _ _ _ h
  exact sponge_digest_r_return platform _ _ _ _ h

theorem note_digest_r_return (platform : PlatformWord64) w p k out
    (h : note_digest_r w p k = ok out) : CanonArray out := by
  unfold note_digest_r at h
  obtain ⟨a0, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨a1, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨a2, _, h⟩ := bind_returns _ _ _ h
  exact sponge_digest_r_return platform _ _ _ _ h

theorem change_dr_return (platform : PlatformWord64) w p out
    (h : change_dr w p = ok out) : CanonArray out := by
  unfold change_dr at h
  exact note_digest_r_return platform _ _ _ _ h

theorem recip_dr_return (platform : PlatformWord64) w p out
    (h : recip_dr w p = ok out) : CanonArray out := by
  unfold recip_dr at h
  exact note_digest_r_return platform _ _ _ _ h

theorem node_digest_r_return (platform : PlatformWord64) left right out
    (h : node_digest_r left right = ok out) : CanonArray out := by
  unfold node_digest_r at h
  obtain ⟨a0, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨a1, _, h⟩ := bind_returns _ _ _ h
  exact block_digest_return platform _ _ _ h

theorem input_leaf_r_return (platform : PlatformWord64) w p out
    (h : input_leaf_r w p = ok out) : CanonArray out := by
  unfold input_leaf_r at h
  exact note_digest_r_return platform _ _ _ _ h

theorem out_pair_return (platform : PlatformWord64) w p out
    (h : out_pair_r w p = ok out) : CanonArray out := by
  unfold out_pair_r at h
  split at h
  · obtain ⟨a, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
    exact node_digest_r_return platform _ _ _ h
  · obtain ⟨a, _, h⟩ := bind_returns _ _ _ h
    exact node_digest_r_return platform _ _ _ h

theorem tree_cur_return (platform : PlatformWord64) w p n out
    (h : tree_cur_r w p n = ok out) : CanonArray out := by
  rw [tree_cur_r] at h
  split at h
  · exact input_leaf_r_return platform _ _ _ h
  · simp only [lift, bind_ok] at h
    obtain ⟨cur, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨sib, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨bit, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨⟨a, b⟩, _, h⟩ := bind_returns _ _ _ h
    exact node_digest_r_return platform _ _ _ h

theorem app_cur_return (platform : PlatformWord64) w p n out
    (h : app_cur_r w p n = ok out) : CanonArray out := by
  rw [app_cur_r] at h
  split at h
  · exact out_pair_return platform _ _ _ h
  · simp only [lift, bind_ok] at h
    obtain ⟨cur, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨sib, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨bit, _, h⟩ := bind_returns _ _ _ h
    obtain ⟨⟨a, b⟩, _, h⟩ := bind_returns _ _ _ h
    exact node_digest_r_return platform _ _ _ h

#print axioms digest8_return
#print axioms block_digest_return
#print axioms sponge_digest_r_return
#print axioms owner_d_return
#print axioms note_digest_r_return
#print axioms change_dr_return
#print axioms recip_dr_return
#print axioms node_digest_r_return
#print axioms input_leaf_r_return
#print axioms out_pair_return
#print axioms tree_cur_return
#print axioms app_cur_return
end I1
