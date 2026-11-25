import PathWriter
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem node_pre_loop_return right pre lane out (hr : CanonArray right) (hp : CanonArray pre)
    (h : node_pre_loop right pre lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => node_pre_loop.body right p.1 p.2) ?_ pre lane out hp h
  intro pre lane r hp hh
  unfold node_pre_loop.body at hh
  split at hh
  · simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := bind_returns _ _ _ hh
    have cx := array_index_preserves CanonM _ hr _ _ hx
    obtain ⟨b, hu, hh⟩ := bind_returns _ _ _ hh
    have cb := canonical_writer_update _ _ _ _ hp cx hu
    have he := Result.ok_injective hh
    subst r
    exact cb
  · have he := Result.ok_injective hh
    subst r
    exact hp

theorem node_pre_return right out (hr : CanonArray right)
    (h : node_pre right = ok out) : CanonArray out := by
  unfold node_pre at h
  obtain ⟨pre, hp, h⟩ := bind_returns _ _ _ h
  have cp := node_pre_loop_return _ _ _ _ hr
    (array_repeat_canonical _ _ (by simp [CanonM])) hp
  obtain ⟨x, hx, h⟩ := bind_returns _ _ _ h
  have cx := array_index_preserves CanonM _ hr _ _ hx
  obtain ⟨y, hy, h⟩ := bind_returns _ _ _ h
  have cy := block_add_canonical _ _ _ cx (by simp [CanonM, TWEAK]) hy
  exact canonical_writer_update _ _ _ _ cp cy h

theorem node_absorb_loop_return left ab lane out (hl : CanonArray left) (ha : CanonArray ab)
    (h : node_absorb_loop left ab lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => node_absorb_loop.body left p.1 p.2) ?_ ab lane out ha h
  intro ab lane r ha hh
  unfold node_absorb_loop.body at hh
  split at hh
  · simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := bind_returns _ _ _ hh
    have cx := array_index_preserves CanonM _ hl _ _ hx
    obtain ⟨b, hu, hh⟩ := bind_returns _ _ _ hh
    have cb := canonical_writer_update _ _ _ _ ha cx hu
    have he := Result.ok_injective hh
    subst r
    exact cb
  · have he := Result.ok_injective hh
    subst r
    exact ha

theorem node_absorb_return left out (hl : CanonArray left)
    (h : node_absorb left = ok out) : CanonArray out :=
  node_absorb_loop_return _ _ _ _ hl (array_repeat_canonical _ _ (by simp [CanonM])) h

theorem sponge_absorb_loop_return chunk len ab lane out (hc : CanonArray chunk) (ha : CanonArray ab)
    (h : sponge_absorb_loop chunk len ab lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => sponge_absorb_loop.body chunk len p.1 p.2) ?_ ab lane out ha h
  intro ab lane r ha hh
  unfold sponge_absorb_loop.body at hh
  split at hh
  · obtain ⟨b, hb, hh⟩ := bind_returns _ _ _ hh
    have cb : CanonArray b := by
      split at hb
      · obtain ⟨x, hx, hb⟩ := bind_returns _ _ _ hb
        have cx := array_index_preserves CanonM _ hc _ _ hx
        exact canonical_writer_update _ _ _ _ ha cx hb
      · cases Result.ok_injective hb
        exact ha
    simp only [lift, bind_ok] at hh
    have he := Result.ok_injective hh
    subst r
    exact cb
  · have he := Result.ok_injective hh
    subst r
    exact ha

theorem sponge_absorb_return chunk len out (hc : CanonArray chunk)
    (h : sponge_absorb chunk len = ok out) : CanonArray out :=
  sponge_absorb_loop_return _ _ _ _ _ hc (array_repeat_canonical _ _ (by simp [CanonM])) h

#print axioms node_pre_return
#print axioms node_absorb_return
#print axioms sponge_absorb_return
end I1
