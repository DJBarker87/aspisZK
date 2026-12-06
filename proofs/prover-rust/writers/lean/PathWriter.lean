import PathArrays
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem path_lanes_return current left right buf base lane out
    (hc : CanonArray current) (hl : CanonArray left) (hr : CanonArray right) (hb : CanonArray buf)
    (h : write_path_level_loop current left right buf base lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_path_level_loop.body current left right base p.1 p.2)
    ?_ buf lane out hb h
  intro buf lane r hb hh
  unfold write_path_level_loop.body at hh
  split at hh
  · simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := bind_returns _ _ _ hh
    have cx := array_index_preserves CanonM _ hc _ _ hx
    obtain ⟨b1, hu, hh⟩ := bind_returns _ _ _ hh
    have cb1 := canonical_writer_update _ _ _ _ hb cx hu
    obtain ⟨y, hy, hh⟩ := bind_returns _ _ _ hh
    have cy := array_index_preserves CanonM _ hl _ _ hy
    obtain ⟨b2, hu, hh⟩ := bind_returns _ _ _ hh
    have cb2 := canonical_writer_update _ _ _ _ cb1 cy hu
    obtain ⟨z, hz, hh⟩ := bind_returns _ _ _ hh
    have cz := array_index_preserves CanonM _ hr _ _ hz
    obtain ⟨b3, hu, hh⟩ := bind_returns _ _ _ hh
    have cb3 := canonical_writer_update _ _ _ _ cb2 cz hu
    have he := Result.ok_injective hh
    subst r
    exact cb3
  · have he := Result.ok_injective hh
    subst r
    exact hb

theorem path_level_return buf level bit current left right out
    (hb : CanonArray buf) (hbit : CanonM bit)
    (hc : CanonArray current) (hl : CanonArray left) (hr : CanonArray right)
    (h : write_path_level buf level bit current left right = ok out) : CanonArray out := by
  unfold write_path_level at h
  obtain ⟨base, _, h⟩ := bind_returns _ _ _ h
  simp only [lift, bind_ok] at h
  obtain ⟨b, hu, h⟩ := bind_returns _ _ _ h
  have cb := canonical_writer_update _ _ _ _ hb hbit hu
  exact path_lanes_return _ _ _ _ _ _ _ hc hl hr cb h

theorem path_loop_return bits current left right buf level out
    (hbits : ∀ b ∈ bits.val, b.val ≤ 1)
    (hc : ∀ d ∈ current.val, CanonArray d) (hl : ∀ d ∈ left.val, CanonArray d)
    (hr : ∀ d ∈ right.val, CanonArray d) (hb : CanonArray buf)
    (h : write_path_block_loop bits current left right buf level = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_path_block_loop.body bits current left right p.1 p.2)
    ?_ buf level out hb h
  intro buf level r hb hh
  unfold write_path_block_loop.body at hh
  split at hh
  · simp only [lift, bind_ok] at hh
    obtain ⟨bit, hbit, hh⟩ := bind_returns _ _ _ hh
    have cbit : CanonM bit := by
      have hh := array_index_preserves (fun b : U32 => b.val ≤ 1) _ hbits _ _ hbit
      unfold CanonM
      omega
    obtain ⟨a, ha, hh⟩ := bind_returns _ _ _ hh
    have ca := array_index_preserves CanonArray _ hc _ _ ha
    obtain ⟨b, hb', hh⟩ := bind_returns _ _ _ hh
    have cb := array_index_preserves CanonArray _ hl _ _ hb'
    obtain ⟨c, hc', hh⟩ := bind_returns _ _ _ hh
    have cc := array_index_preserves CanonArray _ hr _ _ hc'
    obtain ⟨buf', hu, hh⟩ := bind_returns _ _ _ hh
    have cbuf := path_level_return _ _ _ _ _ _ _ hb cbit ca cb cc hu
    have he := Result.ok_injective hh
    subst r
    exact cbuf
  · have he := Result.ok_injective hh
    subst r
    exact hb

theorem path_writer_closed : PathWriterClosure := by
  intro bits cur left right out hb hc hl hr h
  exact path_loop_return _ _ _ _ _ _ _ hb hc hl hr
    (array_repeat_canonical _ _ (by simp [CanonM])) h

#print axioms path_writer_closed
end I1
