import WriterPrinciple
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem block_ends_loop_return pre ab block lane out
    (hp : CanonArray pre) (ha : CanonArray ab) (hb : CanonArray block)
    (h : write_block_ends_loop pre ab block lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_block_ends_loop.body pre ab p.1 p.2)
    ?_ block lane out hb h
  intro block lane r hb hr
  unfold write_block_ends_loop.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx := array_index_preserves CanonM _ hp _ _ hx
    obtain ⟨b1, h1, hr⟩ := bind_returns _ _ _ hr
    have cb1 := canonical_writer_update _ _ _ _ hb cx h1
    obtain ⟨y, hy, hr⟩ := bind_returns _ _ _ hr
    have cy := array_index_preserves CanonM _ ha _ _ hy
    obtain ⟨b2, h2, hr⟩ := bind_returns _ _ _ hr
    have cb2 := canonical_writer_update _ _ _ _ cb1 cy h2
    have he := Result.ok_injective hr
    subst r
    exact cb2
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem block_round_lanes_return rounds block ri lane out
    (hc : ∀ d ∈ rounds.val, CanonArray d) (hb : CanonArray block)
    (h : write_block_rounds_loop0_loop0 rounds block ri lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_block_rounds_loop0_loop0.body rounds ri p.1 p.2)
    ?_ block lane out hb h
  intro block lane r hb hr
  unfold write_block_rounds_loop0_loop0.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨a, ha, hr⟩ := bind_returns _ _ _ hr
    have ca := array_index_preserves CanonArray _ hc _ _ ha
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx := array_index_preserves CanonM _ ca _ _ hx
    obtain ⟨b, hu, hr⟩ := bind_returns _ _ _ hr
    have cb := canonical_writer_update _ _ _ _ hb cx hu
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem block_rounds_loop_return rounds block ri out
    (hc : ∀ d ∈ rounds.val, CanonArray d) (hb : CanonArray block)
    (h : write_block_rounds_loop0 rounds block ri = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_block_rounds_loop0.body rounds p.1 p.2)
    ?_ block ri out hb h
  intro block ri r hb hr
  unfold write_block_rounds_loop0.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨b, hl, hr⟩ := bind_returns _ _ _ hr
    have cb := block_round_lanes_return _ _ _ _ _ hc hb hl
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem block_writer_closed : BlockWriterClosure := by
  intro pre ab rounds out hp ha hc h
  unfold write_block at h
  obtain ⟨b, hb, h⟩ := bind_returns _ _ _ h
  have cz := array_repeat_canonical 256#usize 0#u32 (by simp [CanonM])
  have cb := block_ends_loop_return _ _ _ _ _ hp ha cz hb
  exact block_rounds_loop_return _ _ _ _ hc cb h

#print axioms block_ends_loop_return
#print axioms block_round_lanes_return
#print axioms block_rounds_loop_return
#print axioms block_writer_closed
end I1
