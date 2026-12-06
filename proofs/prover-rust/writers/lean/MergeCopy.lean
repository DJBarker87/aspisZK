import MergedLoop
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem merge_copy_loop_return stable late buf i out
    (hs : CanonArray stable) (hl : CanonArray late) (hb : CanonArray buf)
    (h : merge_copy_loop stable late buf i = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => merge_copy_loop.body stable late p.1 p.2)
    ?_ buf i out hb h
  intro buf i r hb hr
  unfold merge_copy_loop.body at hr
  obtain ⟨limit, _, hr⟩ := bind_returns _ _ _ hr
  split at hr
  · obtain ⟨row, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx : CanonM x := by
      split at hx
      · split at hx
        · exact array_index_preserves CanonM _ hl _ _ hx
        · exact array_index_preserves CanonM _ hs _ _ hx
      · exact array_index_preserves CanonM _ hs _ _ hx
    obtain ⟨b, hu, hr⟩ := bind_returns _ _ _ hr
    have cb := canonical_writer_update _ _ _ _ hb cx hu
    simp only [lift, bind_ok] at hr
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem merge_copy_closed : MergeCopyClosure := by
  intro stable late out hs hl h
  exact merge_copy_loop_return _ _ _ _ _ hs hl
    (array_repeat_canonical _ _ (by simp [CanonM])) h

#print axioms merge_copy_closed
end I1
