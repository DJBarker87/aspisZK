import CopyCell
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem merged_loop_closed : MergedLoopClosure := by
  intro iter pt stable late stable' late' hc hs hl h
  apply loop_return_invariant
    (fun p => merged_banks_loop.body p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => CanonParts p.2.1 ∧ CanonArray p.2.2.1 ∧ CanonArray p.2.2.2)
    (fun p => CanonArray p.1 ∧ CanonArray p.2) ?_
    (iter, pt, stable, late) ⟨hc, hs, hl⟩ (stable', late') h
  rintro ⟨iter, pt, stable, late⟩ ⟨hc, hs, hl⟩ r hr
  unfold merged_banks_loop.body at hr
  obtain ⟨⟨o, iter'⟩, _, hr⟩ := bind_returns _ _ _ hr
  cases o with
  | none =>
    have he := Result.ok_injective hr
    subst r
    exact ⟨hs, hl⟩
  | some k =>
    obtain ⟨b, _, hr⟩ := bind_returns _ _ _ hr
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx : CanonM x := by
      split at hx
      · cases Result.ok_injective hx
        simp [CanonM]
      · obtain ⟨i, _, hx⟩ := bind_returns _ _ _ hx
        obtain ⟨j, _, hx⟩ := bind_returns _ _ _ hx
        exact copy_cell_closed _ _ _ _ hc hx
    obtain ⟨stable1, hu, hr⟩ := bind_returns _ _ _ hr
    have cs := canonical_writer_update _ _ _ _ hs cx hu
    obtain ⟨⟨pt1, y⟩, hy, hr⟩ := bind_returns _ _ _ hr
    have cy : CanonParts pt1 ∧ CanonM y := by
      split at hy
      · obtain ⟨i, _, hy⟩ := bind_returns _ _ _ hy
        obtain ⟨j, _, hy⟩ := bind_returns _ _ _ hy
        obtain ⟨a, ha, hy⟩ := bind_returns _ _ _ hy
        have ca := vec_index_preserves CanonArray _ _ _ hc.1 ha
        obtain ⟨l, _, hy⟩ := bind_returns _ _ _ hy
        try simp only [lift, bind_ok] at hy
        obtain ⟨c, _, hy⟩ := bind_returns _ _ _ hy
        try simp only [lift, bind_ok] at hy
        obtain ⟨v, hv, hy⟩ := bind_returns _ _ _ hy
        have cv := array_index_preserves CanonM _ ca _ _ hv
        cases Result.ok_injective hy
        exact ⟨hc, cv⟩
      · cases Result.ok_injective hy
        exact ⟨hc, by simp [CanonM]⟩
    obtain ⟨late1, hu, hr⟩ := bind_returns _ _ _ hr
    have cl := canonical_writer_update _ _ _ _ hl cy.2 hu
    have he := Result.ok_injective hr
    subst r
    exact ⟨cy.1, cs, cl⟩

#print axioms merged_loop_closed
end I1
