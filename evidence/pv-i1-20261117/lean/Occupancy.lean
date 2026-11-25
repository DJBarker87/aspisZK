import WriterInputs
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

theorem occupancy_closed : OccupancyClosure := by
  intro platform w p hc
  rcases hc with ⟨hi, ho, hch, hsk, hs, hb, hsi, hf, hoc, hsec, hinv, hro, hrs, hco, hcs, has, hfr, he⟩
  constructor
  · intro r h
    unfold in_rec at h
    obtain ⟨b, hh, h⟩ := bind_returns _ _ _ h
    have cb := array_index_preserves (fun b : U32 => b.val ≤ 1) _ hb _ _ hh
    cases Result.ok_injective h
    exact ⟨hoc, hinv, hsec, cb⟩
  · intro r h
    unfold out_rec at h
    split at h
    · obtain ⟨c, hh, h⟩ := bind_returns _ _ _ h
      have cc := change_dr_return platform _ _ _ hh
      obtain ⟨x, _, h⟩ := bind_returns _ _ _ h
      obtain ⟨v, hv, h⟩ := bind_returns _ _ _ h
      have cv := inv_return _ _ hv
      cases Result.ok_injective h
      exact ⟨by simp [CanonM], cv, cc, by simp⟩
    · cases Result.ok_injective h
      refine ⟨by simp [CanonM], by simp [CanonM], ?_, by simp⟩
      unfold ZERO8
      exact array_repeat_canonical _ _ (by simp [CanonM])

#print axioms occupancy_closed
end I1
