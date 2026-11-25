import MergeCopy
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder

theorem flat_closed : FlatClosure := by
  intro platform w p valid stable late merged hc h
  unfold merged_banks at h
  obtain ⟨pt, hp, h⟩ := bind_returns _ _ _ h
  have cp := parts_closed platform _ _ _ hc hp
  obtain ⟨limit, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨⟨s, l⟩, hl, h⟩ := bind_returns _ _ _ h
  have cz := array_repeat_canonical 16384#usize 0#u32 (by simp [CanonM])
  have csl := merged_loop_closed _ _ _ _ _ _ cp cz cz hl
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨m, hm, h⟩ := bind_returns _ _ _ h
  have cm := merge_copy_closed _ _ _ csl.1 csl.2 hm
  cases Result.ok_injective h
  exact ⟨csl.1, csl.2, cm⟩

#print axioms flat_closed
end I1
