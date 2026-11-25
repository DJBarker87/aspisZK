import BlockWriter
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem note_c2r_return value asset salt out
    (hv : CanonM value) (ha : CanonM asset) (hs : CanonArray salt)
    (h : note_c2r value asset salt = ok out) : CanonArray out := by
  apply std_from_fn_preserves _ _ _ _ CanonM
    (fun c : note_c2r.closure => CanonM c.1 ∧ CanonM c.2.1 ∧ CanonArray c.2.2)
    _ _ ⟨hv, ha, hs⟩ ?_ h
  rintro ⟨v, a, s⟩ i x c' ⟨hv, ha, hs⟩ hh
  simp only [note_c2r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut] at hh
  split at hh
  · have he := Result.ok_injective hh
    cases he
    exact ⟨hv, hv, ha, hs⟩
  · split at hh
    · have he := Result.ok_injective hh
      cases he
      exact ⟨ha, hv, ha, hs⟩
    · simp only [lift, bind_ok] at hh
      obtain ⟨y, hy, hh⟩ := bind_returns _ _ _ hh
      have cy := array_index_preserves CanonM _ hs _ _ hy
      have he := Result.ok_injective hh
      cases he
      exact ⟨cy, hv, ha, hs⟩

theorem note_c3r_return salt out (hs : CanonArray salt)
    (h : note_c3r salt = ok out) : CanonArray out := by
  apply std_from_fn_preserves _ _ _ _ CanonM CanonArray _ _ hs ?_ h
  intro c i x c' hc hh
  change note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut _ _ = _ at hh
  unfold note_c3r.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut at hh
  split at hh
  · obtain ⟨y, hy, hh⟩ := bind_returns _ _ _ hh
    have cy := array_index_preserves CanonM _ hc _ _ hy
    have he := Result.ok_injective hh
    cases he
    exact ⟨cy, hc⟩
  · split at hh
    · obtain ⟨y, hy, hh⟩ := bind_returns _ _ _ hh
      have cy := array_index_preserves CanonM _ hc _ _ hy
      have he := Result.ok_injective hh
      cases he
      exact ⟨cy, hc⟩
    · have he := Result.ok_injective hh
      cases he
      exact ⟨by simp [CanonM], hc⟩

theorem schunk_return (platform : PlatformWord64) w p hidx out
    (hc : NativeRecordsCanonical w p) (h : schunk w p hidx = ok out) : CanonArray out := by
  rcases hc with ⟨hi, ho, hch, hsk, hs, hb, hsi, hf, hoc, hsec, hinv, hro, hrs, hco, hcs, has, hfr, he⟩
  unfold schunk at h
  by_cases hh : hidx = 0#usize
  · rw [if_pos hh] at h
    cases Result.ok_injective h
    exact hsk
  rw [if_neg hh] at h
  by_cases hh : hidx = 25#usize
  · rw [if_pos hh] at h
    cases Result.ok_injective h
    exact hsk
  rw [if_neg hh] at h
  by_cases hh : hidx = 1#usize
  · rw [if_pos hh] at h
    exact owner_d_return platform _ _ h
  rw [if_neg hh] at h
  by_cases hh : hidx = 2#usize
  · rw [if_pos hh] at h
    exact note_c2r_return _ _ _ _ hi has hs h
  rw [if_neg hh] at h
  by_cases hh : hidx = 3#usize
  · rw [if_pos hh] at h
    exact note_c3r_return _ _ hs h
  rw [if_neg hh] at h
  by_cases hh : hidx = 26#usize
  · rw [if_pos hh] at h
    cases Result.ok_injective h
    exact hs
  rw [if_neg hh] at h
  by_cases hh : hidx = 27#usize
  · rw [if_pos hh] at h
    cases Result.ok_injective h
    exact hro
  rw [if_neg hh] at h
  by_cases hh : hidx = 28#usize
  · rw [if_pos hh] at h
    exact note_c2r_return _ _ _ _ ho has hrs h
  rw [if_neg hh] at h
  by_cases hh : hidx = 29#usize
  · rw [if_pos hh] at h
    exact note_c3r_return _ _ hrs h
  rw [if_neg hh] at h
  by_cases hh : hidx = 30#usize
  · rw [if_pos hh] at h
    cases Result.ok_injective h
    exact hco
  rw [if_neg hh] at h
  by_cases hh : hidx = 31#usize
  · rw [if_pos hh] at h
    exact note_c2r_return _ _ _ _ hch has hcs h
  rw [if_neg hh] at h
  by_cases hh : hidx = 32#usize
  · rw [if_pos hh] at h
    exact note_c3r_return _ _ hcs h
  rw [if_neg hh] at h
  cases Result.ok_injective h
  unfold ZERO8
  exact array_repeat_canonical _ _ (by simp [CanonM])

theorem sponge_init_return domain len out (hd : CanonM domain) (hl : CanonM len)
    (h : aspis_r0_block_writer_copies.sponge_init domain len = ok out) : CanonArray out := by
  unfold aspis_r0_block_writer_copies.sponge_init at h
  obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
  have cz := array_repeat_canonical 16#usize 0#u32 (by simp [CanonM])
  have ca := canonical_writer_update _ _ _ _ cz hd ha
  exact canonical_writer_update _ _ _ _ ca hl h

theorem init_owner_return out (h : init_owner = ok out) : CanonArray out :=
  sponge_init_return _ _ _ (by simp [CanonM]) (by simp [CanonM]) h

theorem init_note_return out (h : init_note = ok out) : CanonArray out :=
  sponge_init_return _ _ _ (by simp [CanonM]) (by simp [CanonM]) h

theorem init_nul_return out (h : init_nul = ok out) : CanonArray out :=
  sponge_init_return _ _ _ (by simp [CanonM]) (by simp [CanonM]) h

theorem sponge_pre_return (platform : PlatformWord64) w p hi out
    (h : sponge_pre w p hi = ok out) : CanonArray out := by
  unfold sponge_pre at h
  split at h <;> first
    | exact init_owner_return _ h
    | exact init_note_return _ h
    | exact init_nul_return _ h
    | (repeat first
        | exact sponge_step_return platform _ _ _ _ h
        | obtain ⟨x, _, h⟩ := bind_returns _ _ _ h
       done)
    | (have he := Result.ok_injective h
       rw [← he]
       exact array_repeat_canonical _ _ (by simp [CanonM]))

theorem ordered_return a b bit left right (ha : CanonArray a) (hb : CanonArray b)
    (h : ordered_r a b bit = ok (left, right)) : CanonArray left ∧ CanonArray right := by
  unfold ordered_r at h
  split at h <;> cases Result.ok_injective h <;> exact ⟨by assumption, by assumption⟩

theorem app_sib_return p n out
    (hf : ∀ d ∈ p.frontier.val, CanonArray d) (he : ∀ d ∈ p.empty.val, CanonArray d)
    (h : app_sib_r p n = ok out) : CanonArray out := by
  unfold app_sib_r at h
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  split at h <;> simp only [lift, bind_ok] at h
  · exact array_index_preserves CanonArray _ hf _ _ h
  · exact array_index_preserves CanonArray _ he _ _ h

theorem children_return (platform : PlatformWord64) w p hi left right
    (hc : NativeRecordsCanonical w p) (h : children w p hi = ok (left, right)) :
    CanonArray left ∧ CanonArray right := by
  rcases hc with ⟨hi, ho, hch, hsk, hs, hb, hsi, hf, hoc, hsec, hinv, hro, hrs, hco, hcs, has, hfr, he⟩
  have cz : CanonArray ZERO8 := by
    unfold ZERO8
    exact array_repeat_canonical _ _ (by simp [CanonM])
  unfold children at h
  repeat first
    | split at h
    | (simp only [lift, bind_ok] at h
       obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
       have ca := tree_cur_return platform _ _ _ _ ha
       obtain ⟨b, hb, h⟩ := bind_returns _ _ _ h
       have cb := array_index_preserves CanonArray _ hsi _ _ hb
       obtain ⟨bit, _, h⟩ := bind_returns _ _ _ h
       exact ordered_return _ _ _ _ _ ca cb h)
    | (obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
       have ca := recip_dr_return platform _ _ _ ha
       obtain ⟨b, hb, h⟩ := bind_returns _ _ _ h
       have cb := change_dr_return platform _ _ _ hb
       cases Result.ok_injective h
       exact ⟨ca, cb⟩)
    | (obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
       have ca := change_dr_return platform _ _ _ ha
       cases Result.ok_injective h
       exact ⟨ca, cz⟩)
    | (simp only [lift, bind_ok] at h
       obtain ⟨r, _, h⟩ := bind_returns _ _ _ h
       obtain ⟨level, _, h⟩ := bind_returns _ _ _ h
       obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
       have ca := app_cur_return platform _ _ _ _ ha
       obtain ⟨b, hb, h⟩ := bind_returns _ _ _ h
       have cb := app_sib_return _ _ _ hfr he hb
       obtain ⟨bit, _, h⟩ := bind_returns _ _ _ h
       exact ordered_return _ _ _ _ _ ca cb h)
    | (cases Result.ok_injective h; exact ⟨cz, cz⟩)

theorem writer_inputs_closed : WriterInputsClosure := by
  intro platform w p hc
  exact ⟨fun h out hr => schunk_return platform w p h out hc hr,
    fun h out hr => sponge_pre_return platform w p h out hr,
    fun h left right hr => children_return platform w p h left right hc hr⟩

#print axioms note_c2r_return
#print axioms note_c3r_return
#print axioms schunk_return
#print axioms sponge_pre_return
#print axioms children_return
#print axioms writer_inputs_closed
end I1
