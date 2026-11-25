import WriterAdapters
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem writer_chain_return (platform : PlatformWord64) w p hi out
    (hc : NativeRecordsCanonical w p) (h : rust_writer_chain w p hi = ok out) : CanonArray out := by
  unfold rust_writer_chain at h
  obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
  split at h
  · obtain ⟨⟨l, r⟩, hlr, h⟩ := bind_returns _ _ _ h
    have clr := children_return platform _ _ _ _ _ hc hlr
    obtain ⟨pre, hp, h⟩ := bind_returns _ _ _ h
    have cp := node_pre_return _ _ clr.2 hp
    obtain ⟨ab, ha, h⟩ := bind_returns _ _ _ h
    have ca := node_absorb_return _ _ clr.1 ha
    obtain ⟨rounds, hr, h⟩ := bind_returns _ _ _ h
    exact block_writer_closed _ _ _ _ cp ca (perm_return platform _ _ _ hr) h
  · obtain ⟨b, _, h⟩ := bind_returns _ _ _ h
    split at h
    · obtain ⟨rounds, hr, h⟩ := bind_returns _ _ _ h
      have cz := array_repeat_canonical 16#usize 0#u32 (by simp [CanonM])
      exact block_writer_closed _ _ _ _ cz cz (perm_return platform _ _ _ hr) h
    · obtain ⟨pre, hp, h⟩ := bind_returns _ _ _ h
      have cp := sponge_pre_return platform _ _ _ _ hp
      obtain ⟨chunk, hchunk, h⟩ := bind_returns _ _ _ h
      have cc := schunk_return platform _ _ _ _ hc hchunk
      obtain ⟨len, _, h⟩ := bind_returns _ _ _ h
      obtain ⟨ab, ha, h⟩ := bind_returns _ _ _ h
      have ca := sponge_absorb_return _ _ _ cc ha
      obtain ⟨rounds, hr, h⟩ := bind_returns _ _ _ h
      exact block_writer_closed _ _ _ _ cp ca (perm_return platform _ _ _ hr) h

theorem vec_push_preserves {α : Type} (P : α → Prop) (v out : alloc.vec.Vec α) x
    (hv : ∀ a ∈ v.val, P a) (hx : P x) (h : alloc.vec.Vec.push v x = ok out) :
    ∀ a ∈ out.val, P a := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    intro a ha
    simp only [alloc.vec.Vec.from_val, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · exact hv a ha
    · simpa [ha] using hx
  · simp at h

theorem parts_loop_return (platform : PlatformWord64) w p blocks idx out
    (hc : NativeRecordsCanonical w p) (hb : ∀ b ∈ blocks.val, CanonArray b)
    (h : parts_loop w p blocks idx = ok out) : ∀ b ∈ out.val, CanonArray b := by
  apply loop_return_invariant (fun s => parts_loop.body w p s.1 s.2)
    (fun s => ∀ b ∈ s.1.val, CanonArray b) (fun out => ∀ b ∈ out.val, CanonArray b)
    ?_ (blocks, idx) hb out h
  rintro ⟨blocks, idx⟩ hb r hr
  unfold parts_loop.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨a, ha, hr⟩ := bind_returns _ _ _ hr
    have ca := writer_chain_return platform _ _ _ _ hc ha
    obtain ⟨blocks', hp, hr⟩ := bind_returns _ _ _ hr
    have cb := vec_push_preserves CanonArray _ _ _ hb ca hp
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem parts_closed : PartsClosure := by
  intro platform w p pt hc h
  unfold parts at h
  obtain ⟨blocks, hb, h⟩ := bind_returns _ _ _ h
  have cb := parts_loop_return platform _ _ _ _ _ hc
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) hb
  obtain ⟨⟨cur, l, r⟩, hpath, h⟩ := bind_returns _ _ _ h
  have cp := path_arrays_closed platform _ _ _ _ _ hc hpath
  obtain ⟨path, hp, h⟩ := bind_returns _ _ _ h
  have cpath := path_writer_closed _ _ _ _ _ hc.2.2.2.2.2.1 cp.1 cp.2.1 cp.2.2 hp
  obtain ⟨input, hi, h⟩ := bind_returns _ _ _ h
  obtain ⟨output, ho, h⟩ := bind_returns _ _ _ h
  have ci := (occupancy_closed platform _ _ hc).1 _ hi
  have co := (occupancy_closed platform _ _ hc).2 _ ho
  obtain ⟨aux, ha, h⟩ := bind_returns _ _ _ h
  have cv : CanonArray (Array.make 3#usize [w.input_value, w.output_value, w.change_value]) := by
    intro x hx
    simp only [Array.make_val, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact hc.1
    · rw [hx]; exact hc.2.1
    · rw [hx]; exact hc.2.2.1
  have ca := aux_writer_closed _ _ _ _ cv ci co ha
  cases Result.ok_injective h
  exact ⟨cb, cpath, ca⟩

#print axioms writer_chain_return
#print axioms vec_push_preserves
#print axioms parts_closed
end I1
