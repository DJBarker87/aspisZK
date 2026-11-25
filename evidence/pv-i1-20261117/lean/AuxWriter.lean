import Occupancy
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem value_bits_return block raw base bit out (hb : CanonArray block)
    (h : write_value_block_loop0_loop0 block raw base bit = ok out) : CanonArray out := by
  apply loop_return_invariant
    (fun p => write_value_block_loop0_loop0.body raw base p.1 p.2)
    (fun p => CanonArray p.1) CanonArray ?_ (block, bit) hb out h
  rintro ⟨block, bit⟩ hb r hr
  unfold write_value_block_loop0_loop0.body at hr
  split at hr
  · obtain ⟨row, _, hr⟩ := bind_returns _ _ _ hr
    simp only [lift, bind_ok] at hr
    obtain ⟨rem, _, hr⟩ := bind_returns _ _ _ hr
    try simp only [lift, bind_ok] at hr
    obtain ⟨b, hu, hr⟩ := bind_returns _ _ _ hr
    have cx : CanonM (U32.wrapping_shr raw bit &&& 1#u32) := by
      have hh := masked32_bound (U32.wrapping_shr raw bit)
      unfold CanonM
      omega
    have cb := canonical_writer_update _ _ _ _ hb cx hu
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem values_loop_return values block j out (hv : CanonArray values) (hb : CanonArray block)
    (h : write_value_block_loop0 values block j = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_value_block_loop0.body values p.1 p.2)
    ?_ block j out hb h
  intro block j r hb hr
  unfold write_value_block_loop0.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx := array_index_preserves CanonM _ hv _ _ hx
    obtain ⟨b, hl, hr⟩ := bind_returns _ _ _ hr
    have cb := value_bits_return _ _ _ _ _ hb hl
    obtain ⟨b', hu, hr⟩ := bind_returns _ _ _ hr
    have cb' := canonical_writer_update _ _ _ _ cb cx hu
    have he := Result.ok_injective hr
    subst r
    exact cb'
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem values_return values out (hv : CanonArray values)
    (h : write_value_block values = ok out) : CanonArray out := by
  unfold write_value_block at h
  simp only [lift, bind_ok] at h
  obtain ⟨b, hl, h⟩ := bind_returns _ _ _ h
  have cb := values_loop_return _ _ _ _ hv
    (array_repeat_canonical _ _ (by simp [CanonM])) hl
  obtain ⟨x, hx, h⟩ := bind_returns _ _ _ h
  have cx := array_index_preserves CanonM _ hv _ _ hx
  obtain ⟨y, hy, h⟩ := bind_returns _ _ _ h
  have cy := array_index_preserves CanonM _ hv _ _ hy
  obtain ⟨z, hz, h⟩ := bind_returns _ _ _ h
  have cz := writer_sub_canonical _ _ _ cx cy hz
  obtain ⟨b1, hu, h⟩ := bind_returns _ _ _ h
  have cb1 := canonical_writer_update _ _ _ _ cb cx hu
  obtain ⟨b2, hu, h⟩ := bind_returns _ _ _ h
  have cb2 := canonical_writer_update _ _ _ _ cb1 cy hu
  obtain ⟨b3, hu, h⟩ := bind_returns _ _ _ h
  have cb3 := canonical_writer_update _ _ _ _ cb2 cz hu
  obtain ⟨b4, hu, h⟩ := bind_returns _ _ _ h
  have cb4 := canonical_writer_update _ _ _ _ cb3 cz hu
  obtain ⟨x3, hx3, h⟩ := bind_returns _ _ _ h
  have cx3 := array_index_preserves CanonM _ hv _ _ hx3
  exact canonical_writer_update _ _ _ _ cb4 cx3 h

theorem occ_lanes_return a block base lane out (ha : CanonArray a) (hb : CanonArray block)
    (h : write_occupancy_row_loop a block base lane = ok out) : CanonArray out := by
  apply canonical_writer_loop (fun p => write_occupancy_row_loop.body a base p.1 p.2)
    ?_ block lane out hb h
  intro block lane r hb hr
  unfold write_occupancy_row_loop.body at hr
  split at hr
  · simp only [lift, bind_ok] at hr
    obtain ⟨x, hx, hr⟩ := bind_returns _ _ _ hr
    have cx := array_index_preserves CanonM _ ha _ _ hx
    obtain ⟨b, hu, hr⟩ := bind_returns _ _ _ hr
    have cb := canonical_writer_update _ _ _ _ hb cx hu
    have he := Result.ok_injective hr
    subst r
    exact cb
  · have he := Result.ok_injective hr
    subst r
    exact hb

theorem occ_row_return block row occ out (hb : CanonArray block) (hc : CanonOcc occ)
    (h : write_occupancy_row block row occ = ok out) : CanonArray out := by
  rcases hc with ⟨ho, hi, hc, hs⟩
  unfold write_occupancy_row at h
  simp only [lift, bind_ok] at h
  obtain ⟨b1, hu, h⟩ := bind_returns _ _ _ h
  have cb1 := canonical_writer_update _ _ _ _ hb ho hu
  obtain ⟨b2, hu, h⟩ := bind_returns _ _ _ h
  have cb2 := canonical_writer_update _ _ _ _ cb1 hi hu
  obtain ⟨b3, hl, h⟩ := bind_returns _ _ _ h
  have cb3 := occ_lanes_return _ _ _ _ _ hc cb2 hl
  split at h
  · apply canonical_writer_update _ _ _ _ cb3 ?_ h
    unfold CanonM
    omega
  · cases Result.ok_injective h
    exact cb3

theorem aux_writer_closed : AuxWriterClosure := by
  intro values input output out hv hi ho h
  unfold write_aux_block at h
  obtain ⟨b1, h1, h⟩ := bind_returns _ _ _ h
  have cb1 := values_return _ _ hv h1
  obtain ⟨b2, h2, h⟩ := bind_returns _ _ _ h
  have cb2 := occ_row_return _ _ _ _ cb1 hi h2
  exact occ_row_return _ _ _ _ cb2 ho h

#print axioms value_bits_return
#print axioms values_return
#print axioms occ_row_return
#print axioms aux_writer_closed
end I1
