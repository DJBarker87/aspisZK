import PathReadback
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The lane loop preserves the direction bit at its base address. -/
theorem path_lanes_bit (platform : I1.PlatformWord64) current left right buf base lane out
    (hb : base.val ≤ 1500)
    (h : write_path_level_loop current left right buf base lane = ok out) :
    out[base.val]! = buf[base.val]! := by
  apply writer_read_invariant
    (fun p => write_path_level_loop.body current left right base p.1 p.2)
    (fun p => p.1[base.val]! = buf[base.val]!)
    (fun b => b[base.val]! = buf[base.val]!) ?_ buf lane out rfl h
  intro b lane r hi hh
  have hs := hh
  unfold write_path_level_loop.body at hh
  split at hh
  · rename_i hl
    change lane.val < 8 at hl
    simp only [lift, bind_ok] at hh
    obtain ⟨x, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨y, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨z, _, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b3, _, hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    exact (path_lane_frame platform current left right b base lane b3 base.val hb hl
      (by omega) (by omega) (by omega) hs).trans hi
  · cases Result.ok_injective hh
    exact hi

/-- Readback for one emitted level writer. The two local layout hypotheses name
its actual base computation and bound; neither describes an external call. -/
theorem path_level_read (platform : I1.PlatformWord64) buf level bit current left right out row
    (hrow : path_base_local_row level = ok row)
    (hb : (row.wrapping_mul 16#usize).val ≤ 1500)
    (h : write_path_level buf level bit current left right = ok out) :
    out[(row.wrapping_mul 16#usize).val]! = bit ∧
    ∀ k, k < 8 → PathLaneReads (row.wrapping_mul 16#usize) current left right out k := by
  unfold write_path_level at h
  rw [hrow] at h
  simp only [bind_ok, lift] at h
  obtain ⟨b, hu, h⟩ := I1.bind_returns _ _ _ h
  constructor
  · have hw := update_read_written buf b (row.wrapping_mul 16#usize) bit
      (by have hn : buf.length = 1536 := by simp [Array.length]
          rw [hn]; omega) hu
    exact (path_lanes_bit platform current left right b (row.wrapping_mul 16#usize)
      0#usize out hb h).trans hw
  · exact path_lanes_read platform current left right b (row.wrapping_mul 16#usize) out hb h

#print axioms path_lanes_bit
#print axioms path_level_read
end I2
