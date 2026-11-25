import PathIndex
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Reads after one successful lane step, using exactly that step's return. -/
theorem path_lane_read (platform : I1.PlatformWord64) current left right buf base lane b
    (hb : base.val ≤ 1500) (hl : lane.val < 8)
    (h : write_path_level_loop.body current left right base buf lane =
      ok (.cont (b, lane.wrapping_add 1#usize))) :
    b[base.val + 1 + lane.val]! = current[lane.val]! ∧
    b[base.val + 16 + lane.val]! = left[lane.val]! ∧
    b[base.val + 24 + lane.val]! = right[lane.val]! := by
  unfold write_path_level_loop.body at h
  simp only [show lane < 8#usize from hl, ↓reduceIte, lift, bind_ok] at h
  obtain ⟨x, hx, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1, hu1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨y, hy, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, hu2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z, hz, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hu3, h⟩ := I1.bind_returns _ _ _ h
  have a1 := wrap_add_small platform base 1#usize (by simp; omega)
  have a16 := wrap_add_small platform base 16#usize (by simp; omega)
  have a24 := wrap_add_small platform (base.wrapping_add 16#usize) 8#usize
    (by rw [a16]; simp <;> omega)
  have c1 := wrap_add_small platform (base.wrapping_add 1#usize) lane
    (by rw [a1]; simp <;> omega)
  have c16 := wrap_add_small platform (base.wrapping_add 16#usize) lane
    (by rw [a16]; simp <;> omega)
  have c24 := wrap_add_small platform ((base.wrapping_add 16#usize).wrapping_add 8#usize) lane
    (by rw [a24, a16]; simp <;> omega)
  have e1 := update_read_written buf b1 ((base.wrapping_add 1#usize).wrapping_add lane) x (by simp [Array.length, c1, a1]; omega) hu1
  have e2 := update_read_written b1 b2 ((base.wrapping_add 16#usize).wrapping_add lane) y (by simp [Array.length, c16, a16]; omega) hu2
  have e3 := update_read_written b2 b3 (((base.wrapping_add 16#usize).wrapping_add 8#usize).wrapping_add lane) z (by simp [Array.length, c24, a24, a16]; omega) hu3
  have f21 := update_read_frame b1 b2 ((base.wrapping_add 16#usize).wrapping_add lane) y (base.val + 1 + lane.val)
    (by rw [c16, a16]; simp <;> omega) hu2
  have f31 := update_read_frame b2 b3 (((base.wrapping_add 16#usize).wrapping_add 8#usize).wrapping_add lane) z (base.val + 1 + lane.val)
    (by rw [c24, a24, a16]; simp <;> omega) hu3
  have f32 := update_read_frame b2 b3 (((base.wrapping_add 16#usize).wrapping_add 8#usize).wrapping_add lane) z (base.val + 16 + lane.val)
    (by rw [c24, a24, a16]; simp <;> omega) hu3
  cases Result.ok_injective h
  simp only [c1, a1] at e1
  simp only [c16, a16] at e2
  simp only [c24, a24, a16] at e3
  exact ⟨f31.trans (f21.trans (e1.trans (index_read _ _ _ hx))),
    f32.trans (e2.trans (index_read _ _ _ hy)),
    e3.trans (index_read _ _ _ hz)⟩

#print axioms path_lane_read
end I2
