import PathLayout
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- One actual level return preserves every cell outside its two-row region. -/
theorem path_level_frame (platform : I1.PlatformWord64) buf level bit current left right out
    (hl : level.val < 24) (j : Nat)
    (hj : j < pathBase level.val ∨ pathBase level.val + 32 ≤ j)
    (h : write_path_level buf level bit current left right = ok out) :
    out[j]! = buf[j]! := by
  obtain ⟨row, hrow, _, hbase, hb⟩ := path_base_layout platform level hl
  unfold write_path_level at h
  rw [hrow] at h
  simp only [bind_ok, lift] at h
  obtain ⟨b, hu, h⟩ := I1.bind_returns _ _ _ h
  have hf := path_frame_closed platform current left right b (row.wrapping_mul 16#usize)
    0#usize out j hb (by simpa [hbase] using hj) h
  exact hf.trans (update_read_frame _ _ _ _ j (by rw [hbase]; omega) hu)

#print axioms path_level_frame
end I2
