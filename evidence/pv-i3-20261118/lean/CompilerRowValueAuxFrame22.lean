import CompilerRowValueRange22
import OccupancyFrame12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem occupancy_loop_frame_hi22 (platform : I1.PlatformWord64) a block base lane out j
    (hb : base.val ≤ 240) (hj : base.val+10 ≤ j)
    (h : write_occupancy_row_loop a block base lane = ok out) : out[j]! = block[j]! := by
  apply I1.loop_return_invariant
    (fun s => write_occupancy_row_loop.body a base s.1 s.2)
    (fun s => s.1[j]! = block[j]!) (fun b => b[j]! = block[j]!) ?_ (block,lane) rfl out h
  rintro ⟨b,i⟩ hi cf hh
  unfold write_occupancy_row_loop.body at hh
  split at hh
  · rename_i hit
    change i.val < 8 at hit
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have add1 := wrap_add_small platform base 2#usize (by simp; omega)
    have add2 := wrap_add_small platform (base.wrapping_add 2#usize) i (by rw [add1]; simp; omega)
    exact (update_read_frame b b' _ x j (by rw [add2,add1]; change base.val+2+i.val ≠ j; omega) hu).trans hi
  · cases Result.ok_injective hh
    exact hi

theorem occupancy_row_frame_hi22 (platform : I1.PlatformWord64) block row occ out j
    (hr : row.val < 16) (hj : row.val*16+11 ≤ j)
    (h : write_occupancy_row block row occ = ok out) : out[j]! = block[j]! := by
  unfold write_occupancy_row at h
  simp only [lift,bind_ok] at h
  obtain ⟨b1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,h2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,h3,h⟩ := I1.bind_returns _ _ _ h
  have mul := wrap_mul_small platform row 16#usize (by simp; omega)
  have add1 := wrap_add_small platform (Usize.wrapping_mul row 16#usize) 1#usize (by rw [mul]; simp; omega)
  have add10 := wrap_add_small platform (Usize.wrapping_mul row 16#usize) 10#usize (by rw [mul]; simp; omega)
  have eq1 := update_read_frame block b1 (Usize.wrapping_mul row 16#usize) occ.occupied j (by rw [mul]; change row.val*16 ≠ j; omega) h1
  have eq2 := update_read_frame b1 b2 (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 1#usize) occ.inverse j (by rw [add1,mul]; change row.val*16+1 ≠ j; omega) h2
  have eq3 := occupancy_loop_frame_hi22 platform occ.commitment b2 (Usize.wrapping_mul row 16#usize) 0#usize b3 j (by rw [mul]; change row.val*16 ≤ 240; omega) (by rw [mul]; change row.val*16+10 ≤ j; omega) h3
  split at h
  · try simp only [lift,bind_ok] at h
    exact (update_read_frame b3 out (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 10#usize) occ.selected j (by rw [add10,mul]; change row.val*16+10 ≠ j; omega) h).trans (eq3.trans (eq2.trans eq1))
  · cases Result.ok_injective h
    exact eq3.trans (eq2.trans eq1)

theorem aux_value_frame_hi22 (platform : I1.PlatformWord64) values input output out
    (h : write_aux_block values input output = ok out) :
    ∃ block, write_value_block values = ok block ∧ ∀ j, 176 ≤ j → out[j]! = block[j]! := by
  unfold write_aux_block at h
  obtain ⟨block,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,h1,h⟩ := I1.bind_returns _ _ _ h
  refine ⟨block,hb,?_⟩
  intro j hj
  exact (occupancy_row_frame_hi22 platform b1 10#usize output out j (by decide) (by change 10*16+11 ≤ j; omega) h).trans
    (occupancy_row_frame_hi22 platform block 9#usize input b1 j (by decide) (by change 9*16+11 ≤ j; omega) h1)

#print axioms occupancy_loop_frame_hi22
#print axioms occupancy_row_frame_hi22
#print axioms aux_value_frame_hi22
end I2
