import CompilerRowOccFree27
import CompilerRowInvR27
import CompilerRowValidateFacts27
import OccupancyBank12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem occupancy_loop_frame27 (platform : I1.PlatformWord64) a block base lane out j
    (hb : base.val ≤ 240) (hj : j < base.val + 2)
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

theorem occupancy_row_lanes27 (platform : I1.PlatformWord64) block row occ out
    (hr : row.val < 16) (h : write_occupancy_row block row occ = ok out) :
    out[row.val*16]! = occ.occupied ∧ out[row.val*16+1]! = occ.inverse := by
  unfold write_occupancy_row at h
  simp only [lift,bind_ok] at h
  obtain ⟨b1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,h2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,h3,h⟩ := I1.bind_returns _ _ _ h
  have mul := wrap_mul_small platform row 16#usize (by simp; omega)
  have add1 := wrap_add_small platform (Usize.wrapping_mul row 16#usize) 1#usize (by rw [mul]; simp; omega)
  have add10 := wrap_add_small platform (Usize.wrapping_mul row 16#usize) 10#usize (by rw [mul]; simp; omega)
  have w1 := update_read_written block b1 (Usize.wrapping_mul row 16#usize) occ.occupied
    (by rw [mul]; simp [Array.length]; omega) h1
  have w2 := update_read_written b1 b2 (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 1#usize) occ.inverse
    (by rw [add1, mul]; simp [Array.length]; omega) h2
  rw [mul] at w1
  rw [add1, mul] at w2
  have f2 := update_read_frame b1 b2 (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 1#usize) occ.inverse
    (row.val*16) (by rw [add1, mul]; change row.val*16+1 ≠ row.val*16; omega) h2
  have f3a := occupancy_loop_frame27 platform occ.commitment b2 (Usize.wrapping_mul row 16#usize) 0#usize b3
    (row.val*16) (by rw [mul]; change row.val*16 ≤ 240; omega) (by rw [mul]; change row.val*16 < row.val*16+2; omega) h3
  have f3b := occupancy_loop_frame27 platform occ.commitment b2 (Usize.wrapping_mul row 16#usize) 0#usize b3
    (row.val*16+1) (by rw [mul]; change row.val*16 ≤ 240; omega) (by rw [mul]; change row.val*16+1 < row.val*16+2; omega) h3
  split at h
  · try simp only [lift,bind_ok] at h
    have g0 := update_read_frame b3 out (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 10#usize) occ.selected
      (row.val*16) (by rw [add10, mul]; change row.val*16+10 ≠ row.val*16; omega) h
    have g1 := update_read_frame b3 out (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 10#usize) occ.selected
      (row.val*16+1) (by rw [add10, mul]; change row.val*16+10 ≠ row.val*16+1; omega) h
    refine ⟨?_, ?_⟩
    · rw [g0, f3a, f2]; exact w1
    · rw [g1, f3b]; exact w2
  · cases Result.ok_injective h
    refine ⟨?_, ?_⟩
    · rw [f3a, f2]; exact w1
    · rw [f3b]; exact w2

theorem parts_occupancy_lanes27 (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    ∃ input output, in_rec w = ok input ∧ out_rec w p = ok output ∧
      pt.aux[9*16]! = input.occupied ∧ pt.aux[9*16+1]! = input.inverse ∧
      pt.aux[10*16]! = output.occupied ∧ pt.aux[10*16+1]! = output.inverse := by
  unfold parts at h
  obtain ⟨blocks,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨cur,left,right⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨path,hw,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨input,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨output,ho,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨aux,ha,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  unfold write_aux_block at ha
  obtain ⟨block,hbk,ha⟩ := I1.bind_returns _ _ _ ha
  obtain ⟨b1,h1,ha⟩ := I1.bind_returns _ _ _ ha
  have r9 := occupancy_row_lanes27 platform block 9#usize input b1 (by decide) h1
  have r10 := occupancy_row_lanes27 platform b1 10#usize output aux (by decide) ha
  have f0 := occupancy_row_frame12 platform b1 10#usize output aux (9*16) (by decide) (by decide) ha
  have f1 := occupancy_row_frame12 platform b1 10#usize output aux (9*16+1) (by decide) (by decide) ha
  refine ⟨input, output, hi, ho, ?_, ?_, ?_, ?_⟩
  · rw [f0]; exact r9.1
  · rw [f1]; exact r9.2
  · exact r10.1
  · exact r10.2

/-- The bank cells of the occupancy rows 1017 (input) and 1018 (output), as written by the compiler. -/
theorem occ_bank_words27 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) :
    ∃ output, out_rec w p = ok output ∧
      bankWord9 c 0 1017 = w.pair_occupied ∧ bankWord9 c 1 1017 = w.pair_inverse ∧
      (∀ k, k < 8 → bankWord9 c (2+k) 1017 = w.pair_second[k]!) ∧ bankWord9 c 10 1017 = w.bits[0]! ∧
      bankWord9 c 0 1018 = output.occupied ∧ bankWord9 c 1 1018 = output.inverse ∧
      (∀ k, k < 8 → bankWord9 c (2+k) 1018 = output.commitment[k]!) := by
  obtain ⟨output, ho, e2, e10, e3⟩ := aux_occupancy_words12 platform c w p pt hs hpt
  obtain ⟨input, output', hi, ho', l9, l91, l10, l101⟩ := parts_occupancy_lanes27 platform w p pt hpt
  have eo : output' = output := Result.ok_injective (ho'.symm.trans ho)
  subst eo
  unfold in_rec at hi
  obtain ⟨bit, hbit, hi⟩ := I1.bind_returns _ _ _ hi
  cases Result.ok_injective hi
  refine ⟨output', ho, ?_, ?_, e2, e10, ?_, ?_, e3⟩
  · rw [aux_bank_word12 platform c w p pt hs hpt 0 1017 (by decide) (by decide) (by decide)]; exact l9
  · rw [aux_bank_word12 platform c w p pt hs hpt 1 1017 (by decide) (by decide) (by decide)]; exact l91
  · rw [aux_bank_word12 platform c w p pt hs hpt 0 1018 (by decide) (by decide) (by decide)]; exact l10
  · rw [aux_bank_word12 platform c w p pt hs hpt 1 1018 (by decide) (by decide) (by decide)]; exact l101

#print axioms occ_bank_words27
end I2
