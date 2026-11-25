import OccupancyFrame12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem eight_store_array12 {n : Usize} (platform : I1.PlatformWord64)
    (body : Array U32 n × Usize → Result (ControlFlow (Array U32 n × Usize) (Array U32 n)))
    (source : Array U32 8#usize) (offset : Nat) init out
    (step : ∀ b i res, i.val < 8 → body (b,i) = ok res → ∃ b',
      res = .cont (b',Usize.wrapping_add i 1#usize) ∧
      b'[offset+i.val]! = source[i.val]! ∧
      ∀ j, offset+i.val ≠ j → b'[j]! = b[j]!)
    (done : ∀ b i res, ¬i.val < 8 → body (b,i) = ok res → res = .done b)
    (h : loop body (init,0#usize) = ok out) :
    ∀ k, k < 8 → out[offset+k]! = source[k]! := by
  apply I1.loop_return_invariant body
    (fun s => s.2.val ≤ 8 ∧ ∀ k, k < s.2.val → s.1[offset+k]! = source[k]!)
    (fun b => ∀ k, k < 8 → b[offset+k]! = source[k]!)
    ?_ (init,0#usize) ⟨by change (0:Nat) ≤ 8; decide,by intro k hk; change k < 0 at hk; omega⟩ out h
  rintro ⟨b,i⟩ ⟨hi,hold⟩ res hh
  dsimp only at hi hold
  by_cases hl : i.val < 8
  · obtain ⟨b',he,hw,hf⟩ := step b i res hl hh
    subst res
    have hn := wrap_add_small platform i 1#usize (by simp; omega)
    dsimp only
    refine ⟨by rw [hn]; change i.val+1 ≤ 8; omega, ?_⟩
    intro k hk
    rw [hn] at hk
    change k < i.val+1 at hk
    by_cases he : k = i.val
    · subst k; exact hw
    · exact (hf (offset+k) (by omega)).trans (hold k (by omega))
  · have he := done b i res hl hh
    subst res
    exact fun k hk => hold k (by omega)


theorem occupancy_loop_read12 (platform : I1.PlatformWord64) commitment block base out
    (hb : base.val ≤ 240)
    (h : write_occupancy_row_loop commitment block base 0#usize = ok out) :
    ∀ k, k < 8 → out[base.val+2+k]! = commitment[k]! := by
  unfold write_occupancy_row_loop at h
  apply eight_store_array12 platform (fun s => write_occupancy_row_loop.body commitment base s.1 s.2) commitment (base.val+2) _ out ?_ ?_ h
  · intro b i cf hi hh
    unfold write_occupancy_row_loop.body at hh
    simp only [show i < 8#usize from hi,↓reduceIte,lift,bind_ok] at hh
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have add1 := wrap_add_small platform base 2#usize (by simp; omega)
    have add2 := wrap_add_small platform (Usize.wrapping_add base 2#usize) i (by rw [add1]; simp; omega)
    have addr : (Usize.wrapping_add (Usize.wrapping_add base 2#usize) i).val = base.val+2+i.val := by rw [add2,add1]; rfl
    refine ⟨b',rfl,?_,?_⟩
    · have wr := update_read_written b b' _ x (by rw [addr]; simpa [Array.length] using (show base.val+2+i.val<256 by omega)) hu
      rw [addr] at wr
      exact wr.trans (index_read _ _ _ hx)
    · intro j hj
      exact update_read_frame b b' _ x j (by rw [addr]; exact hj) hu
  · intro b i cf hi hh
    unfold write_occupancy_row_loop.body at hh
    simp only [show ¬i < 8#usize from hi,↓reduceIte] at hh
    exact (Result.ok_injective hh).symm

theorem occupancy_row_read12 (platform : I1.PlatformWord64) block row occ out
    (hr : row.val < 16) (h : write_occupancy_row block row occ = ok out) :
    (∀ k, k < 8 → out[row.val*16+2+k]! = occ.commitment[k]!) ∧
    (occ.has_selected=true → out[row.val*16+10]! = occ.selected) := by
  unfold write_occupancy_row at h
  simp only [lift,bind_ok] at h
  obtain ⟨b1,h1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,h2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,h3,h⟩ := I1.bind_returns _ _ _ h
  have mul := wrap_mul_small platform row 16#usize (by simp; omega)
  have add10 := wrap_add_small platform (Usize.wrapping_mul row 16#usize) 10#usize (by rw [mul]; simp; omega)
  have addr : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) 10#usize).val = row.val*16+10 := by rw [add10,mul]; rfl
  have reads := occupancy_loop_read12 platform occ.commitment b2 (Usize.wrapping_mul row 16#usize) b3 (by rw [mul]; change row.val*16≤240; omega) h3
  have normalized : ∀ k, k < 8 → b3[row.val*16+2+k]! = occ.commitment[k]! := by simpa only [mul,show (16#usize).val=16 from rfl] using reads
  split at h
  · rename_i selected
    refine ⟨?_,?_⟩
    · intro k hk
      exact (update_read_frame b3 out _ occ.selected (row.val*16+2+k) (by rw [addr]; omega) h).trans (normalized k hk)
    · intro _
      have read := update_read_written b3 out _ occ.selected (by rw [addr]; simpa [Array.length] using (show row.val*16+10<256 by omega)) h
      simpa only [addr] using read
  · rename_i selected
    cases Result.ok_injective h
    exact ⟨normalized,fun h => False.elim (selected h)⟩

#print axioms occupancy_loop_read12
#print axioms occupancy_row_read12
end I2
