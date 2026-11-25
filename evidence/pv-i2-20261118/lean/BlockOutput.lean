import BlockEnds
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Inner writer: earlier rows survive and the current row is filled lane by lane. -/
theorem block_round_row (platform : I1.PlatformWord64) rounds block r out
    (hr : r.val < 11)
    (h : write_block_rounds_loop0_loop0 rounds block r 0#usize = ok out) :
    (∀ k, k < 16 → out[(r.val+1)*16+k]! = (rounds[r.val]!)[k]!) ∧
    (∀ j, j < (r.val+1)*16 → out[j]! = block[j]!) := by
  apply writer_read_invariant
    (fun s => write_block_rounds_loop0_loop0.body rounds r s.1 s.2)
    (fun s => s.2.val ≤ 16 ∧
      (∀ k, k < s.2.val → s.1[(r.val+1)*16+k]! = (rounds[r.val]!)[k]!) ∧
      (∀ j, j < (r.val+1)*16 → s.1[j]! = block[j]!))
    (fun b => (∀ k, k < 16 → b[(r.val+1)*16+k]! = (rounds[r.val]!)[k]!) ∧
      (∀ j, j < (r.val+1)*16 → b[j]! = block[j]!))
    ?_ block 0#usize out ⟨by change (0:Nat) ≤ 16; decide, by intro k hk; change k < 0 at hk; omega, by intros; rfl⟩ h
  intro b lane res hi hh
  dsimp only at hi
  unfold write_block_rounds_loop0_loop0.body at hh
  split at hh
  · rename_i hl
    change lane.val < 16 at hl
    simp only [lift,bind_ok] at hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have h1 := wrap_add_small platform r 1#usize (by simp; omega)
    have h2 := wrap_mul_small platform (Usize.wrapping_add r 1#usize) 16#usize
      (by rw [h1]; simp; omega)
    have h3 := wrap_add_small platform
      (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize) lane
      (by rw [h2,h1]; simp; omega)
    have hn := wrap_add_small platform lane 1#usize (by simp; omega)
    have hv : ((Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize).wrapping_add lane).val =
        (r.val+1)*16+lane.val := by rw [h3,h2,h1]; rfl
    dsimp only
    refine ⟨by rw [hn]; change lane.val+1 ≤ 16; omega, ?_, ?_⟩
    · intro k hk
      rw [hn] at hk
      change k < lane.val+1 at hk
      by_cases he : k = lane.val
      · subst k
        have ww := update_read_written b b' _ x (by
          rw [hv]; have hb : b.length = 256 := by simp [Array.length]
          rw [hb]; omega) hu
        rw [hv] at ww
        rw [ww, index_read _ _ _ hx, ← index_read _ _ _ ha]
      · have ff := update_read_frame b b' _ x ((r.val+1)*16+k)
          (by rw [hv]; omega) hu
        exact ff.trans (hi.2.1 k (by omega))
    · intro j hj
      exact (update_read_frame b b' _ x j (by rw [hv]; omega) hu).trans (hi.2.2 j hj)
  · rename_i hl
    change ¬lane.val < 16 at hl
    cases Result.ok_injective hh
    exact ⟨by intro k hk; exact hi.2.1 k (by omega),hi.2.2⟩

/-- All 11 rows, obtained from a loop invariant, never from a concrete round reduction. -/
theorem block_rounds_read (platform : I1.PlatformWord64) rounds block out
    (h : write_block_rounds_loop0 rounds block 0#usize = ok out) :
    ∀ t k, t < 11 → k < 16 → out[(t+1)*16+k]! = (rounds[t]!)[k]! := by
  apply writer_read_invariant
    (fun s => write_block_rounds_loop0.body rounds s.1 s.2)
    (fun s => s.2.val ≤ 11 ∧ ∀ t k, t < s.2.val → k < 16 →
      s.1[(t+1)*16+k]! = (rounds[t]!)[k]!)
    (fun b => ∀ t k, t < 11 → k < 16 → b[(t+1)*16+k]! = (rounds[t]!)[k]!)
    ?_ block 0#usize out ⟨by change (0:Nat) ≤ 11; decide,by intro t k ht; change t < 0 at ht; omega⟩ h
  intro b r res hi hh
  dsimp only at hi
  unfold write_block_rounds_loop0.body at hh
  split at hh
  · rename_i hr
    change r.val < 11 at hr
    obtain ⟨b',hb,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have row := block_round_row platform rounds b r b' hr hb
    have hn := wrap_add_small platform r 1#usize (by simp; omega)
    dsimp only
    refine ⟨by rw [hn]; change r.val+1 ≤ 11; omega, ?_⟩
    intro t k ht hk
    rw [hn] at ht
    change t < r.val+1 at ht
    by_cases he : t = r.val
    · subst t; exact row.1 k hk
    · exact (row.2 ((t+1)*16+k) (by omega)).trans (hi.2 t k (by omega) hk)
  · rename_i hr
    change ¬r.val < 11 at hr
    cases Result.ok_injective hh
    intro t k ht hk
    exact hi.2 t k (by omega) hk

theorem block_output_read (platform : I1.PlatformWord64) pre ab rounds out
    (h : write_block pre ab rounds = ok out) :
    ∀ k, k < 16 → out[176+k]! = (rounds[10]!)[k]! := by
  unfold write_block at h
  obtain ⟨b,_,h⟩ := I1.bind_returns _ _ _ h
  exact fun k hk => block_rounds_read platform rounds b out h 10 k (by decide) hk

#print axioms block_output_read
end I2
