import PhysicalTransport
import PathBlock
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem block_end_step (platform : I1.PlatformWord64) pre ab block lane out
    (hl : lane.val < 16)
    (h : write_block_ends_loop.body pre ab block lane =
      ok (.cont (out, Usize.wrapping_add lane 1#usize))) :
    out[lane.val]! = pre[lane.val]! ∧ out[192 + lane.val]! = ab[lane.val]! := by
  unfold write_block_ends_loop.body at h
  simp only [show lane < 16#usize from hl, ↓reduceIte, lift, bind_ok] at h
  obtain ⟨x,hx,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,hu1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨y,hy,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hu2,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  have ha := wrap_add_small platform 192#usize lane (by simp; omega)
  have f := update_read_frame block b1 lane x (192 + lane.val) (by omega) hu1
  have w1 := update_read_written block b1 lane x (by
      have hn : block.length = 256 := by simp [Array.length]
      rw [hn]
      omega) hu1
  have f2 := update_read_frame b1 out (Usize.wrapping_add 192#usize lane) y lane.val
    (by rw [ha]; change 192 + lane.val ≠ lane.val; omega) hu2
  have w2 := update_read_written b1 out (Usize.wrapping_add 192#usize lane) y
    (by
      have hn : b1.length = 256 := by simp [Array.length]
      rw [ha, hn]
      change 192 + lane.val < 256
      omega) hu2
  exact ⟨f2.trans (w1.trans (index_read _ _ _ hx)),
    by simpa [ha] using w2.trans (index_read _ _ _ hy)⟩

theorem block_end_step_frame (platform : I1.PlatformWord64) pre ab block lane out j
    (hl : lane.val < 16) (hj : lane.val ≠ j) (hj' : 192 + lane.val ≠ j)
    (h : write_block_ends_loop.body pre ab block lane =
      ok (.cont (out, Usize.wrapping_add lane 1#usize))) : out[j]! = block[j]! := by
  unfold write_block_ends_loop.body at h
  simp only [show lane < 16#usize from hl, ↓reduceIte, lift, bind_ok] at h
  obtain ⟨x,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1,hu1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨y,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hu2,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  have ha := wrap_add_small platform 192#usize lane (by simp; omega)
  exact (update_read_frame b1 out _ y j (by simpa [ha] using hj') hu2).trans
    (update_read_frame block b1 lane x j hj hu1)

theorem block_ends_loop_read (platform : I1.PlatformWord64) pre ab block out
    (h : write_block_ends_loop pre ab block 0#usize = ok out) :
    ∀ k, k < 16 → out[k]! = pre[k]! ∧ out[192+k]! = ab[k]! := by
  apply writer_read_invariant
    (fun p => write_block_ends_loop.body pre ab p.1 p.2)
    (fun p => p.2.val ≤ 16 ∧ ∀ k, k < p.2.val → p.1[k]! = pre[k]! ∧ p.1[192+k]! = ab[k]!)
    (fun b => ∀ k, k < 16 → b[k]! = pre[k]! ∧ b[192+k]! = ab[k]!)
    ?_ block 0#usize out ⟨by change (0:Nat) ≤ 16; decide, by intro k hk; simp at hk⟩ h
  intro b lane res hi hh
  dsimp only at hi
  have hs := hh
  unfold write_block_ends_loop.body at hh
  split at hh
  · rename_i hl
    change lane.val < 16 at hl
    simp only [lift,bind_ok] at hh
    obtain ⟨x,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨y,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2,_,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform lane 1#usize (by simp; omega)
    constructor
    · rw [hn]; change lane.val+1 ≤ 16; omega
    · intro k hk
      rw [hn] at hk
      change k < lane.val+1 at hk
      by_cases he : k = lane.val
      · subst k
        exact block_end_step platform pre ab b lane b2 hl hs
      · have old := hi.2 k (by omega)
        exact ⟨(block_end_step_frame platform pre ab b lane b2 k hl (by omega) (by omega) hs).trans old.1,
          (block_end_step_frame platform pre ab b lane b2 (192+k) hl (by omega) (by omega) hs).trans old.2⟩
  · rename_i hl
    change ¬lane.val < 16 at hl
    cases Result.ok_injective hh
    intro k hk
    exact hi.2 k (by omega)

/-- Round writes occupy only rows 1..11, so pre/absorb rows survive. -/
theorem block_round_lanes_frame (platform : I1.PlatformWord64) rounds block r lane out j
    (hr : r.val < 11) (hj : j < 16 ∨ 192 ≤ j)
    (h : write_block_rounds_loop0_loop0 rounds block r lane = ok out) : out[j]! = block[j]! := by
  apply writer_read_invariant
    (fun p => write_block_rounds_loop0_loop0.body rounds r p.1 p.2)
    (fun p => p.1[j]! = block[j]!) (fun b => b[j]! = block[j]!) ?_
    block lane out rfl h
  intro b lane res hi hh
  unfold write_block_rounds_loop0_loop0.body at hh
  split at hh
  · rename_i hl
    change lane.val < 16 at hl
    simp only [lift,bind_ok] at hh
    obtain ⟨a,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨x,_,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have h1 := wrap_add_small platform r 1#usize (by simp; omega)
    have h2 := wrap_mul_small platform (Usize.wrapping_add r 1#usize) 16#usize
      (by rw [h1]; simp; omega)
    have h3 := wrap_add_small platform
      (Usize.wrapping_mul (Usize.wrapping_add r 1#usize) 16#usize) lane
      (by rw [h2,h1]; simp; omega)
    exact (update_read_frame b b' _ x j (by rw [h3,h2,h1]; change (r.val+1)*16+lane.val ≠ j; omega) hu).trans hi
  · cases Result.ok_injective hh
    exact hi

theorem block_rounds_frame (platform : I1.PlatformWord64) rounds block out j
    (hj : j < 16 ∨ 192 ≤ j)
    (h : write_block_rounds_loop0 rounds block 0#usize = ok out) : out[j]! = block[j]! := by
  apply writer_read_invariant
    (fun p => write_block_rounds_loop0.body rounds p.1 p.2)
    (fun p => p.2.val ≤ 11 ∧ p.1[j]! = block[j]!) (fun b => b[j]! = block[j]!) ?_
    block 0#usize out ⟨by change (0:Nat) ≤ 11; decide, rfl⟩ h
  intro b r res hi hh
  dsimp only at hi
  unfold write_block_rounds_loop0.body at hh
  split at hh
  · rename_i hr
    change r.val < 11 at hr
    obtain ⟨b',hw,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform r 1#usize (by simp; omega)
    exact ⟨by rw [hn]; change r.val+1 ≤ 11; omega,
      (block_round_lanes_frame platform rounds b r 0#usize b' j hr hj hw).trans hi.2⟩
  · cases Result.ok_injective hh
    exact hi.2

theorem block_ends_read (platform : I1.PlatformWord64) pre ab rounds out
    (h : write_block pre ab rounds = ok out) :
    ∀ k, k < 16 → out[k]! = pre[k]! ∧ out[192+k]! = ab[k]! := by
  unfold write_block at h
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  have old := block_ends_loop_read platform pre ab _ b hb
  intro k hk
  exact ⟨(block_rounds_frame platform rounds b out k (Or.inl hk) h).trans (old k hk).1,
    (block_rounds_frame platform rounds b out (192+k) (Or.inr (by omega)) h).trans (old k hk).2⟩

#print axioms block_ends_read
end I2
