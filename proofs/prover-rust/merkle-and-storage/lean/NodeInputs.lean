import BlockOutput
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Eight ordered stores, with exact write and frame supplied for this body. -/
theorem eight_store_read (platform : I1.PlatformWord64)
    (body : Array U32 16#usize × Usize → Result (ControlFlow (Array U32 16#usize × Usize) (Array U32 16#usize)))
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

theorem node_absorb_read (platform : I1.PlatformWord64) left ab
    (h : node_absorb left = ok ab) : ∀ k, k < 8 → ab[k]! = left[k]! := by
  unfold node_absorb node_absorb_loop at h
  suffices hh : ∀ k, k < 8 → ab[0+k]! = left[k]! by simpa only [Nat.zero_add] using hh
  apply eight_store_read platform (fun s => node_absorb_loop.body left s.1 s.2) left 0 _ ab ?_ ?_ h
  · intro b i res hi hh
    unfold node_absorb_loop.body at hh
    simp only [show i < 8#usize from hi,↓reduceIte,lift,bind_ok] at hh
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    refine ⟨b',rfl,?_,?_⟩
    · simpa only [Nat.zero_add] using (update_read_written b b' i x (by simpa [Array.length] using (show i.val < 16 by omega)) hu).trans (index_read _ _ _ hx)
    · intro j hj
      exact update_read_frame b b' i x j (by simpa only [Nat.zero_add] using hj) hu
  · intro b i res hi hh
    unfold node_absorb_loop.body at hh
    simp only [show ¬i < 8#usize from hi,↓reduceIte] at hh
    exact (Result.ok_injective hh).symm

theorem node_pre_loop_read (platform : I1.PlatformWord64) right pre
    (h : node_pre_loop right (Array.repeat 16#usize 0#u32) 0#usize = ok pre) :
    ∀ k, k < 8 → pre[8+k]! = right[k]! := by
  unfold node_pre_loop at h
  apply eight_store_read platform (fun s => node_pre_loop.body right s.1 s.2) right 8 _ pre ?_ ?_ h
  · intro b i res hi hh
    unfold node_pre_loop.body at hh
    simp only [show i < 8#usize from hi,↓reduceIte,lift,bind_ok] at hh
    obtain ⟨x,hx,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform 8#usize i (by simp; omega)
    change (Usize.wrapping_add 8#usize i).val = 8+i.val at hn
    refine ⟨b',rfl,?_,?_⟩
    · have hw := update_read_written b b' (Usize.wrapping_add 8#usize i) x
        (by rw [hn]; simpa [Array.length] using (show 8+i.val < 16 by omega)) hu
      rw [hn] at hw
      exact hw.trans (index_read _ _ _ hx)
    · intro j hj
      exact update_read_frame b b' _ x j (by rw [hn]; exact hj) hu
  · intro b i res hi hh
    unfold node_pre_loop.body at hh
    simp only [show ¬i < 8#usize from hi,↓reduceIte] at hh
    exact (Result.ok_injective hh).symm

/-- Retain the actual tweak addition, without silently assuming canonical inputs. -/
theorem node_pre_read (platform : I1.PlatformWord64) right pre
    (h : node_pre right = ok pre) :
    (∀ k, k < 7 → pre[8+k]! = right[k]!) ∧
    ∃ tweaked, m31_add right[7]! TWEAK = ok tweaked ∧ pre[15]! = tweaked := by
  unfold node_pre at h
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨x,hx,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨t,ht,h⟩ := I1.bind_returns _ _ _ h
  rw [index_read _ _ _ hx] at ht
  refine ⟨?_,t,ht,?_⟩
  · intro k hk
    exact (update_read_frame b pre 15#usize t (8+k) (by change 15 ≠ 8+k; omega) h).trans
      (node_pre_loop_read platform right b hb k (by omega))
  · exact update_read_written b pre 15#usize t (by simp [Array.length]) h

#print axioms node_absorb_read
#print axioms node_pre_read
end I2
