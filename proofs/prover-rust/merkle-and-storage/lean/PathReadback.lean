import PathLane
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- One lane changes exactly its three addresses; all other reads survive. -/
theorem path_lane_frame (platform : I1.PlatformWord64) current left right buf base lane b (j : Nat)
    (hb : base.val ≤ 1500) (hl : lane.val < 8)
    (h1 : base.val + 1 + lane.val ≠ j)
    (h2 : base.val + 16 + lane.val ≠ j)
    (h3 : base.val + 24 + lane.val ≠ j)
    (h : write_path_level_loop.body current left right base buf lane =
      ok (.cont (b, lane.wrapping_add 1#usize))) : b[j]! = buf[j]! := by
  unfold write_path_level_loop.body at h
  simp only [show lane < 8#usize from hl, ↓reduceIte, lift, bind_ok] at h
  obtain ⟨x, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b1, hu1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨y, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, hu2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨z, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3, hu3, h⟩ := I1.bind_returns _ _ _ h
  have a1 := wrap_add_small platform base 1#usize (by simp; omega)
  have a16 := wrap_add_small platform base 16#usize (by simp; omega)
  have a24 := wrap_add_small platform (base.wrapping_add 16#usize) 8#usize
    (by rw [a16]; simp; omega)
  have c1 := wrap_add_small platform (base.wrapping_add 1#usize) lane
    (by rw [a1]; simp; omega)
  have c16 := wrap_add_small platform (base.wrapping_add 16#usize) lane
    (by rw [a16]; simp; omega)
  have c24 := wrap_add_small platform ((base.wrapping_add 16#usize).wrapping_add 8#usize) lane
    (by rw [a24, a16]; simp; omega)
  have f1 := update_read_frame buf b1 ((base.wrapping_add 1#usize).wrapping_add lane) x j (by simpa [c1, a1] using h1) hu1
  have f2 := update_read_frame b1 b2 ((base.wrapping_add 16#usize).wrapping_add lane) y j (by simpa [c16, a16] using h2) hu2
  have f3 := update_read_frame b2 b3 (((base.wrapping_add 16#usize).wrapping_add 8#usize).wrapping_add lane) z j (by simpa [c24, a24, a16] using h3) hu3
  cases Result.ok_injective h
  exact f3.trans (f2.trans f1)

def PathLaneReads (base : Usize) (current left right : Array U32 8#usize)
    (buf : Array U32 1536#usize) (k : Nat) : Prop :=
  buf[base.val + 1 + k]! = current[k]! ∧
  buf[base.val + 16 + k]! = left[k]! ∧
  buf[base.val + 24 + k]! = right[k]!

/-- Complete readback of all eight lanes, on this single successful loop return. -/
theorem path_lanes_read (platform : I1.PlatformWord64) current left right buf base out
    (hb : base.val ≤ 1500)
    (h : write_path_level_loop current left right buf base 0#usize = ok out) :
    ∀ k, k < 8 → PathLaneReads base current left right out k := by
  apply writer_read_invariant
    (fun p => write_path_level_loop.body current left right base p.1 p.2)
    (fun p => p.2.val ≤ 8 ∧ ∀ k, k < p.2.val → PathLaneReads base current left right p.1 k)
    (fun b => ∀ k, k < 8 → PathLaneReads base current left right b k)
    ?_ buf 0#usize out ⟨by change (0 : Nat) ≤ 8; decide, by intro k hk; simp at hk⟩ h
  intro b lane r hi hh
  dsimp only at hi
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
    have hn := wrap_add_small platform lane 1#usize (by simp; omega)
    constructor
    · rw [hn]; change lane.val + 1 ≤ 8; omega
    · intro k hk
      rw [hn] at hk
      change k < lane.val + 1 at hk
      by_cases he : k = lane.val
      · subst k
        exact path_lane_read platform current left right b base lane b3 hb hl hs
      · have hk' : k < lane.val := by omega
        have old := hi.2 k hk'
        have f1 := path_lane_frame platform current left right b base lane b3
          (base.val + 1 + k) hb hl (by omega) (by omega) (by omega) hs
        have f2 := path_lane_frame platform current left right b base lane b3
          (base.val + 16 + k) hb hl (by omega) (by omega) (by omega) hs
        have f3 := path_lane_frame platform current left right b base lane b3
          (base.val + 24 + k) hb hl (by omega) (by omega) (by omega) hs
        exact ⟨f1.trans old.1, f2.trans old.2.1, f3.trans old.2.2⟩
  · rename_i hl
    change ¬lane.val < 8 at hl
    cases Result.ok_injective hh
    intro k hk
    exact hi.2 k (by omega)

#print axioms path_lane_frame
#print axioms path_lanes_read
end I2
