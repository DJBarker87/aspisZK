import WriterPrinciples
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem wrap_add_small (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 65536) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simp [Usize.size, Usize.numBits, platform, I1.PlatformWord64] at *
  omega

/-- The innermost path writer cannot change cells outside its two-row region.
This is a supporting closure; it is not the 72-link PathClosure. -/
def PathFrameClosure : Prop :=
  ∀ (_platform : I1.PlatformWord64) current left right buf base lane out (j : Nat),
    base.val ≤ 1500 → (j < base.val ∨ base.val + 32 ≤ j) →
    write_path_level_loop current left right buf base lane = ok out →
    out[j]! = buf[j]!

theorem path_frame_closed : PathFrameClosure := by
  intro platform current left right initial base lane out j hb hj h
  apply writer_read_invariant
    (fun p => write_path_level_loop.body current left right base p.1 p.2)
    (fun p => p.1[j]! = initial[j]!) (fun b => b[j]! = initial[j]!)
    ?_ initial lane out rfl h
  intro buf lane r hi hh
  unfold write_path_level_loop.body at hh
  split at hh
  · rename_i hl
    simp only [lift, bind_ok] at hh
    obtain ⟨x, hx, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b1, hu1, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨y, hy, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b2, hu2, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨z, hz, hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b3, hu3, hh⟩ := I1.bind_returns _ _ _ hh
    change lane.val < 8 at hl
    have a1 := wrap_add_small platform base 1#usize (by simp; omega)
    have a16 := wrap_add_small platform base 16#usize (by simp; omega)
    have a24 := wrap_add_small platform (base.wrapping_add 16#usize) 8#usize
      (by simp only [a16]; simp; omega)
    have c1 := wrap_add_small platform (base.wrapping_add 1#usize) lane
      (by rw [a1]; simp; omega)
    have c16 := wrap_add_small platform (base.wrapping_add 16#usize) lane
      (by rw [a16]; simp; omega)
    have c24 := wrap_add_small platform ((base.wrapping_add 16#usize).wrapping_add 8#usize) lane
      (by rw [a24, a16]; simp; omega)
    have e1 := update_read_frame _ _ _ _ j (by rw [c1, a1]; simp; omega) hu1
    have e2 := update_read_frame _ _ _ _ j (by rw [c16, a16]; simp; omega) hu2
    have e3 := update_read_frame _ _ _ _ j (by rw [c24, a24, a16]; simp; omega) hu3
    have he := Result.ok_injective hh
    subst r
    exact e3.trans (e2.trans (e1.trans hi))
  · have he := Result.ok_injective hh
    subst r
    exact hi

#print axioms path_frame_closed
end I2
