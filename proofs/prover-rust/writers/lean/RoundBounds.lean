import LoopReturn
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem array_update_preserves {α : Type} {n : Usize} (P : α → Prop)
    (a : Array α n) (ha : ∀ x ∈ a.val, P x) (i : Usize) (x : α) (hx : P x)
    (b : Array α n) (h : Array.update a i x = ok b) : ∀ y ∈ b.val, P y := by
  unfold Array.update at h
  split at h
  · simp at h
  · have he := Result.ok_injective h
    rw [← he]
    simpa only [Array.from_val] using list_set_preserves P a.val ha i.val x hx

theorem update_return_canonical {n : Usize} (a b : Array U32 n) (ha : CanonArray a)
    (i : Usize) (x : U32) (hx : CanonM x) (h : Array.update a i x = ok b) : CanonArray b :=
  array_update_preserves CanonM a ha i x hx b h

theorem external_linear_return (platform : PlatformWord64) (a b : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.external_linear a = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.external_linear at h
  obtain ⟨g, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨s, _, h⟩ := bind_returns _ _ _ h
  have hs := ext_add_spec platform g s
  rw [h] at hs
  exact (spec_ok _).mp hs

theorem internal_loop_return (state : Array U32 16#usize) (shifts : Array U32 15#usize)
    (full : U32) (out : Array U32 16#usize) (i : Usize) (hout : CanonArray out)
    (b : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.internal_linear_loop state shifts full out i = ok b) :
    CanonArray b := by
  have hs := loop_return_invariant
    (fun p : Array U32 16#usize × Usize =>
      aspis_r0_poseidon_copy.internal_linear_loop.body state shifts full p.1 p.2)
    (fun p => CanonArray p.1) CanonArray (by
      rintro ⟨out, i⟩ hout r hr
      unfold aspis_r0_poseidon_copy.internal_linear_loop.body at hr
      split at hr
      · simp only [lift, bind_ok] at hr
        obtain ⟨x, _, hr⟩ := bind_returns _ _ _ hr
        obtain ⟨s, _, hr⟩ := bind_returns _ _ _ hr
        obtain ⟨rem, hrem, hr⟩ := bind_returns _ _ _ hr
        have hc := narrow_canonical rem (rem_p_bound _ _ rem
          (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]) hrem)
        obtain ⟨out', hu, hr⟩ := bind_returns _ _ _ hr
        have hout' := update_return_canonical out out' hout _ _ hc hu
        have he := Result.ok_injective hr
        subst r
        exact hout'
      · have he := Result.ok_injective hr
        subst r
        exact hout)
    (out, i) hout b h
  exact hs

theorem internal_linear_return (a b : Array U32 16#usize) (shifts : Array U32 15#usize)
    (h : aspis_r0_poseidon_copy.internal_linear a shifts = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.internal_linear at h
  obtain ⟨part, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨x, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨full, _, h⟩ := bind_returns _ _ _ h
  simp only [lift, bind_ok] at h
  obtain ⟨rem, hrem, h⟩ := bind_returns _ _ _ h
  have hc := narrow_canonical rem (rem_p_bound _ _ rem
    (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]) hrem)
  obtain ⟨out, hu, h⟩ := bind_returns _ _ _ h
  have hout := update_return_canonical _ out
    (array_repeat_canonical _ _ (by simp [CanonM])) _ _ hc hu
  exact internal_loop_return a _ full out _ hout b h

theorem full_round_return (platform : PlatformWord64) (a c b : Array U32 16#usize)
    (h : aspis_r0_poseidon_copy.full_round a c = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.full_round at h
  obtain ⟨s, _, h⟩ := bind_returns _ _ _ h
  exact external_linear_return platform s b h

theorem internal_round_return (a b : Array U32 16#usize) (c : U32) (shifts : Array U32 15#usize)
    (h : aspis_r0_poseidon_copy.internal_round a c shifts = ok b) : CanonArray b := by
  unfold aspis_r0_poseidon_copy.internal_round at h
  obtain ⟨x, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨y, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨z, _, h⟩ := bind_returns _ _ _ h
  obtain ⟨s, _, h⟩ := bind_returns _ _ _ h
  exact internal_linear_return s b shifts h

#print axioms array_update_preserves
#print axioms external_linear_return
#print axioms internal_loop_return
#print axioms internal_linear_return
#print axioms full_round_return
#print axioms internal_round_return
end I1
