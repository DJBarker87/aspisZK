import AspisSemanticMaskBasis
import AspisSemanticHorner
import AspisSemanticFrontierBytes
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding

/-- One descending step: the decrement is justified before the array read. -/
theorem mask_linears_step (point : Array aspis_core.field.QM31 10#usize)
    (s w : aspis_core.field.QM31) (i : Usize)
    (hs : CanonQM31 s) (hw : CanonQM31 w)
    (hp : ∀ j, CanonQM31 (arrayAt point j)) (hi : 0 < i.val) (hb : i.val ≤ 10) :
    ∃ s' w', selected_mask_linears_loop point s w i =
        selected_mask_linears_loop point s' w' (Usize.wrapping_sub i 1#usize) ∧
      CanonQM31 s' ∧ CanonQM31 w' ∧
      absQM31 s' = absQM31 s + absQM31 (arrayAt point ⟨i.val-1, by scalar_tac⟩) ∧
      absQM31 w' = absQM31 w + if i.val = 1 then 0 else absQM31 s' := by
  let k := Usize.wrapping_sub i 1#usize
  have hk : k.val = i.val - 1 := usize_sub_no_wrap i 1#usize (by scalar_tac)
  obtain ⟨s', hs', cs', es'⟩ := qm31_add_refines s
    (arrayAt point ⟨i.val-1, by scalar_tac⟩) hs (hp _)
  have hr : Array.index_usize point k = .ok (arrayAt point ⟨i.val-1, by scalar_tac⟩) := by
    simpa only [hk] using array_index_at point k (by rw [hk]; scalar_tac)
  have hg : i > 0#usize := by scalar_tac
  by_cases h1 : i.val = 1
  · have hz : k = 0#usize := by apply UScalar.val_eq_imp; simp only [hk, h1]; scalar_tac
    rw [hz] at hr
    refine ⟨s', w, ?_, cs', hw, es', ?_⟩
    · unfold selected_mask_linears_loop
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry, selected_mask_linears_loop.body, hg, ↓reduceIte,
        Aeneas.Std.lift, bind_ok, hr, hs', show Usize.wrapping_sub i 1#usize = k from rfl,
        hz, hr, hs', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · simp [h1]
  · obtain ⟨w', hw', cw', ew'⟩ := qm31_add_refines w s' hw cs'
    have hn : (k != 0#usize) = true := by scalar_tac
    refine ⟨s', w', ?_, cs', cw', es', ?_⟩
    · unfold selected_mask_linears_loop
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry, selected_mask_linears_loop.body, hg, ↓reduceIte,
        Aeneas.Std.lift, bind_ok, hr, hs', show Usize.wrapping_sub i 1#usize = k from rfl,
        hn, hw']
    · simpa only [h1, ↓reduceIte] using ew'

 theorem selected_mask_linears_refines (point : Array aspis_core.field.QM31 10#usize)
    (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ a b, selected_mask_linears point = .ok (a,b) ∧
      CanonQM31 a ∧ CanonQM31 b ∧
      absQM31 a = R0P.Mask.maskLinear 0 (fun j => absQM31 (arrayAt point j)) ∧
      absQM31 b = R0P.Mask.maskLinear 16 (fun j => absQM31 (arrayAt point j)) := by
  let s10 := aspis_core.field.QM31.ZERO
  let w10 := aspis_core.field.QM31.ZERO
  have cs10 : CanonQM31 s10 := qm31_zero_canon
  have cw10 : CanonQM31 w10 := qm31_zero_canon
  obtain ⟨s9, w9, h10, cs9, cw9, es9, ew9⟩ :=
    mask_linears_step point s10 w10 10#usize cs10 cw10 hp (by decide) (by decide)
  have hk10 : Usize.wrapping_sub 10#usize 1#usize = 9#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk10] at h10
  obtain ⟨s8, w8, h9, cs8, cw8, es8, ew8⟩ :=
    mask_linears_step point s9 w9 9#usize cs9 cw9 hp (by decide) (by decide)
  have hk9 : Usize.wrapping_sub 9#usize 1#usize = 8#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk9] at h9
  obtain ⟨s7, w7, h8, cs7, cw7, es7, ew7⟩ :=
    mask_linears_step point s8 w8 8#usize cs8 cw8 hp (by decide) (by decide)
  have hk8 : Usize.wrapping_sub 8#usize 1#usize = 7#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk8] at h8
  obtain ⟨s6, w6, h7, cs6, cw6, es6, ew6⟩ :=
    mask_linears_step point s7 w7 7#usize cs7 cw7 hp (by decide) (by decide)
  have hk7 : Usize.wrapping_sub 7#usize 1#usize = 6#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk7] at h7
  obtain ⟨s5, w5, h6, cs5, cw5, es5, ew5⟩ :=
    mask_linears_step point s6 w6 6#usize cs6 cw6 hp (by decide) (by decide)
  have hk6 : Usize.wrapping_sub 6#usize 1#usize = 5#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk6] at h6
  obtain ⟨s4, w4, h5, cs4, cw4, es4, ew4⟩ :=
    mask_linears_step point s5 w5 5#usize cs5 cw5 hp (by decide) (by decide)
  have hk5 : Usize.wrapping_sub 5#usize 1#usize = 4#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk5] at h5
  obtain ⟨s3, w3, h4, cs3, cw3, es3, ew3⟩ :=
    mask_linears_step point s4 w4 4#usize cs4 cw4 hp (by decide) (by decide)
  have hk4 : Usize.wrapping_sub 4#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk4] at h4
  obtain ⟨s2, w2, h3, cs2, cw2, es2, ew2⟩ :=
    mask_linears_step point s3 w3 3#usize cs3 cw3 hp (by decide) (by decide)
  have hk3 : Usize.wrapping_sub 3#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk3] at h3
  obtain ⟨s1, w1, h2, cs1, cw1, es1, ew1⟩ :=
    mask_linears_step point s2 w2 2#usize cs2 cw2 hp (by decide) (by decide)
  have hk2 : Usize.wrapping_sub 2#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk2] at h2
  obtain ⟨s0, w0, h1, cs0, cw0, es0, ew0⟩ :=
    mask_linears_step point s1 w1 1#usize cs1 cw1 hp (by decide) (by decide)
  have hk1 : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
    apply UScalar.val_eq_imp
    rw [usize_sub_no_wrap _ _ (by scalar_tac)]
    scalar_tac
  rw [hk1] at h1
  have hend : selected_mask_linears_loop point s0 w0 0#usize = .ok (s0,w0) := by
    unfold selected_mask_linears_loop
    rw [loop.eq_1]
    simp [selected_mask_linears_loop.body, Aeneas.Std.uncurry]
  obtain ⟨a, ha, ca, ea⟩ := qm31_mul_m31_refines s0 3#u32 cs0 (by unfold CanonM31 P; decide)
  obtain ⟨b, hb, cb, eb⟩ := qm31_mul_m31_refines w0 22#u32 cw0 (by unfold CanonM31 P; decide)
  obtain ⟨c, hc, cc, ec⟩ := qm31_mul_m31_refines s0 275#u32 cs0 (by unfold CanonM31 P; decide)
  obtain ⟨d, hd, cd, ed⟩ := qm31_mul_m31_refines w0 150#u32 cw0 (by unfold CanonM31 P; decide)
  obtain ⟨a', ha', ca', ea'⟩ := qm31_add_refines a b ca cb
  obtain ⟨b', hb', cb', eb'⟩ := qm31_add_refines c d cc cd
  refine ⟨a',b', ?_, ca',cb', ?_, ?_⟩
  · unfold selected_mask_linears
    rw [show STATE_ONLY_HIDING_SUMCHECK_ROUNDS = 10#usize from by unfold STATE_ONLY_HIDING_SUMCHECK_ROUNDS; rfl]
    rw [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, hend]
    simp only [Aeneas.Std.uncurry, bind_ok, ha, hb, ha', hc, hd, hb']
  all_goals
    simp only [ea', eb', ea, eb, ec, ed,
      es0, ew0, es1, ew1, es2, ew2, es3, ew3, es4, ew4, es5, ew5, es6, ew6, es7, ew7, es8, ew8, es9, ew9,
      s10, w10, absQM31_zero, absM31, R0P.Mask.maskLinear]
    simp [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_mul, map_ofNat]
    all_goals
      norm_num [arrayAt, Fin.val_ofNat]
      ring

#print axioms mask_linears_step
#print axioms selected_mask_linears_refines
end AspisRefine.Semantic
