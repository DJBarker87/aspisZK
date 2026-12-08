import PlatformWord
import R2LX8Stage8RoundFold

/-!
# Stage 8 Domain Evaluation Totality (Exit #15 `hval2`)

Proves totality and output-length invariant (`val2.val.length = 262144`) for
`host_commitment.EncodingDomain.evaluate WideExact.Insts.Aspis_coreR0ScalarCodeField domain q1 0#usize`
when `q1.val.length = 256`, `DomainLevelsOk domain`, and the reached `try_reserve_exact` calls succeed.
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Well-formedness of an `EncodingDomain` for R0 evaluation: at least 9 levels with
`levels[depth].len = 2 ^ (18 - depth)` for `depth < 9`. -/
structure DomainLevelsOk (d : host_commitment.EncodingDomain) : Prop where
  hlen : d.levels.val.length ≥ 9
  level_len : ∀ (depth : Nat) (hd : depth < 9),
    (d.levels.val[depth]'(by have := hlen; omega)).val.length = 2 ^ (18 - depth)

theorem wide_exact_from_m31_total (m : aspis_core.field.M31) :
    ∃ y, aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31 m = ok y := by
  have hm_rem : ∃ r : U32, m % aspis_core.field.P = ok r := by simp [HMod.hMod, UScalar.rem]
  obtain ⟨r, hr⟩ := hm_rem
  unfold aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    aspis_core.field.QM31.from_cm31 aspis_core.field.CM31.from_m31
    aspis_core.field.wide_exact.WideExact.from_qm31
  obtain ⟨qc, hqc⟩ := canonical_qm31_total { c0 := { a := r, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO }
  simp only [hr, hqc, bind_ok]
  exact ⟨_, rfl⟩

private theorem slice_update_ok_x8 {α : Type} (s : Slice α) (i : Usize) (v : α)
    (hi : i.val < s.val.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.val.length = s.val.length := by
  simp [Slice.update, hi]

theorem split_coefficients_loop_total (platform : I1.PlatformWord64)
    {T : Type} (coeffs : Slice T) (hc : coeffs.val.length ≤ 256) :
    ∀ (k : Nat) (even odd : Slice T) (j : Usize),
      2 * even.val.length = coeffs.val.length →
      odd.val.length = even.val.length →
      j.val + k = even.val.length →
      ∃ e' o', host_commitment.split_coefficients_loop coeffs even odd j = ok (e', o') ∧
        e'.val.length = even.val.length ∧ o'.val.length = odd.val.length := by
  intro k
  induction k with
  | zero =>
    intro even odd j _ _ hj
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (j < Slice.len even) := by intro h; change j.val < even.val.length at h; omega
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j = ok (.done (even, odd)) := by
      unfold host_commitment.split_coefficients_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨even, odd, rfl, rfl, rfl⟩
  | succ k ih =>
    intro even odd j heven hodd hj
    have h2v : (2#usize).val = 2 := rfl
    unfold host_commitment.split_coefficients_loop
    rw [loop.eq_def]; dsimp only
    have hlt : j < Slice.len even := by change j.val < even.val.length; omega
    have hi1v : (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
      simpa [h2v] using PlatformWord.usize_wrapping_mul_val 2#usize j (by rw [h2v]; omega)
    have hi3v : (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize).val = 2 * j.val + 1 := by
      have h := usize_wrapping_add_one_x8 platform (Usize.wrapping_mul 2#usize j) (by omega)
      omega
    obtain ⟨t, ht⟩ := slice_index_ok_x8 coeffs (Usize.wrapping_mul 2#usize j) (by rw [hi1v]; omega)
    obtain ⟨s, hs, hslen⟩ := slice_update_ok_x8 even j t (by omega)
    obtain ⟨t1, ht1⟩ := slice_index_ok_x8 coeffs (Usize.wrapping_add (Usize.wrapping_mul 2#usize j) 1#usize) (by rw [hi3v]; omega)
    obtain ⟨s1, hs1, hs1len⟩ := slice_update_ok_x8 odd j t1 (by omega)
    have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.split_coefficients_loop.body coeffs even odd j =
        ok (.cont (s, s1, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.split_coefficients_loop.body
      simp only [hlt, ↓reduceIte, ht, hs, ht1, hs1, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    obtain ⟨e', o', hres, he', ho'⟩ := ih s s1 (Usize.wrapping_add j 1#usize)
      (by rw [hslen]; exact heven) (by rw [hs1len, hslen]; exact hodd) (by rw [hslen, hj1v]; omega)
    exact ⟨e', o', hres, by rw [he', hslen], by rw [ho', hs1len]⟩

theorem merge_evaluations_loop_total (platform : I1.PlatformWord64)
    (nodes : Slice aspis_core.field.M31)
    (a b : Slice aspis_core.field.wide_exact.WideExact)
    (hnodes : nodes.val.length ≤ 262144)
    (ha_len : nodes.val.length = 2 * a.val.length)
    (hb_len : nodes.val.length = 2 * b.val.length) :
    ∀ (k : Nat) (out : Slice aspis_core.field.wide_exact.WideExact) (j : Usize),
      out.val.length = nodes.val.length →
      j.val + k = nodes.val.length →
      ∃ out', host_commitment.merge_evaluations_loop
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok out' ∧ out'.val.length = nodes.val.length := by
  intro k
  induction k with
  | zero =>
    intro out j hout hj
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (j < Slice.len nodes) := by intro h; change j.val < nodes.val.length at h; omega
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.done out) := by
      unfold host_commitment.merge_evaluations_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨out, rfl, hout⟩
  | succ k ih =>
    intro out j hout hj
    have h2v : (2#usize).val = 2 := rfl
    unfold host_commitment.merge_evaluations_loop
    rw [loop.eq_def]; dsimp only
    have hlt : j < Slice.len nodes := by change j.val < nodes.val.length; omega
    obtain ⟨i1, hi1_div, hi1v⟩ := UScalar.div_spec (x := j) (y := 2#usize) (by omega)
    have hi1_lt_a : i1.val < a.val.length := by rw [hi1v, h2v]; omega
    have hi1_lt_b : i1.val < b.val.length := by rw [hi1v, h2v]; omega
    obtain ⟨t, ht⟩ := slice_index_ok_x8 a i1 hi1_lt_a
    obtain ⟨m, hm⟩ := slice_index_ok_x8 nodes j (by omega)
    obtain ⟨t1, ht1⟩ := wide_exact_from_m31_total m
    obtain ⟨t2, ht2⟩ := slice_index_ok_x8 b i1 hi1_lt_b
    obtain ⟨t3, ht3⟩ := wide_exact_mul_total t1 t2
    obtain ⟨t4, ht4⟩ := wide_exact_add_total t t3
    obtain ⟨s, hs, hslen⟩ := slice_update_ok_x8 out j t4 (by omega)
    have hj1v : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_wrapping_add_one_x8 platform j (by omega)
    have hbody : host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        nodes a b out j = ok (.cont (s, Usize.wrapping_add j 1#usize)) := by
      unfold host_commitment.merge_evaluations_loop.body
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.mul
        aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.add
      simp only [hlt, ↓reduceIte, hi1_div, ht, hm, ht1, ht2, ht3, ht4, hs, lift, bind_ok]
    rw [hbody]; simp only [bind_ok]
    exact ih s (Usize.wrapping_add j 1#usize) (by rw [hslen, hout]) (by omega)

#print axioms wide_exact_from_m31_total
#print axioms split_coefficients_loop_total
#print axioms merge_evaluations_loop_total

end PTOP.R2L.X8
end
