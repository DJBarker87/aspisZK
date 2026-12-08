import R2LX8EvalHelpers

/-!
# Stage 8 Domain Evaluation Main Induction (Exit #15 `hval2`)
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem deref_mut_bind_x8 {T R : Type} (v : alloc.vec.Vec T)
    (k : Slice T → (Slice T → alloc.vec.Vec T) → Result R) :
    (do let (s, back) ← lift (alloc.vec.Vec.deref_mut v); k s back) =
    k v.slice (fun s => { slice := s }) := by
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_eq, bind_ok]; rfl

private theorem lift_bind_x8 {A R : Type} (x : A) (k : A → Result R) :
    (do let y ← lift x; k y) = k x := by
  simp only [lift, bind_tc_eq, bind_ok]

private theorem pair_bind_ok_x8 {A B R : Type} {m : Result (A × B)} {a : A} {b : B}
    (hm : m = ok (a, b)) (k : A → B → Result R) :
    (do let (x, y) ← m; k x y) = k a b := by
  rw [hm]; simp only [bind_tc_eq, bind_ok]; rfl

private theorem encoding_domain_evaluate_ind (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (htry : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∀ (k : Nat), k ≤ 8 →
      ∀ (coeffs : Slice aspis_core.field.wide_exact.WideExact) (depth : Usize),
        depth.val + k = 8 →
        coeffs.val.length = 2 ^ k →
        ∃ val, host_commitment.EncodingDomain.evaluate
          aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
          domain coeffs depth = ok (.Ok val) ∧
          val.val.length = 2 ^ (18 - depth.val) := by
  intro k
  induction k with
  | zero =>
    intro _ coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hpow_le : 2 ^ (18 - depth.val) ≤ 262144 := by
      have : 18 - depth.val ≤ 18 := by omega
      calc 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hlen1 : Slice.len coeffs = 1#usize := by
      apply UScalar.eq_of_val_eq; simpa [Slice.len, h1v] using hclen
    obtain ⟨t, ht⟩ := slice_index_ok_x8 coeffs 0#usize (by rw [h0v, hclen]; decide)
    obtain ⟨res, hfill, hreslen⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len v) t (htry _ (by rw [hcount_val]; exact hpow_le))
    rw [host_commitment.EncodingDomain.evaluate]
    dsimp only [v] at hfill
    simp only [hv_idx, hlen1, ↓reduceIte, ht,
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField,
      hfill, bind_ok]
    exact ⟨res, rfl, by rw [hreslen, hcount_val]⟩
  | succ m ih =>
    intro hkm coeffs depth hdepth hclen
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have hd_lt : depth.val < domain.levels.slice.val.length := by
      change depth.val < domain.levels.val.length; have := hdom.1; omega
    have hv_idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec aspis_core.field.M31)) domain.levels depth =
        ok (domain.levels.slice.val[depth.val]'hd_lt) := by
      simp only [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize,
        Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hd_lt]
    let v := domain.levels.slice.val[depth.val]'hd_lt
    have hvlen : v.val.length = 2 ^ (18 - depth.val) := hdom.level_len depth.val (by omega)
    have hcount_val : (alloc.vec.Vec.len v).val = 2 ^ (18 - depth.val) := hvlen
    have hpow_le : 2 ^ (18 - depth.val) ≤ 262144 := by
      have : 18 - depth.val ≤ 18 := by omega
      calc 2 ^ (18 - depth.val) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) this
        _ = 262144 := by decide
    have hpow_c_le : 2 ^ (m + 1) ≤ 256 := by
      calc 2 ^ (m + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hkm
        _ = 256 := by decide
    have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hne1 : Slice.len coeffs ≠ 1#usize := by
      intro h
      have hv := congrArg UScalar.val h
      change coeffs.val.length = (1#usize).val at hv
      omega
    obtain ⟨i2, hi2_div, hi2v⟩ := UScalar.div_spec (x := Slice.len coeffs) (y := 2#usize) (by omega)
    have hi2_eq : i2.val = 2 ^ m := by
      have : i2.val = coeffs.val.length / 2 := by simpa [Slice.len, h2v] using hi2v
      rw [this, hclen, Nat.pow_succ]; omega
    let t0 := aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField.ZERO
    obtain ⟨val, hfill_val, hval_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) i2 t0 (htry _ (by omega))
    obtain ⟨val1, hfill_val1, hval1_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len val) t0 (htry _ (by change val.val.length ≤ 262144; omega))
    obtain ⟨s2, s3, hsplit, hs2len, hs3len⟩ := split_coefficients_loop_total platform coeffs (by omega)
      (2 ^ m) val.slice val1.slice 0#usize
      (by change 2 * val.val.length = coeffs.val.length; rw [hval_len, hi2_eq, hclen, Nat.pow_succ]; omega)
      (by change val1.val.length = val.val.length; rw [hval1_len]; rfl)
      (by change (0#usize).val + 2 ^ m = val.val.length; rw [h0v, hval_len, hi2_eq]; omega)
    have hd1v : (Usize.wrapping_add depth 1#usize).val = depth.val + 1 :=
      usize_wrapping_add_one_x8 platform depth (by omega)
    let val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s2 }
    let val4 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact := { slice := s3 }
    have hval2_len : (alloc.vec.Vec.deref val2).val.length = 2 ^ m := by
      simp only [val2, alloc.vec.Vec.deref, Slice.from_val]
      change s2.val.length = 2 ^ m; rw [hs2len]; change val.val.length = 2 ^ m; omega
    have hval4_len : (alloc.vec.Vec.deref val4).val.length = 2 ^ m := by
      simp only [val4, alloc.vec.Vec.deref, Slice.from_val]
      change s3.val.length = 2 ^ m; rw [hs3len]; change val1.val.length = 2 ^ m; rw [hval1_len]; change val.val.length = 2 ^ m; omega
    obtain ⟨val3, hev1, hval3_len⟩ := ih (by omega) (alloc.vec.Vec.deref val2)
      (Usize.wrapping_add depth 1#usize) (by omega) hval2_len
    obtain ⟨val5, hev2, hval5_len⟩ := ih (by omega) (alloc.vec.Vec.deref val4)
      (Usize.wrapping_add depth 1#usize) (by omega) hval4_len
    obtain ⟨val6, hfill_val6, hval6_len⟩ := heap_filled_total
      aspis_core.field.wide_exact.WideExact.Insts.CoreMarkerCopy
      (fun _ => rfl) (alloc.vec.Vec.len v) t0 (htry _ (by rw [hcount_val]; exact hpow_le))
    have h2pow : 2 ^ (18 - depth.val) = 2 * 2 ^ (18 - (depth.val + 1)) := by
      have : 18 - depth.val = (18 - (depth.val + 1)) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    obtain ⟨s10, hmerge, hs10_len⟩ := merge_evaluations_loop_total platform
      (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref val3) (alloc.vec.Vec.deref val5)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hvlen, hval3_len, hd1v, h2pow])
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; rw [hvlen, hval5_len, hd1v, h2pow])
      v.val.length val6.slice 0#usize
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; change val6.val.length = v.val.length; rw [hval6_len]; rfl)
      (by simp only [alloc.vec.Vec.deref, Slice.from_val]; omega)
    refine ⟨{ slice := s10 }, ?_, ?_⟩
    · rw [host_commitment.EncodingDomain.evaluate]
      dsimp only [v, t0] at hfill_val hfill_val1 hfill_val6 hmerge
      dsimp only [val2, val4] at hev1 hev2
      simp only [hv_idx, hne1, ↓reduceIte, hi2_div,
        hfill_val, hfill_val1, core.result.Result.Insts.CoreOpsTry.branch,
        host_commitment.split_coefficients, host_commitment.merge_evaluations,
        bind_ok]
      rw [deref_mut_bind_x8, deref_mut_bind_x8, pair_bind_ok_x8 hsplit]
      rw [lift_bind_x8]
      simp only [hev1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [lift_bind_x8]
      simp only [hev2, hfill_val6, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [deref_mut_bind_x8]
      simp only [hmerge, bind_ok]
    · change s10.val.length = 2 ^ (18 - depth.val)
      rw [hs10_len]; simp only [alloc.vec.Vec.deref, Slice.from_val]; exact hvlen

/-- Exit #15 (`hval2`): `EncodingDomain.evaluate WideExact domain q1 0#usize` returns `ok (.Ok val2)`
with `val2.val.length = 262144` when `q1.val.length = 256` and `DomainLevelsOk domain`. -/
theorem encoding_domain_evaluate_wide_exact_total (platform : I1.PlatformWord64)
    (domain : host_commitment.EncodingDomain) (hdom : DomainLevelsOk domain)
    (q1 : Slice aspis_core.field.wide_exact.WideExact) (hq1 : q1.val.length = 256)
    (htry : ∀ (n : Usize), n.val ≤ 262144 →
      ∃ out, alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new aspis_core.field.wide_exact.WideExact) n = ok (.Ok (), out) ∧
        out.val = []) :
    ∃ val2, host_commitment.EncodingDomain.evaluate
      aspis_core.field.wide_exact.WideExact.Insts.Aspis_coreR0ScalarCodeField
      domain q1 0#usize = ok (.Ok val2) ∧ val2.val.length = 262144 := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨val2, hval2, hlen⟩ := encoding_domain_evaluate_ind platform domain hdom htry 8 (le_refl 8)
    q1 0#usize (by omega) (by rw [hq1]; decide)
  exact ⟨val2, hval2, by rw [hlen, h0v]; decide⟩

#print axioms encoding_domain_evaluate_wide_exact_total

end PTOP.R2L.X8
end
