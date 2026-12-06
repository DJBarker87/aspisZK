import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldWeightedSum
import Pin3FoldPrefixWeights
import Pin3FoldPackSuffix
import Pin3FoldTrailingBool

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem usize_wrapping_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  have hb : b.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact b.hBounds
  have h1 : a.val + (UScalar.size .Usize - b.val) = UScalar.size .Usize + (a.val - b.val) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem usize_cast_u32_val (x : Usize) (h : x.val < 4294967296) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

private theorem carried_claims_loop_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (q : Array aspis_core.field.QM31 10#usize)
    (trailing suffix : Usize) (weights : alloc.vec.Vec aspis_core.field.QM31)
    (htr : trailing.val ≤ 10)
    (hsuf_lt : suffix.val < 2 ^ trailing.val)
    (hsuf : ∀ c, 10 - trailing.val ≤ c → c < 10 →
      absQM31 q.val[c]! = if suffix.val / 2 ^ (10 - 1 - c) % 2 = 0 then 0 else 1)
    (hw_len : weights.val.length = 2 ^ (10 - trailing.val))
    (cw : ∀ x ∈ weights.val, CanonQM31 x)
    (hw_acc : ∀ p < 2 ^ (10 - trailing.val),
      absQM31 weights.val[p]! = prefixWeights (fun k => absQM31 q.val[k]!) (10 - trailing.val) p)
    (n : Nat) (out : Array aspis_core.field.QM31 29#usize) (lane : Usize)
    (hn : lane.val + n = 29)
    (cout : ∀ l < lane.val, CanonQM31 out.val[l]!)
    (hacc : ∀ l < lane.val, absQM31 out.val[l]! =
      mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (fun c => absQM31 q.val[c]!)) :
    ∃ res, host_sumcheck.carried_claims_loop columns trailing suffix weights out lane = ok res ∧
      (∀ l < 29, CanonQM31 res.val[l]!) ∧
      ∀ l < 29, absQM31 res.val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (fun c => absQM31 q.val[c]!) := by
  induction n generalizing out lane with
  | zero =>
    have hge : ¬ (lane < 29#usize) := by
      intro h; have : lane.val < 29 := h; omega
    have hbody : host_sumcheck.carried_claims_loop.body columns trailing suffix weights out lane =
        ok (.done out) := by
      unfold host_sumcheck.carried_claims_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨out, ?_, fun l hl => cout l (by omega), fun l hl => hacc l (by omega)⟩
    unfold host_sumcheck.carried_claims_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : lane.val < 29 := by omega
    have hlt : lane < 29#usize := hlt_nat
    have hclen_eq : columns.val.length = 29 := by simpa using columns.property
    have hclen : lane.val < columns.val.length := by omega
    have hcidx : Array.index_usize columns lane = ok (columns.val[lane.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hclen]
    have hdcol : (alloc.vec.Vec.deref (columns.val[lane.val]!)).val = (columns.val[lane.val]!).val := by
      simp [alloc.vec.Vec.deref]
    have hdw : (alloc.vec.Vec.deref weights).val = weights.val := by
      simp [alloc.vec.Vec.deref]
    have htr_u32 : (UScalar.cast .U32 trailing).val = trailing.val :=
      usize_cast_u32_val trailing (by omega)
    have hpow_prod : 2 ^ (10 - trailing.val) * 2 ^ trailing.val = 1024 := by
      rw [← pow_add, show 10 - trailing.val + trailing.val = 10 by omega]; norm_num
    have hcol_len : (alloc.vec.Vec.deref weights).val.length * 2 ^ (UScalar.cast .U32 trailing).val ≤
        (alloc.vec.Vec.deref (columns.val[lane.val]!)).val.length := by
      rw [hdw, hdcol, hw_len, htr_u32, hpow_prod, hcols lane.val hlt_nat]
    have hw_bound : (alloc.vec.Vec.deref weights).val.length * 2 ^ (UScalar.cast .U32 trailing).val < 4294967296 := by
      rw [hdw, hw_len, htr_u32, hpow_prod]; norm_num
    obtain ⟨qv, hqv, cqv, aqv⟩ := weighted_column_sum_spec
      (alloc.vec.Vec.deref (columns.val[lane.val]!)) (alloc.vec.Vec.deref weights)
      (UScalar.cast .U32 trailing) suffix (by rw [htr_u32]; omega) (by rw [htr_u32]; exact hsuf_lt)
      hcol_len hw_bound (by rw [hdcol]; exact ccols lane.val hlt_nat) (by rw [hdw]; exact cw)
    have hqv_mle : absQM31 qv =
        mle 10 (fun row => absQM31 (columns.val[lane.val]!).val[row]!) (fun c => absQM31 q.val[c]!) := by
      rw [aqv, hdw, hdcol, hw_len, htr_u32]
      rw [← weighted_column_sum_eq_mle 10 (10 - trailing.val) trailing.val (by omega)
        (fun row => absQM31 (columns.val[lane.val]!).val[row]!)
        (fun c => absQM31 q.val[c]!) suffix.val hsuf_lt hsuf]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hw_acc p (Finset.mem_range.mp hp)]
    have hout_len : out.val.length = 29 := by simpa using out.property
    have hout_lt : lane.val < out.val.length := by omega
    have hupd : ∃ out1, Array.update out lane qv = ok out1 ∧ out1.val = out.val.set lane.val qv := by
      simp [Array.update, hlt_nat]
    obtain ⟨out1, hupd_eq, hupd_val⟩ := hupd
    have h1val : (1#usize).val = 1 := rfl
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by omega)
    have hbody : host_sumcheck.carried_claims_loop.body columns trailing suffix weights out lane =
        ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
      unfold host_sumcheck.carried_claims_loop.body
      simp only [hlt, ↓reduceIte, hcidx, hqv, hupd_eq, lift, bind_ok]
    have cout1 : ∀ l < (Usize.wrapping_add lane 1#usize).val, CanonQM31 out1.val[l]! := by
      intro l hl
      rw [hupd_val]
      by_cases heq : l = lane.val
      · subst heq
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hout_lt]
        exact cqv
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact cout l (by omega)
    have hacc1 : ∀ l < (Usize.wrapping_add lane 1#usize).val, absQM31 out1.val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (fun c => absQM31 q.val[c]!) := by
      intro l hl
      rw [hupd_val]
      by_cases heq : l = lane.val
      · subst heq
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hout_lt]
        exact hqv_mle
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hacc l (by omega)
    obtain ⟨res, hres, cres, ares⟩ := ih out1 (Usize.wrapping_add lane 1#usize) (by omega) cout1 hacc1
    refine ⟨res, ?_, cres, ares⟩
    unfold host_sumcheck.carried_claims_loop
    exact loop_cont_step _ _ _ _ hbody hres

theorem carried_claims_spec
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, CanonQM31 x)
    (q : Array aspis_core.field.QM31 10#usize)
    (cq : ∀ c < 10, CanonQM31 q.val[c]!) :
    ∃ res, host_sumcheck.carried_claims columns q = ok res ∧
      (∀ l < 29, CanonQM31 res.val[l]!) ∧
      ∀ l < 29, absQM31 res.val[l]! =
        mle 10 (fun row => absQM31 (columns.val[l]!).val[row]!) (fun c => absQM31 q.val[c]!) := by
  unfold host_sumcheck.carried_claims
  obtain ⟨trailing, htr_eq, htr_le, htr_bool⟩ := trailing_boolean_count_spec q cq
  simp only [htr_eq, lift, bind_ok]
  set prefix_len := Usize.wrapping_sub 10#usize trailing
  have h10val : (10#usize).val = 10 := rfl
  have hpl_val : prefix_len.val = 10 - trailing.val :=
    usize_wrapping_sub_val 10#usize trailing (by omega)
  obtain ⟨suffix, hsuf_eq, hsuf_lt, hsuf_bits⟩ :=
    pack_boolean_suffix_spec q prefix_len (by omega) cq (by simpa [hpl_val] using htr_bool)
  obtain ⟨weights, hw_eq, hw_len, cw, hw_acc⟩ := prefix_weights_spec q prefix_len (by omega) cq
  simp only [hsuf_eq, hw_eq, bind_ok]
  have hsuf_lt' : suffix.val < 2 ^ trailing.val := by
    have : 10 - prefix_len.val = trailing.val := by omega
    rwa [this] at hsuf_lt
  exact carried_claims_loop_spec columns hcols ccols q trailing suffix weights htr_le hsuf_lt'
    (by simpa [hpl_val] using hsuf_bits) (by simpa [hpl_val] using hw_len) cw
    (by simpa [hpl_val] using hw_acc) 29 (Array.repeat 29#usize aspis_core.field.QM31.ZERO)
    0#usize (by simp)
    (fun l hl => by have : (0#usize).val = 0 := rfl; omega)
    (fun l hl => by have : (0#usize).val = 0 := rfl; omega)

#print axioms carried_claims_spec

end Pin3Fold
