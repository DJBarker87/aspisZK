import Pin3FoldBase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem weighted_column_sum_loop_spec
    (column weights : Slice aspis_core.field.QM31)
    (trailing : U32) (suffix : Usize)
    (htr : trailing.val ≤ 10)
    (hsuf : suffix.val < 2 ^ trailing.val)
    (hcol_len : weights.val.length * 2 ^ trailing.val ≤ column.val.length)
    (hw_bound : weights.val.length * 2 ^ trailing.val < 4294967296)
    (ccol : ∀ q ∈ column.val, CanonQM31 q)
    (cw : ∀ q ∈ weights.val, CanonQM31 q)
    (n : Nat) (sum : aspis_core.field.QM31) (p : Usize)
    (hn : p.val + n = weights.val.length)
    (csum : CanonQM31 sum)
    (hsum : absQM31 sum =
      ∑ k ∈ Finset.range p.val, absQM31 weights.val[k]! * absQM31 column.val[k * 2 ^ trailing.val + suffix.val]!) :
    ∃ r, host_sumcheck.weighted_column_sum_loop column weights trailing suffix sum p = ok r ∧
      CanonQM31 r ∧
      absQM31 r = ∑ k ∈ Finset.range weights.val.length,
        absQM31 weights.val[k]! * absQM31 column.val[k * 2 ^ trailing.val + suffix.val]! := by
  induction n generalizing sum p with
  | zero =>
    have hge : ¬ (p < Slice.len weights) := by
      intro h
      have hp : p.val < weights.val.length := h
      omega
    have hbody : host_sumcheck.weighted_column_sum_loop.body column weights trailing suffix sum p =
        ok (.done sum) := by
      unfold host_sumcheck.weighted_column_sum_loop.body
      simp only [hge, ↓reduceIte]
    have hp_eq : p.val = weights.val.length := by omega
    refine ⟨sum, ?_, csum, by rw [← hp_eq]; exact hsum⟩
    unfold host_sumcheck.weighted_column_sum_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : p.val < weights.val.length := by omega
    have hlt : p < Slice.len weights := hlt_nat
    have hw_idx : Slice.index_usize weights p = ok (weights.val[p.val]!) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt_nat]
    have hshl_bound : p.val * 2 ^ trailing.val < 4294967296 := by
      have : p.val * 2 ^ trailing.val ≤ weights.val.length * 2 ^ trailing.val :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hlt_nat)
      omega
    have hshl : (Usize.wrapping_shl p trailing).val = p.val * 2 ^ trailing.val :=
      usize_wrapping_shl_val p trailing (by omega) hshl_bound
    have hor : ((Usize.wrapping_shl p trailing) ||| suffix).val =
        p.val * 2 ^ trailing.val + suffix.val := by
      rw [usize_or_val_of_lt _ suffix trailing.val (by rw [hshl]; exact Nat.mul_mod_left _ _) hsuf, hshl]
    have hcol_idx_lt : ((Usize.wrapping_shl p trailing) ||| suffix).val < column.val.length := by
      rw [hor]
      have h1 : (p.val + 1) * 2 ^ trailing.val ≤ weights.val.length * 2 ^ trailing.val :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : p.val * 2 ^ trailing.val + suffix.val < (p.val + 1) * 2 ^ trailing.val := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have hcol_idx : Slice.index_usize column ((Usize.wrapping_shl p trailing) ||| suffix) =
        ok (column.val[p.val * 2 ^ trailing.val + suffix.val]!) := by
      have hltc : p.val * 2 ^ trailing.val + suffix.val < column.val.length := by rw [← hor]; exact hcol_idx_lt
      simp [Slice.index_usize, hor, List.getElem?_eq_getElem hltc]
    have cwp : CanonQM31 (weights.val[p.val]!) := by
      apply cw; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_nat]; exact List.getElem_mem hlt_nat
    have ccolp : CanonQM31 (column.val[p.val * 2 ^ trailing.val + suffix.val]!) := by
      have hltc : p.val * 2 ^ trailing.val + suffix.val < column.val.length := by rw [← hor]; exact hcol_idx_lt
      apply ccol; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltc]; exact List.getElem_mem hltc
    obtain ⟨q2, hq2, cq2, aq2⟩ := qm31_mul_spec _ _ cwp ccolp
    obtain ⟨sum1, hsum1, csum1, asum1⟩ := qm31_add_spec sum q2 csum cq2
    have h1val : (1#usize).val = 1 := rfl
    have hp1_val : (Usize.wrapping_add p 1#usize).val = p.val + 1 := by
      have hpow_pos : 1 ≤ 2 ^ trailing.val := Nat.one_le_pow _ _ (by omega)
      have : weights.val.length ≤ weights.val.length * 2 ^ trailing.val :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact usize_wrapping_add_val p 1#usize (by omega)
    have hbody : host_sumcheck.weighted_column_sum_loop.body column weights trailing suffix sum p =
        ok (.cont (sum1, Usize.wrapping_add p 1#usize)) := by
      unfold host_sumcheck.weighted_column_sum_loop.body
      simp only [hlt, ↓reduceIte, hw_idx, hcol_idx, hq2, hsum1, lift, bind_ok]
    have hsum1_eq : absQM31 sum1 =
        ∑ k ∈ Finset.range (Usize.wrapping_add p 1#usize).val,
          absQM31 weights.val[k]! * absQM31 column.val[k * 2 ^ trailing.val + suffix.val]! := by
      rw [hp1_val, Finset.sum_range_succ, asum1, hsum, aq2]
    obtain ⟨r, hr, cr, ar⟩ := ih sum1 (Usize.wrapping_add p 1#usize) (by omega) csum1 hsum1_eq
    refine ⟨r, ?_, cr, ar⟩
    unfold host_sumcheck.weighted_column_sum_loop
    exact loop_cont_step _ _ _ _ hbody hr

theorem weighted_column_sum_spec
    (column weights : Slice aspis_core.field.QM31)
    (trailing : U32) (suffix : Usize)
    (htr : trailing.val ≤ 10)
    (hsuf : suffix.val < 2 ^ trailing.val)
    (hcol_len : weights.val.length * 2 ^ trailing.val ≤ column.val.length)
    (hw_bound : weights.val.length * 2 ^ trailing.val < 4294967296)
    (ccol : ∀ q ∈ column.val, CanonQM31 q)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) :
    ∃ r, host_sumcheck.weighted_column_sum column weights trailing suffix = ok r ∧
      CanonQM31 r ∧
      absQM31 r = ∑ k ∈ Finset.range weights.val.length,
        absQM31 weights.val[k]! * absQM31 column.val[k * 2 ^ trailing.val + suffix.val]! := by
  unfold host_sumcheck.weighted_column_sum
  exact weighted_column_sum_loop_spec column weights trailing suffix htr hsuf hcol_len hw_bound
    ccol cw weights.val.length aspis_core.field.QM31.ZERO 0#usize (by simp) qm31_zero_canon
    (by simp [qm31_zero_abs])

#print axioms weighted_column_sum_spec

end Pin3Fold
