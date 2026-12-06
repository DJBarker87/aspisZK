import Pin3FoldBase
import Pin3FoldAlgebra

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem vec_push_spec {T : Type} (v : alloc.vec.Vec T) (x : T)
    (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  have hlt : v.length < Usize.max := h
  simp [alloc.vec.Vec.push, hlt]

private theorem expand_weights_loop_spec
    (weights : Slice aspis_core.field.QM31) (coord : aspis_core.field.QM31)
    (hw_bound : 2 * weights.val.length ≤ 1024)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cc : CanonQM31 coord)
    (n : Nat) (next : alloc.vec.Vec aspis_core.field.QM31) (i : Usize)
    (hn : i.val + n = weights.val.length)
    (hlen : next.val.length = 2 * i.val)
    (cnext : ∀ q ∈ next.val, CanonQM31 q)
    (hacc : ∀ idx, idx < 2 * i.val →
      absQM31 next.val[idx]! =
        expandWeights (fun k => absQM31 weights.val[k]!) (absQM31 coord) idx) :
    ∃ out, host_sumcheck.expand_weights_loop weights coord next i = ok out ∧
      out.val.length = 2 * weights.val.length ∧
      (∀ q ∈ out.val, CanonQM31 q) ∧
      ∀ idx, idx < 2 * weights.val.length →
        absQM31 out.val[idx]! =
          expandWeights (fun k => absQM31 weights.val[k]!) (absQM31 coord) idx := by
  induction n generalizing next i with
  | zero =>
    have hge : ¬ (i < Slice.len weights) := by
      intro h; have : i.val < weights.val.length := h; omega
    have hbody : host_sumcheck.expand_weights_loop.body weights coord next i = ok (.done next) := by
      unfold host_sumcheck.expand_weights_loop.body
      simp only [hge, ↓reduceIte]
    have hi_eq : i.val = weights.val.length := by omega
    refine ⟨next, ?_, by omega, cnext, by intro idx hidx; exact hacc idx (by omega)⟩
    unfold host_sumcheck.expand_weights_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : i.val < weights.val.length := by omega
    have hlt : i < Slice.len weights := hlt_nat
    have hidx : Slice.index_usize weights i = ok (weights.val[i.val]!) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt_nat]
    have cwi : CanonQM31 (weights.val[i.val]!) := by
      apply cw; rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_nat]; exact List.getElem_mem hlt_nat
    obtain ⟨high, hhigh, chigh, ahigh⟩ := qm31_mul_spec _ coord cwi cc
    obtain ⟨low, hlow, clow, alow⟩ := qm31_sub_spec _ high cwi chigh
    have hmax_ge : 4294967295 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
    obtain ⟨next1, hp1, hv1⟩ := vec_push_spec next low (by omega)
    obtain ⟨next2, hp2, hv2⟩ := vec_push_spec next1 high (by rw [hv1, List.length_append]; simp; omega)
    have h1val : (1#usize).val = 1 := rfl
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_val i 1#usize (by omega)
    have hbody : host_sumcheck.expand_weights_loop.body weights coord next i =
        ok (.cont (next2, Usize.wrapping_add i 1#usize)) := by
      unfold host_sumcheck.expand_weights_loop.body
      simp only [hlt, ↓reduceIte, hidx, hhigh, hlow, hp1, hp2, lift, bind_ok]
    have hlen2 : next2.val.length = 2 * (Usize.wrapping_add i 1#usize).val := by
      rw [hv2, hv1, List.length_append, List.length_append, hlen, hi1_val]; simp; omega
    have cnext2 : ∀ q ∈ next2.val, CanonQM31 q := by
      intro q hq
      rw [hv2, hv1] at hq
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | rfl) | rfl
      · exact cnext q hq
      · exact clow
      · exact chigh
    have hacc2 : ∀ idx, idx < 2 * (Usize.wrapping_add i 1#usize).val →
        absQM31 next2.val[idx]! =
          expandWeights (fun k => absQM31 weights.val[k]!) (absQM31 coord) idx := by
      intro idx hidx_lt
      rw [hv2, hv1, List.append_assoc]
      by_cases hlt2 : idx < 2 * i.val
      · have hpos : idx < next.val.length := by omega
        rw [List.getElem!_append_left (h := hpos)]
        exact hacc idx hlt2
      · have hge2 : next.val.length ≤ idx := by omega
        rw [List.getElem!_append_right (h := hge2), hlen]
        have hcases : idx = 2 * i.val ∨ idx = 2 * i.val + 1 := by omega
        rcases hcases with rfl | rfl
        · have hsub : 2 * i.val - 2 * i.val = 0 := by omega
          rw [hsub]
          simp only [List.cons_append, List.nil_append, List.getElem!_cons_zero, alow, ahigh,
            expandWeights, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
        · have hsub : 2 * i.val + 1 - 2 * i.val = 1 := by omega
          rw [hsub]
          have hmod : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
          simp only [List.cons_append, List.nil_append, List.getElem!_cons_succ,
            List.getElem!_cons_zero, ahigh, expandWeights, hmod, ↓reduceIte, hdiv]
    obtain ⟨out, hout, houtlen, houtc, houtacc⟩ :=
      ih next2 (Usize.wrapping_add i 1#usize) (by omega) hlen2 cnext2 hacc2
    refine ⟨out, ?_, houtlen, houtc, houtacc⟩
    unfold host_sumcheck.expand_weights_loop
    exact loop_cont_step _ _ _ _ hbody hout

theorem expand_weights_spec
    (weights : Slice aspis_core.field.QM31) (coord : aspis_core.field.QM31)
    (hw_bound : 2 * weights.val.length ≤ 1024)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cc : CanonQM31 coord) :
    ∃ out, host_sumcheck.expand_weights weights coord = ok out ∧
      out.val.length = 2 * weights.val.length ∧
      (∀ q ∈ out.val, CanonQM31 q) ∧
      ∀ idx, idx < 2 * weights.val.length →
        absQM31 out.val[idx]! =
          expandWeights (fun k => absQM31 weights.val[k]!) (absQM31 coord) idx := by
  unfold host_sumcheck.expand_weights
  simp only [lift, bind_ok]
  set cap := Usize.wrapping_mul 2#usize (Slice.len weights)
  set next0 := alloc.vec.Vec.with_capacity aspis_core.field.QM31 cap
  exact expand_weights_loop_spec weights coord hw_bound cw cc weights.val.length next0 0#usize
    (by simp) (by simp [next0, alloc.vec.Vec.with_capacity])
    (by simp [next0, alloc.vec.Vec.with_capacity])
    (fun idx hidx => by exfalso; have : (0#usize).val = 0 := rfl; omega)

#print axioms expand_weights_spec

end Pin3Fold
