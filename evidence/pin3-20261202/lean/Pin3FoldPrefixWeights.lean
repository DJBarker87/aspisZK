import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldExpandWeights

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

private theorem prefix_weights_loop_spec
    (q : Array aspis_core.field.QM31 10#usize) (prefix_len : Usize)
    (hpl : prefix_len.val ≤ 10)
    (cq : ∀ c < 10, CanonQM31 q.val[c]!)
    (n : Nat) (weights : alloc.vec.Vec aspis_core.field.QM31) (c : Usize)
    (hn : c.val + n = prefix_len.val)
    (hlen : weights.val.length = 2 ^ c.val)
    (cw : ∀ x ∈ weights.val, CanonQM31 x)
    (hacc : ∀ p, p < 2 ^ c.val →
      absQM31 weights.val[p]! = prefixWeights (fun k => absQM31 q.val[k]!) c.val p) :
    ∃ out, host_sumcheck.prefix_weights_loop q prefix_len weights c = ok out ∧
      out.val.length = 2 ^ prefix_len.val ∧
      (∀ x ∈ out.val, CanonQM31 x) ∧
      ∀ p, p < 2 ^ prefix_len.val →
        absQM31 out.val[p]! = prefixWeights (fun k => absQM31 q.val[k]!) prefix_len.val p := by
  induction n generalizing weights c with
  | zero =>
    have hge : ¬ (c < prefix_len) := by
      intro h; have : c.val < prefix_len.val := h; omega
    have hbody : host_sumcheck.prefix_weights_loop.body q prefix_len weights c = ok (.done weights) := by
      unfold host_sumcheck.prefix_weights_loop.body
      simp only [hge, ↓reduceIte]
    have hc_eq : c.val = prefix_len.val := by omega
    refine ⟨weights, ?_, by rw [← hc_eq]; exact hlen, cw, by intro p hp; rw [← hc_eq] at hp ⊢; exact hacc p hp⟩
    unfold host_sumcheck.prefix_weights_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : c.val < prefix_len.val := by omega
    have hlt : c < prefix_len := hlt_nat
    have hqlen : q.val.length = 10 := by simpa using q.property
    have hclt : c.val < q.val.length := by omega
    have hqidx : Array.index_usize q c = ok (q.val[c.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hclt]
    have hderef_val : (alloc.vec.Vec.deref weights).val = weights.val := by
      simp [alloc.vec.Vec.deref]
    have hw_bound : 2 * (alloc.vec.Vec.deref weights).val.length ≤ 1024 := by
      rw [hderef_val, hlen]
      have hpow : 2 ^ c.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have cw' : ∀ x ∈ (alloc.vec.Vec.deref weights).val, CanonQM31 x := by
      rw [hderef_val]; exact cw
    obtain ⟨weights1, hexp, hlen1, cw1, hacc1⟩ :=
      expand_weights_spec (alloc.vec.Vec.deref weights) q.val[c.val]! hw_bound cw' (cq c.val (by omega))
    have h1val : (1#usize).val = 1 := rfl
    have hc1_val : (Usize.wrapping_add c 1#usize).val = c.val + 1 :=
      usize_wrapping_add_val c 1#usize (by omega)
    have hbody : host_sumcheck.prefix_weights_loop.body q prefix_len weights c =
        ok (.cont (weights1, Usize.wrapping_add c 1#usize)) := by
      unfold host_sumcheck.prefix_weights_loop.body
      simp only [hlt, ↓reduceIte, hqidx, hexp, lift, bind_ok]
    have hlen1' : weights1.val.length = 2 ^ (Usize.wrapping_add c 1#usize).val := by
      rw [hlen1, hderef_val, hlen, hc1_val, pow_succ']
    have hacc1' : ∀ p, p < 2 ^ (Usize.wrapping_add c 1#usize).val →
        absQM31 weights1.val[p]! =
          prefixWeights (fun k => absQM31 q.val[k]!) (Usize.wrapping_add c 1#usize).val p := by
      intro p hp
      rw [hc1_val] at hp ⊢
      have hp' : p < 2 * (alloc.vec.Vec.deref weights).val.length := by
        rw [hderef_val, hlen, ← pow_succ']; exact hp
      rw [hacc1 p hp', prefixWeights]
      simp only [expandWeights, hderef_val]
      have hdiv : p / 2 < 2 ^ c.val := by rw [pow_succ'] at hp; omega
      rw [hacc (p / 2) hdiv]
    obtain ⟨out, hout, houtlen, houtc, houtacc⟩ :=
      ih weights1 (Usize.wrapping_add c 1#usize) (by omega) hlen1' cw1 hacc1'
    refine ⟨out, ?_, houtlen, houtc, houtacc⟩
    unfold host_sumcheck.prefix_weights_loop
    exact loop_cont_step _ _ _ _ hbody hout

theorem prefix_weights_spec
    (q : Array aspis_core.field.QM31 10#usize) (prefix_len : Usize)
    (hpl : prefix_len.val ≤ 10)
    (cq : ∀ c < 10, CanonQM31 q.val[c]!) :
    ∃ out, host_sumcheck.prefix_weights q prefix_len = ok out ∧
      out.val.length = 2 ^ prefix_len.val ∧
      (∀ x ∈ out.val, CanonQM31 x) ∧
      ∀ p, p < 2 ^ prefix_len.val →
        absQM31 out.val[p]! = prefixWeights (fun k => absQM31 q.val[k]!) prefix_len.val p := by
  unfold host_sumcheck.prefix_weights
  simp only [lift, bind_ok]
  set cap := Usize.wrapping_shl 1#usize (UScalar.cast .U32 prefix_len)
  set w0 := alloc.vec.Vec.with_capacity aspis_core.field.QM31 cap
  have hmax_ge : 4294967295 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Usize.max, UScalar.max, Usize.numBits, UScalarTy.numBits, h]
  have hw0_len : w0.val.length = 0 := by simp [w0, alloc.vec.Vec.with_capacity]
  obtain ⟨w1, hp1, hv1⟩ := vec_push_spec w0 aspis_core.field.QM31.ONE (by omega)
  simp only [hp1, bind_ok]
  have hw1_val : w1.val = [aspis_core.field.QM31.ONE] := by
    rw [hv1]
    have : w0.val = [] := List.eq_nil_of_length_eq_zero hw0_len
    simp [this]
  exact prefix_weights_loop_spec q prefix_len hpl cq prefix_len.val w1 0#usize
    (by simp) (by simp [hw1_val])
    (by intro x hx; rw [hw1_val] at hx; simp at hx; subst hx; exact qm31_one_canon)
    (by
      intro p hp
      have hp0 : p = 0 := by have : (0#usize).val = 0 := rfl; rw [this] at hp; omega
      subst hp0
      simp [hw1_val, qm31_one_abs, prefixWeights])

#print axioms prefix_weights_spec

end Pin3Fold
