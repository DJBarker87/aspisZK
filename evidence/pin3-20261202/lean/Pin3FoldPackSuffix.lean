import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem from_usize_bool_val (b : Bool) :
    (core.convert.num.FromUsizeBool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

private theorem pack_boolean_suffix_loop_spec
    (q : Array aspis_core.field.QM31 10#usize) (prefix_len : Nat)
    (hpl : prefix_len ≤ 10)
    (cq : ∀ k < 10, CanonQM31 q.val[k]!)
    (hbool : ∀ k, prefix_len ≤ k → k < 10 →
      absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1)
    (n : Nat) (suffix c : Usize)
    (hn : c.val + n = 10)
    (hc_ge : prefix_len ≤ c.val)
    (hsuf_lt : suffix.val < 2 ^ (c.val - prefix_len))
    (hbits : ∀ k, prefix_len ≤ k → k < c.val →
      absQM31 q.val[k]! = if suffix.val / 2 ^ (c.val - 1 - k) % 2 = 0 then 0 else 1) :
    ∃ out, host_sumcheck.pack_boolean_suffix_loop q suffix c = ok out ∧
      out.val < 2 ^ (10 - prefix_len) ∧
      ∀ k, prefix_len ≤ k → k < 10 →
        absQM31 q.val[k]! = if out.val / 2 ^ (10 - 1 - k) % 2 = 0 then 0 else 1 := by
  induction n generalizing suffix c with
  | zero =>
    have hge : ¬ (c < 10#usize) := by
      intro h; have : c.val < 10 := h; omega
    have hbody : host_sumcheck.pack_boolean_suffix_loop.body q suffix c = ok (.done suffix) := by
      unfold host_sumcheck.pack_boolean_suffix_loop.body
      simp only [hge, ↓reduceIte]
    have hc_eq : c.val = 10 := by omega
    refine ⟨suffix, ?_, by rwa [← hc_eq], by intro k hk1 hk2; simpa [hc_eq] using hbits k hk1 (by omega)⟩
    unfold host_sumcheck.pack_boolean_suffix_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : c.val < 10 := by omega
    have hlt : c < 10#usize := hlt_nat
    have hqlen : q.val.length = 10 := by simpa using q.property
    have hclt : c.val < q.val.length := by omega
    have hqidx : Array.index_usize q c = ok (q.val[c.val]!) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hclt]
    have hpow_le : 2 ^ (c.val - prefix_len) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1u32 : (1#u32).val = 1 := rfl
    have hshl : (Usize.wrapping_shl suffix 1#u32).val = suffix.val * 2 := by
      have hlt_s : suffix.val * 2 ^ (1#u32).val < 4294967296 := by rw [h1u32]; omega
      simpa [h1u32] using usize_wrapping_shl_val suffix 1#u32 (by omega) hlt_s
    have hbeq := qm31_eq_canon_spec q.val[c.val]! aspis_core.field.QM31.ONE
      (cq c.val hlt_nat) qm31_one_canon
    set b : Bool := decide (absQM31 q.val[c.val]! = absQM31 aspis_core.field.QM31.ONE)
    have hbeq' : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q.val[c.val]!
        aspis_core.field.QM31.ONE = ok b := hbeq
    have hbiff : b = true ↔ absQM31 q.val[c.val]! = absQM31 aspis_core.field.QM31.ONE :=
      decide_eq_true_iff
    set bit := core.convert.num.FromUsizeBool.from b
    have hbit_val : bit.val = if b then 1 else 0 := from_usize_bool_val b
    have hbit_lt : bit.val < 2 ^ 1 := by rw [hbit_val]; split_ifs <;> omega
    have hor : ((Usize.wrapping_shl suffix 1#u32) ||| bit).val =
        suffix.val * 2 + (if b then 1 else 0) := by
      rw [usize_or_val_of_lt _ bit 1 (by rw [hshl]; omega) hbit_lt, hshl, hbit_val]
    have h1val : (1#usize).val = 1 := rfl
    have hc1_val : (Usize.wrapping_add c 1#usize).val = c.val + 1 :=
      usize_wrapping_add_val c 1#usize (by omega)
    set suffix1 := (Usize.wrapping_shl suffix 1#u32) ||| bit
    have hbody : host_sumcheck.pack_boolean_suffix_loop.body q suffix c =
        ok (.cont (suffix1, Usize.wrapping_add c 1#usize)) := by
      unfold host_sumcheck.pack_boolean_suffix_loop.body
      simp only [hlt, ↓reduceIte, hqidx, hbeq', lift, bind_ok]
      rfl
    have hsuf1_lt : suffix1.val < 2 ^ ((Usize.wrapping_add c 1#usize).val - prefix_len) := by
      rw [hc1_val, hor]
      have hsub : c.val + 1 - prefix_len = (c.val - prefix_len) + 1 := by omega
      rw [hsub, pow_succ]
      split_ifs <;> omega
    have hbits1 : ∀ k, prefix_len ≤ k → k < (Usize.wrapping_add c 1#usize).val →
        absQM31 q.val[k]! =
          if suffix1.val / 2 ^ ((Usize.wrapping_add c 1#usize).val - 1 - k) % 2 = 0 then 0 else 1 := by
      intro k hk1 hk2
      rw [hc1_val] at hk2 ⊢
      by_cases hkc : k = c.val
      · subst hkc
        have hsub0 : c.val + 1 - 1 - c.val = 0 := by omega
        rw [hsub0, pow_zero, Nat.div_one, hor]
        cases hb : b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_mod_left]
          have hne1 : absQM31 q.val[c.val]! ≠ 1 := by
            intro h1
            have : b = true := hbiff.mpr (by rw [qm31_one_abs]; exact h1)
            rw [hb] at this; cases this
          rcases hbool c.val hc_ge hlt_nat with h0 | h1
          · exact h0
          · exact absurd h1 hne1
        · simp only [↓reduceIte]
          have hmod : (suffix.val * 2 + 1) % 2 = 1 := by omega
          rw [hmod]
          simp only [one_ne_zero, ↓reduceIte]
          have := hbiff.mp hb
          rwa [qm31_one_abs] at this
      · have hklt : k < c.val := by omega
        have hsub : c.val + 1 - 1 - k = 1 + (c.val - 1 - k) := by omega
        rw [hsub, pow_add, pow_one, ← Nat.div_div_eq_div_mul, hor]
        have hdiv2 : (suffix.val * 2 + (if b then 1 else 0)) / 2 = suffix.val := by
          split_ifs <;> omega
        rw [hdiv2]
        exact hbits k hk1 hklt
    obtain ⟨out, hout, houtlt, houtbits⟩ :=
      ih suffix1 (Usize.wrapping_add c 1#usize) (by omega) (by omega) hsuf1_lt hbits1
    refine ⟨out, ?_, houtlt, houtbits⟩
    unfold host_sumcheck.pack_boolean_suffix_loop
    exact loop_cont_step _ _ _ _ hbody hout

theorem pack_boolean_suffix_spec
    (q : Array aspis_core.field.QM31 10#usize) (prefix_len : Usize)
    (hpl : prefix_len.val ≤ 10)
    (cq : ∀ k < 10, CanonQM31 q.val[k]!)
    (hbool : ∀ k, prefix_len.val ≤ k → k < 10 →
      absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1) :
    ∃ out, host_sumcheck.pack_boolean_suffix q prefix_len = ok out ∧
      out.val < 2 ^ (10 - prefix_len.val) ∧
      ∀ k, prefix_len.val ≤ k → k < 10 →
        absQM31 q.val[k]! = if out.val / 2 ^ (10 - 1 - k) % 2 = 0 then 0 else 1 := by
  unfold host_sumcheck.pack_boolean_suffix
  exact pack_boolean_suffix_loop_spec q prefix_len.val hpl cq hbool (10 - prefix_len.val)
    0#usize prefix_len (by omega) (le_refl _) (by simp) (fun k hk1 hk2 => by omega)

#print axioms pack_boolean_suffix_spec

end Pin3Fold
