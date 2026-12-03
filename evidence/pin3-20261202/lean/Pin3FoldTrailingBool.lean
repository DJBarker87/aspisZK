import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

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

private theorem trailing_boolean_count_loop_spec
    (q : Array aspis_core.field.QM31 10#usize)
    (cq : ∀ k < 10, CanonQM31 q.val[k]!)
    (n : Nat) (trailing : Usize) (hn : trailing.val + n = 10)
    (hinv : ∀ k, 10 - trailing.val ≤ k → k < 10 →
      absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1) :
    ∃ out, host_sumcheck.trailing_boolean_count_loop q trailing = ok out ∧
      out.val ≤ 10 ∧
      ∀ k, 10 - out.val ≤ k → k < 10 →
        absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1 := by
  induction n generalizing trailing with
  | zero =>
    have hge : ¬ (trailing < 10#usize) := by
      intro h; have : trailing.val < 10 := h; omega
    have hbody : host_sumcheck.trailing_boolean_count_loop.body q trailing = ok (.done trailing) := by
      unfold host_sumcheck.trailing_boolean_count_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨trailing, ?_, by omega, hinv⟩
    unfold host_sumcheck.trailing_boolean_count_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : trailing.val < 10 := by omega
    have hlt : trailing < 10#usize := hlt_nat
    have h9val : (9#usize).val = 9 := rfl
    have hi_val : (Usize.wrapping_sub 9#usize trailing).val = 9 - trailing.val :=
      usize_wrapping_sub_val 9#usize trailing (by omega)
    have hqlen : q.val.length = 10 := by simpa using q.property
    have hilt : (Usize.wrapping_sub 9#usize trailing).val < q.val.length := by omega
    have hqidx : Array.index_usize q (Usize.wrapping_sub 9#usize trailing) =
        ok (q.val[9 - trailing.val]!) := by
      have hlt9 : 9 - trailing.val < q.val.length := by omega
      simp [Array.index_usize, Slice.index_usize, hi_val, List.getElem?_eq_getElem hlt9]
    have h1val : (1#usize).val = 1 := rfl
    have ht1_val : (Usize.wrapping_add trailing 1#usize).val = trailing.val + 1 :=
      usize_wrapping_add_val trailing 1#usize (by omega)
    have hb0eq := qm31_eq_canon_spec q.val[9 - trailing.val]! aspis_core.field.QM31.ZERO
      (cq (9 - trailing.val) (by omega)) qm31_zero_canon
    set b0 : Bool := decide (absQM31 q.val[9 - trailing.val]! = absQM31 aspis_core.field.QM31.ZERO)
    have hb0eq' : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q.val[9 - trailing.val]!
        aspis_core.field.QM31.ZERO = ok b0 := hb0eq
    have hb0iff : b0 = true ↔ absQM31 q.val[9 - trailing.val]! = absQM31 aspis_core.field.QM31.ZERO :=
      decide_eq_true_iff
    cases hb0 : b0
    · have hb1eq := qm31_eq_canon_spec q.val[9 - trailing.val]! aspis_core.field.QM31.ONE
        (cq (9 - trailing.val) (by omega)) qm31_one_canon
      set b1 : Bool := decide (absQM31 q.val[9 - trailing.val]! = absQM31 aspis_core.field.QM31.ONE)
      have hb1eq' : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq q.val[9 - trailing.val]!
          aspis_core.field.QM31.ONE = ok b1 := hb1eq
      have hb1iff : b1 = true ↔ absQM31 q.val[9 - trailing.val]! = absQM31 aspis_core.field.QM31.ONE :=
        decide_eq_true_iff
      cases hb1 : b1
      · have hbody : host_sumcheck.trailing_boolean_count_loop.body q trailing = ok (.done trailing) := by
          unfold host_sumcheck.trailing_boolean_count_loop.body
          simp only [hlt, ↓reduceIte, hqidx, hb0eq', hb0, hb1eq', hb1, Bool.false_eq_true, lift, bind_ok]
        refine ⟨trailing, ?_, by omega, hinv⟩
        unfold host_sumcheck.trailing_boolean_count_loop
        exact loop_done_step _ _ _ hbody
      · have hbody : host_sumcheck.trailing_boolean_count_loop.body q trailing =
            ok (.cont (Usize.wrapping_add trailing 1#usize)) := by
          unfold host_sumcheck.trailing_boolean_count_loop.body
          simp only [hlt, ↓reduceIte, hqidx, hb0eq', hb0, hb1eq', hb1, Bool.false_eq_true, lift, bind_ok]
        have hq1 : absQM31 q.val[9 - trailing.val]! = 1 := by
          have := hb1iff.mp hb1; rwa [qm31_one_abs] at this
        have hinv1 : ∀ k, 10 - (Usize.wrapping_add trailing 1#usize).val ≤ k → k < 10 →
            absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1 := by
          intro k hk1 hk2
          by_cases hk : k = 9 - trailing.val
          · subst hk; exact Or.inr hq1
          · exact hinv k (by omega) hk2
        obtain ⟨out, hout, houtle, houtinv⟩ := ih (Usize.wrapping_add trailing 1#usize) (by omega) hinv1
        refine ⟨out, ?_, houtle, houtinv⟩
        unfold host_sumcheck.trailing_boolean_count_loop
        exact loop_cont_step _ _ _ _ hbody hout
    · have hbody : host_sumcheck.trailing_boolean_count_loop.body q trailing =
          ok (.cont (Usize.wrapping_add trailing 1#usize)) := by
        unfold host_sumcheck.trailing_boolean_count_loop.body
        simp only [hlt, ↓reduceIte, hqidx, hb0eq', hb0, lift, bind_ok]
      have hq0 : absQM31 q.val[9 - trailing.val]! = 0 := by
        have := hb0iff.mp hb0; rwa [qm31_zero_abs] at this
      have hinv1 : ∀ k, 10 - (Usize.wrapping_add trailing 1#usize).val ≤ k → k < 10 →
          absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1 := by
        intro k hk1 hk2
        by_cases hk : k = 9 - trailing.val
        · subst hk; exact Or.inl hq0
        · exact hinv k (by omega) hk2
      obtain ⟨out, hout, houtle, houtinv⟩ := ih (Usize.wrapping_add trailing 1#usize) (by omega) hinv1
      refine ⟨out, ?_, houtle, houtinv⟩
      unfold host_sumcheck.trailing_boolean_count_loop
      exact loop_cont_step _ _ _ _ hbody hout

theorem trailing_boolean_count_spec
    (q : Array aspis_core.field.QM31 10#usize)
    (cq : ∀ k < 10, CanonQM31 q.val[k]!) :
    ∃ out, host_sumcheck.trailing_boolean_count q = ok out ∧
      out.val ≤ 10 ∧
      ∀ k, 10 - out.val ≤ k → k < 10 →
        absQM31 q.val[k]! = 0 ∨ absQM31 q.val[k]! = 1 := by
  unfold host_sumcheck.trailing_boolean_count
  exact trailing_boolean_count_loop_spec q cq 10 0#usize (by simp)
    (fun k hk1 hk2 => by have : (0#usize).val = 0 := rfl; omega)

#print axioms trailing_boolean_count_spec

end Pin3Fold
