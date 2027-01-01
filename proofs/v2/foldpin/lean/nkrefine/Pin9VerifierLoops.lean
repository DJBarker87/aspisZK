import nkrefine.FoldpinLaneVals

/-!
# V2-PIN-9 Verifier Loop-Bound Refinements (`Pin9VerifierLoops`)

Proves the three loop-invariant `red1` refinements for `AspisV2Pin8`:

1. `ext_col_vals_f_loop0_bound` + `ext_col_vals_f_loop1_eq_of_bound`:
   `ext_col_vals_f_loop0` accumulates at most 5 `U32` limbs per slot, so every
   `red1` argument in `ext_col_vals_f_loop1` lies strictly below `P * 2^31`.
2. `external_linear_lazy_24_f_loop0_bound` + `external_linear_lazy_24_f_loop1_eq_of_bound`:
   every `raw` entry is `≤ 7 * (2^32 - 1)` and every `sums` entry is `≤ 42 * (2^32 - 1)`,
   so every `red1` argument in `external_linear_lazy_24_f_loop1` lies strictly below `P * 2^31`.
3. `internal_linear_lazy_24_f_eq_of_lane0_lt`:
   when `state[0]` has limbs `< P` (guaranteed unconditionally after `Quintic.pow5`),
   `internal_linear_lazy_24_f` in `AspisV2Pin8` equals `AspisV2`.
-/

namespace V2.NKRefine.Pin9VerifierLoops
open Aeneas Aeneas.Std V2.NKRefine.Pin9VerifierArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem p_u64_eq :
    AspisV2Pin8.aspis_core.field.quintic.P_U64 = AspisV2.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.P_U64 AspisV2.aspis_core.field.quintic.P_U64; rfl

private theorem p_u64_val : AspisV2.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U64; rfl

private theorem u64_add_val_of_lt (a b : Std.U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_mul_val_of_lt (a b : Std.U64) (h : a.val * b.val < 18446744073709551616) :
    (Std.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_sub_val_of_le (a b : Std.U64) (h : b.val ≤ a.val) :
    (Std.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [Std.U64.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds; have hb := b.hBounds
  change a.val < 18446744073709551616 at ha; change b.val < 18446744073709551616 at hb
  change (a.val + (18446744073709551616 - b.val)) % 18446744073709551616 = _
  omega

private theorem cast_u32_u64_le (x : Std.U32) : (UScalar.cast .U64 x).val ≤ 4294967295 := by
  rw [U32.cast_U64_val_eq]; have := x.hBounds; change x.val < 4294967296 at this; omega

private theorem arr_idx_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩

private theorem arr_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧
      a'.val[i.val]? = some v ∧
      ∀ j, j ≠ i.val → a'.val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]), ?_, ?_, ?_⟩
  · simp [Array.update, List.getElem?_eq_getElem hlt]
  · simp [List.getElem?_set_self hlt]
  · intro j hne; simp [List.getElem?_set_ne (Ne.symm hne)]

private theorem arr_index_mut_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) ∧
      a.val[i.val]? = some x ∧
      ∀ v, (back v).val[i.val]? = some v ∧ ∀ j, j ≠ i.val → (back v).val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.val[i.val], a.set i, ?_, ?_, ?_⟩
  · simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt]
  · exact List.getElem?_eq_getElem hlt
  · intro v
    exact ⟨by simp [List.getElem?_set_self hlt],
           fun j hne => by simp [List.getElem?_set_ne (Ne.symm hne)]⟩

private theorem arr_repeat_getElem? {α : Type} (n : Usize) (v : α) (i : ℕ) (hi : i < n.val) :
    (Array.repeat n v).val[i]? = some v := by
  simp [Array.repeat, hi]

private theorem prod_let_eq {α β γ : Type} (x : α) (y : β) (f : α → β → γ) :
    (let (a, b) := (x, y); f a b) = f x y := rfl

private theorem usize_add_val (a b : Usize) (h : a.val + b.val < 4294967296) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hnb : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) hnb)
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_mul_val (a b : Usize) (h : a.val * b.val < 4294967296) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
  have hnb : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) hnb)
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_sub_val (a b : Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Std.Usize.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds; have hb := b.hBounds
  change a.val < 2 ^ UScalarTy.Usize.numBits at ha
  change b.val < 2 ^ UScalarTy.Usize.numBits at hb
  have heq : a.val + (2 ^ UScalarTy.Usize.numBits - b.val) = 2 ^ UScalarTy.Usize.numBits + (a.val - b.val) := by omega
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-! ### 1. `ext_col_vals_f` (unconditional) -/

private def ExtColBound (c : Array (Array Std.U64 9#usize) 4#usize) (B : ℕ) : Prop :=
  ∀ k < 4, ∀ j < 9, ∀ row x, c.val[k]? = some row → row.val[j]? = some x → x.val ≤ B

private theorem ext_col_loop0_loop0_bound (m : Usize) (hm : m.val < 5)
    (v : Array AspisV2.aspis_core.field.quintic.Quintic 4#usize)
    (B : ℕ) (hB : B ≤ 4 * 4294967295) :
    ∀ (steps : ℕ) (c : Array (Array Std.U64 9#usize) 4#usize) (k : Usize),
      k.val ≤ 4 → 4 - k.val = steps →
      (∀ kk < 4, ∀ j < 9, ∀ row x, c.val[kk]? = some row → row.val[j]? = some x →
        x.val ≤ if kk < k.val then B + 4294967295 else B) →
      ∃ c', AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 c m v k = Result.ok c' ∧
        ExtColBound c' (B + 4294967295) := by
  intro steps
  induction steps with
  | zero =>
    intro c k hk_le hk hinv
    have hge : ¬ k < 4#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨c, ?_, ?_⟩
    · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · intro kk hkk j hj row x hrow hx
      have h1 := hinv kk hkk j hj row x hrow hx
      have : kk < k.val := by omega
      simp only [this, ↓reduceIte] at h1; exact h1
  | succ steps ih =>
    intro c k hk_le hk hinv
    have hk4 : k.val < 4 := by omega
    have hlt : k < 4#usize := hk4
    have hm1 : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 := usize_add_val m 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hm2 : (Std.Usize.wrapping_add m 2#usize).val = m.val + 2 := usize_add_val m 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hm3 : (Std.Usize.wrapping_add m 3#usize).val = m.val + 3 := usize_add_val m 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hm4 : (Std.Usize.wrapping_add m 4#usize).val = m.val + 4 := usize_add_val m 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨q, hq, _⟩ := arr_idx_ok v k hk4
    obtain ⟨q0, hq0, _⟩ := arr_idx_ok q 0#usize (by decide)
    obtain ⟨q1, hq1, _⟩ := arr_idx_ok q 1#usize (by decide)
    obtain ⟨q2, hq2, _⟩ := arr_idx_ok q 2#usize (by decide)
    obtain ⟨q3, hq3, _⟩ := arr_idx_ok q 3#usize (by decide)
    obtain ⟨q4, hq4, _⟩ := arr_idx_ok q 4#usize (by decide)
    obtain ⟨ck0, hck0, gck0⟩ := arr_idx_ok c k hk4
    obtain ⟨v0, hv0, gv0⟩ := arr_idx_ok ck0 m (by change m.val < 9; omega)
    obtain ⟨ck0', back0, hm_ck0, gck0', hback0⟩ := arr_index_mut_ok c k hk4
    have hck0_eq : ck0' = ck0 := Option.some.inj (gck0'.symm.trans gck0); subst ck0'
    obtain ⟨r1, hr1, gr1s, gr1n⟩ := arr_update_ok ck0 m (Std.U64.wrapping_add v0 (UScalar.cast .U64 q0)) (by change m.val < 9; omega)
    set c1 := back0 r1
    obtain ⟨ck1, hck1, gck1⟩ := arr_idx_ok c1 k hk4
    have hck1_eq : ck1 = r1 := Option.some.inj (gck1.symm.trans (hback0 r1).1); subst ck1
    obtain ⟨v1, hv1, gv1⟩ := arr_idx_ok r1 (Std.Usize.wrapping_add m 1#usize) (by change _ < 9; omega)
    obtain ⟨ck1', back1, hm_ck1, gck1', hback1⟩ := arr_index_mut_ok c1 k hk4
    have hck1'_eq : ck1' = r1 := Option.some.inj (gck1'.symm.trans (hback0 r1).1); subst ck1'
    obtain ⟨r2, hr2, gr2s, gr2n⟩ := arr_update_ok r1 (Std.Usize.wrapping_add m 1#usize) (Std.U64.wrapping_add v1 (UScalar.cast .U64 q1)) (by change _ < 9; omega)
    set c2 := back1 r2
    obtain ⟨ck2, hck2, gck2⟩ := arr_idx_ok c2 k hk4
    have hck2_eq : ck2 = r2 := Option.some.inj (gck2.symm.trans (hback1 r2).1); subst ck2
    obtain ⟨v2, hv2, gv2⟩ := arr_idx_ok r2 (Std.Usize.wrapping_add m 2#usize) (by change _ < 9; omega)
    obtain ⟨ck2', back2, hm_ck2, gck2', hback2⟩ := arr_index_mut_ok c2 k hk4
    have hck2'_eq : ck2' = r2 := Option.some.inj (gck2'.symm.trans (hback1 r2).1); subst ck2'
    obtain ⟨r3, hr3, gr3s, gr3n⟩ := arr_update_ok r2 (Std.Usize.wrapping_add m 2#usize) (Std.U64.wrapping_add v2 (UScalar.cast .U64 q2)) (by change _ < 9; omega)
    set c3 := back2 r3
    obtain ⟨ck3, hck3, gck3⟩ := arr_idx_ok c3 k hk4
    have hck3_eq : ck3 = r3 := Option.some.inj (gck3.symm.trans (hback2 r3).1); subst ck3
    obtain ⟨v3, hv3, gv3⟩ := arr_idx_ok r3 (Std.Usize.wrapping_add m 3#usize) (by change _ < 9; omega)
    obtain ⟨ck3', back3, hm_ck3, gck3', hback3⟩ := arr_index_mut_ok c3 k hk4
    have hck3'_eq : ck3' = r3 := Option.some.inj (gck3'.symm.trans (hback2 r3).1); subst ck3'
    obtain ⟨r4, hr4, gr4s, gr4n⟩ := arr_update_ok r3 (Std.Usize.wrapping_add m 3#usize) (Std.U64.wrapping_add v3 (UScalar.cast .U64 q3)) (by change _ < 9; omega)
    set c4 := back3 r4
    obtain ⟨ck4, hck4, gck4⟩ := arr_idx_ok c4 k hk4
    have hck4_eq : ck4 = r4 := Option.some.inj (gck4.symm.trans (hback3 r4).1); subst ck4
    obtain ⟨v4, hv4, gv4⟩ := arr_idx_ok r4 (Std.Usize.wrapping_add m 4#usize) (by change _ < 9; omega)
    obtain ⟨ck4', back4, hm_ck4, gck4', hback4⟩ := arr_index_mut_ok c4 k hk4
    have hck4'_eq : ck4' = r4 := Option.some.inj (gck4'.symm.trans (hback3 r4).1); subst ck4'
    obtain ⟨r5, hr5, gr5s, gr5n⟩ := arr_update_ok r4 (Std.Usize.wrapping_add m 4#usize) (Std.U64.wrapping_add v4 (UScalar.cast .U64 q4)) (by change _ < 9; omega)
    set c5 := back4 r5
    have hck0_le : ∀ j < 9, ∀ x, ck0.val[j]? = some x → x.val ≤ B := by
      intro j hj x hx
      have h1 := hinv k.val hk4 j hj ck0 x gck0 hx
      simp only [Nat.lt_irrefl, ↓reduceIte] at h1; exact h1
    have hv0_le : v0.val ≤ B := hck0_le m.val (by omega) v0 gv0
    have hv1_le : v1.val ≤ B := by rw [gr1n _ (by omega)] at gv1; exact hck0_le _ (by omega) v1 gv1
    have hv2_le : v2.val ≤ B := by rw [gr2n _ (by omega), gr1n _ (by omega)] at gv2; exact hck0_le _ (by omega) v2 gv2
    have hv3_le : v3.val ≤ B := by rw [gr3n _ (by omega), gr2n _ (by omega), gr1n _ (by omega)] at gv3; exact hck0_le _ (by omega) v3 gv3
    have hv4_le : v4.val ≤ B := by rw [gr4n _ (by omega), gr3n _ (by omega), gr2n _ (by omega), gr1n _ (by omega)] at gv4; exact hck0_le _ (by omega) v4 gv4
    have hcq0 := cast_u32_u64_le q0; have hcq1 := cast_u32_u64_le q1
    have hcq2 := cast_u32_u64_le q2; have hcq3 := cast_u32_u64_le q3; have hcq4 := cast_u32_u64_le q4
    have hinv' : ∀ kk < 4, ∀ j < 9, ∀ row x, c5.val[kk]? = some row → row.val[j]? = some x →
        x.val ≤ if kk < (Std.Usize.wrapping_add k 1#usize).val then B + 4294967295 else B := by
      intro kk hkk j hj row x hrow hx
      by_cases hkeq : kk = k.val
      · subst hkeq
        have hrow_eq : row = r5 := Option.some.inj (hrow.symm.trans (hback4 r5).1); subst hrow_eq
        have hlt_s : k.val < (Std.Usize.wrapping_add k 1#usize).val := by omega
        simp only [hlt_s, ↓reduceIte]
        by_cases hj4 : j = (Std.Usize.wrapping_add m 4#usize).val
        · rw [hj4, gr5s] at hx; cases hx; rw [u64_add_val_of_lt] <;> omega
        · rw [gr5n j hj4] at hx
          by_cases hj3 : j = (Std.Usize.wrapping_add m 3#usize).val
          · rw [hj3, gr4s] at hx; cases hx; rw [u64_add_val_of_lt] <;> omega
          · rw [gr4n j hj3] at hx
            by_cases hj2 : j = (Std.Usize.wrapping_add m 2#usize).val
            · rw [hj2, gr3s] at hx; cases hx; rw [u64_add_val_of_lt] <;> omega
            · rw [gr3n j hj2] at hx
              by_cases hj1 : j = (Std.Usize.wrapping_add m 1#usize).val
              · rw [hj1, gr2s] at hx; cases hx; rw [u64_add_val_of_lt] <;> omega
              · rw [gr2n j hj1] at hx
                by_cases hj0 : j = m.val
                · rw [hj0, gr1s] at hx; cases hx; rw [u64_add_val_of_lt] <;> omega
                · rw [gr1n j hj0] at hx; have := hck0_le j hj x hx; omega
      · have hrow' : c.val[kk]? = some row := by
          rw [(hback4 r5).2 kk hkeq, (hback3 r4).2 kk hkeq, (hback2 r3).2 kk hkeq,
              (hback1 r2).2 kk hkeq, (hback0 r1).2 kk hkeq] at hrow
          exact hrow
        have h1 := hinv kk hkk j hj row x hrow' hx
        by_cases hlt_k : kk < k.val
        · have hlt_s : kk < (Std.Usize.wrapping_add k 1#usize).val := by omega
          simp only [hlt_k, ↓reduceIte] at h1; simp only [hlt_s, ↓reduceIte]; exact h1
        · have hge_s : ¬ kk < (Std.Usize.wrapping_add k 1#usize).val := by omega
          simp only [hlt_k, ↓reduceIte] at h1; simp only [hge_s, ↓reduceIte]; exact h1
    obtain ⟨c', hc', hcb⟩ := ih c5 (Std.Usize.wrapping_add k 1#usize) (by omega) (by omega) hinv'
    have hstep : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body m v c k =
        Result.ok (ControlFlow.cont (c5, Std.Usize.wrapping_add k 1#usize)) := by
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0.body
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hq, Aeneas.Std.bind_ok, hq0, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, hck0, Aeneas.Std.bind_ok, hv0, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, hm_ck0, Aeneas.Std.bind_ok, Aeneas.Std.uncurry,
        hr1, Aeneas.Std.bind_ok, hq1, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok]
      dsimp only
      dsimp only [c1, c2, c3, c4, c5] at hck1 hm_ck1 hck2 hm_ck2 hck3 hm_ck3 hck4 hm_ck4 ⊢
      rw [hck1, Aeneas.Std.bind_ok, hv1, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_ck1, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hr2, Aeneas.Std.bind_ok,
        hq2, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hck2, Aeneas.Std.bind_ok, hv2, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_ck2, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hr3, Aeneas.Std.bind_ok,
        hq3, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hck3, Aeneas.Std.bind_ok, hv3, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_ck3, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hr4, Aeneas.Std.bind_ok,
        hq4, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hck4, Aeneas.Std.bind_ok, hv4, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_ck4, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hr5, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    refine ⟨c', ?_, hcb⟩
    unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0; rw [loop]
    simp only [hstep, Aeneas.Std.bind_ok]
    unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 at hc'
    exact hc'

theorem ext_col_vals_f_loop0_bound (STRIDE : Usize) (openings : Slice U8) (base_at : Usize)
    (circle : Array (Array AspisV2.aspis_core.field.quintic.Quintic 21#usize) 4#usize)
    (c1 : Array (Array Std.U64 9#usize) 4#usize)
    (hrun : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle
      (Array.repeat 4#usize (Array.repeat 9#usize 0#u64)) 0#usize = Result.ok c1) :
    ∀ k < 4, ∀ j < 9, ∀ row x, c1.val[k]? = some row → row.val[j]? = some x → x.val ≤ 5 * 4294967295 := by
  have hloop : ∀ (steps : ℕ) (c : Array (Array Std.U64 9#usize) 4#usize) (m : Usize),
      m.val ≤ 5 → 5 - m.val = steps →
      ExtColBound c (m.val * 4294967295) →
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c m = Result.ok c1 →
      ExtColBound c1 (5 * 4294967295) := by
    intro steps
    induction steps with
    | zero =>
      intro c m hm_le hm hinv hr
      have hge : ¬ m < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 at hr
      rw [loop] at hr
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hr
      subst hr
      intro k hk j hj row x hrow hx
      have := hinv k hk j hj row x hrow hx
      have hm5 : m.val = 5 := by omega
      rw [hm5] at this; exact this
    | succ steps ih =>
      intro c m hm_le hm hinv hr
      have hm5 : m.val < 5 := by omega
      have hlt : m < 5#usize := hm5
      have hm1 : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 := usize_add_val m 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 at hr
      rw [loop] at hr; dsimp only at hr
      have hbody_unfold : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body STRIDE openings base_at circle c m =
          (do
            let i ← lift (Std.Usize.wrapping_mul 4#usize m)
            let i1 ← lift (Std.Usize.wrapping_add base_at i)
            let v ← AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f STRIDE openings i1 circle
            let c' ← AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0_loop0 c m v 0#usize
            let m1 ← lift (Std.Usize.wrapping_add m 1#usize)
            Result.ok (ControlFlow.cont (c', m1))) := by
        unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body
        simp only [hlt, ↓reduceIte]
      rw [hbody_unfold] at hr
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc] at hr
      cases hv : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f STRIDE openings
          (Std.Usize.wrapping_add base_at (Std.Usize.wrapping_mul 4#usize m)) circle with
      | vis _ _ => rw [hv, Aeneas.Std.bind_vis] at hr; exact absurd hr (Ne.symm Aeneas.Std.ok_not_vis)
      | div => rw [hv, Aeneas.Std.bind_div] at hr; exact absurd hr (Ne.symm Aeneas.Std.ok_not_div)
      | ret v =>
        rw [hv] at hr; simp only [Aeneas.Std.bind_ok] at hr
        obtain ⟨c', hc', hcb⟩ := ext_col_loop0_loop0_bound m hm5 v (m.val * 4294967295)
          (by omega) 4 c 0#usize (by decide) (by simp)
          (fun kk hkk j hj row x hrow hx => by
            simp only [UScalar.ofNatCore_val_eq, Nat.not_lt_zero, ↓reduceIte]
            exact hinv kk hkk j hj row x hrow hx)
        rw [hc'] at hr; simp only [Aeneas.Std.bind_ok] at hr
        have hcb' : ExtColBound c' ((Std.Usize.wrapping_add m 1#usize).val * 4294967295) := by
          intro k hk j hj row x hrow hx
          have := hcb k hk j hj row x hrow hx
          rw [hm1, Nat.add_mul, Nat.one_mul]; exact this
        exact ih c' (Std.Usize.wrapping_add m 1#usize) (by omega) (by omega) hcb' hr
  have hinit : ExtColBound (Array.repeat 4#usize (Array.repeat 9#usize 0#u64)) ((0#usize).val * 4294967295) := by
    intro k hk j hj row x hrow hx
    rw [arr_repeat_getElem? 4#usize _ k hk] at hrow; cases hrow
    rw [arr_repeat_getElem? 9#usize _ j hj] at hx; cases hx; simp
  exact hloop 5 _ 0#usize (by decide) (by simp) hinit hrun

theorem ext_col_vals_f_loop1_eq_of_bound (c : Array (Array Std.U64 9#usize) 4#usize)
    (hc : ∀ k < 4, ∀ j < 9, ∀ row x, c.val[k]? = some row → row.val[j]? = some x → x.val ≤ 5 * 4294967295)
    (out : Array AspisV2.aspis_core.field.quintic.Quintic 4#usize) (k : Usize) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 c out k =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 c out k := by
  have hbody : ∀ o kk,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body c o kk =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body c o kk := by
    intro o kk
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body
    split_ifs with hlt
    · obtain ⟨ck, hck, gck⟩ := arr_idx_ok c kk hlt
      obtain ⟨x0, hx0, gx0⟩ := arr_idx_ok ck 0#usize (by decide)
      obtain ⟨x1, hx1, gx1⟩ := arr_idx_ok ck 1#usize (by decide)
      obtain ⟨x2, hx2, gx2⟩ := arr_idx_ok ck 2#usize (by decide)
      obtain ⟨x3, hx3, gx3⟩ := arr_idx_ok ck 3#usize (by decide)
      obtain ⟨x4, hx4, gx4⟩ := arr_idx_ok ck 4#usize (by decide)
      obtain ⟨x5, hx5, gx5⟩ := arr_idx_ok ck 5#usize (by decide)
      obtain ⟨x6, hx6, gx6⟩ := arr_idx_ok ck 6#usize (by decide)
      obtain ⟨x7, hx7, gx7⟩ := arr_idx_ok ck 7#usize (by decide)
      obtain ⟨x8, hx8, gx8⟩ := arr_idx_ok ck 8#usize (by decide)
      have b0 := hc kk.val hlt 0 (by decide) ck x0 gck gx0
      have b1 := hc kk.val hlt 1 (by decide) ck x1 gck gx1
      have b2 := hc kk.val hlt 2 (by decide) ck x2 gck gx2
      have b3 := hc kk.val hlt 3 (by decide) ck x3 gck gx3
      have b4 := hc kk.val hlt 4 (by decide) ck x4 gck gx4
      have b5 := hc kk.val hlt 5 (by decide) ck x5 gck gx5
      have b6 := hc kk.val hlt 6 (by decide) ck x6 gck gx6
      have b7 := hc kk.val hlt 7 (by decide) ck x7 gck gx7
      have b8 := hc kk.val hlt 8 (by decide) ck x8 gck gx8
      have hcomb2 : ∀ (u v : Std.U64), u.val ≤ 5 * 4294967295 → v.val ≤ 5 * 4294967295 →
          (Std.U64.wrapping_add u (Std.U64.wrapping_mul 6#u64 v)).val < 2147483647 * 2147483648 := by
        intro u v hu hv
        have hm : (Std.U64.wrapping_mul 6#u64 v).val = 6 * v.val := by
          rw [u64_mul_val_of_lt]; rfl; change 6 * v.val < _; omega
        rw [u64_add_val_of_lt, hm] <;> omega
      have hcomb3 : ∀ (u v w : Std.U64), u.val ≤ 5 * 4294967295 → v.val ≤ 5 * 4294967295 → w.val ≤ 5 * 4294967295 →
          (Std.U64.wrapping_add (Std.U64.wrapping_add u v) (Std.U64.wrapping_mul 6#u64 w)).val < 2147483647 * 2147483648 := by
        intro u v w hu hv hw
        have ha : (Std.U64.wrapping_add u v).val = u.val + v.val := u64_add_val_of_lt u v (by omega)
        have hm : (Std.U64.wrapping_mul 6#u64 w).val = 6 * w.val := by
          rw [u64_mul_val_of_lt]; rfl; change 6 * w.val < _; omega
        rw [u64_add_val_of_lt, ha, hm] <;> omega
      simp only [hck, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      rw [red1_eq_of_lt _ (hcomb2 x0 x5 b0 b5),
          red1_eq_of_lt _ (hcomb3 x1 x5 x6 b1 b5 b6),
          red1_eq_of_lt _ (hcomb3 x2 x6 x7 b2 b6 b7),
          red1_eq_of_lt _ (hcomb3 x3 x7 x8 b3 b7 b8),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega)]
    · rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1
  congr 1; funext ⟨o, kk⟩; exact hbody o kk

/-! ### 2. `external_linear_lazy_24_f` (unconditional) -/

private def ExtLinBound (raw : Array (Array Std.U64 5#usize) 24#usize)
    (sums : Array (Array Std.U64 5#usize) 4#usize) (B : ℕ) : Prop :=
  (∀ idx < 24, ∀ l < 5, ∀ row x, raw.val[idx]? = some row → row.val[l]? = some x → x.val ≤ 7 * 4294967295) ∧
  (∀ c < 4, ∀ l < 5, ∀ row x, sums.val[c]? = some row → row.val[l]? = some x → x.val ≤ B)

private theorem ext_lin_loop0_loop0_bound (s : Usize) (hs : s.val + 3 < 24)
    (q0 q1 q2 q3 : AspisV2.aspis_core.field.quintic.Quintic)
    (B : ℕ) (hB : B ≤ 5 * 7 * 4294967295) :
    ∀ (steps : ℕ) (raw : Array (Array Std.U64 5#usize) 24#usize)
      (sums : Array (Array Std.U64 5#usize) 4#usize) (l : Usize),
      l.val ≤ 5 → 5 - l.val = steps →
      (∀ idx < 24, ∀ ll < 5, ∀ row x, raw.val[idx]? = some row → row.val[ll]? = some x → x.val ≤ 7 * 4294967295) →
      (∀ c < 4, ∀ ll < 5, ∀ row x, sums.val[c]? = some row → row.val[ll]? = some x →
        x.val ≤ if ll < l.val then B + 7 * 4294967295 else B) →
      ∃ raw' sums',
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0
          raw sums s q0 q1 q2 q3 l = Result.ok (raw', sums') ∧
        ExtLinBound raw' sums' (B + 7 * 4294967295) := by
  intro steps
  induction steps with
  | zero =>
    intro raw sums l hl_le hl hraw hsums
    have hge : ¬ l < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨raw, sums, ?_, hraw, ?_⟩
    · unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0; rw [loop]
      simp only [AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · intro c hc ll hll row x hrow hx
      have h1 := hsums c hc ll hll row x hrow hx
      have : ll < l.val := by omega
      simp only [this, ↓reduceIte] at h1; exact h1
  | succ steps ih =>
    intro raw sums l hl_le hl hraw hsums
    have hl5 : l.val < 5 := by omega
    have hlt : l < 5#usize := hl5
    have hs1 : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := usize_add_val s 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hs2 : (Std.Usize.wrapping_add s 2#usize).val = s.val + 2 := usize_add_val s 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hs3 : (Std.Usize.wrapping_add s 3#usize).val = s.val + 3 := usize_add_val s 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hl1 : (Std.Usize.wrapping_add l 1#usize).val = l.val + 1 := usize_add_val l 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨i0, hi0, _⟩ := arr_idx_ok q0 l hl5
    obtain ⟨i1, hi1, _⟩ := arr_idx_ok q1 l hl5
    obtain ⟨i2, hi2, _⟩ := arr_idx_ok q2 l hl5
    obtain ⟨i3, hi3, _⟩ := arr_idx_ok q3 l hl5
    set a := UScalar.cast .U64 i0
    set b := UScalar.cast .U64 i1
    set c := UScalar.cast .U64 i2
    set d := UScalar.cast .U64 i3
    have ha : a.val ≤ 4294967295 := cast_u32_u64_le i0
    have hb : b.val ≤ 4294967295 := cast_u32_u64_le i1
    have hc : c.val ≤ 4294967295 := cast_u32_u64_le i2
    have hd : d.val ≤ 4294967295 := cast_u32_u64_le i3
    set t01 := Std.U64.wrapping_add a b
    set t23 := Std.U64.wrapping_add c d
    set t0123 := Std.U64.wrapping_add t01 t23
    set t01123 := Std.U64.wrapping_add t0123 b
    set t01233 := Std.U64.wrapping_add t0123 d
    set r0 := Std.U64.wrapping_add t01123 t01
    set r1 := Std.U64.wrapping_add t01123 (Std.U64.wrapping_mul 2#u64 c)
    set r2 := Std.U64.wrapping_add t01233 t23
    set r3 := Std.U64.wrapping_add t01233 (Std.U64.wrapping_mul 2#u64 a)
    have ht01 : t01.val ≤ 2 * 4294967295 := by rw [show t01.val = a.val + b.val from u64_add_val_of_lt a b (by omega)]; omega
    have ht23 : t23.val ≤ 2 * 4294967295 := by rw [show t23.val = c.val + d.val from u64_add_val_of_lt c d (by omega)]; omega
    have ht0123 : t0123.val ≤ 4 * 4294967295 := by rw [show t0123.val = t01.val + t23.val from u64_add_val_of_lt t01 t23 (by omega)]; omega
    have ht01123 : t01123.val ≤ 5 * 4294967295 := by rw [show t01123.val = t0123.val + b.val from u64_add_val_of_lt t0123 b (by omega)]; omega
    have ht01233 : t01233.val ≤ 5 * 4294967295 := by rw [show t01233.val = t0123.val + d.val from u64_add_val_of_lt t0123 d (by omega)]; omega
    have hr0_le : r0.val ≤ 7 * 4294967295 := by rw [show r0.val = t01123.val + t01.val from u64_add_val_of_lt t01123 t01 (by omega)]; omega
    have hr1_le : r1.val ≤ 7 * 4294967295 := by
      have hm : (Std.U64.wrapping_mul 2#u64 c).val = 2 * c.val := by rw [u64_mul_val_of_lt]; rfl; change 2 * c.val < _; omega
      rw [show r1.val = t01123.val + (Std.U64.wrapping_mul 2#u64 c).val from u64_add_val_of_lt _ _ (by omega), hm]; omega
    have hr2_le : r2.val ≤ 7 * 4294967295 := by rw [show r2.val = t01233.val + t23.val from u64_add_val_of_lt t01233 t23 (by omega)]; omega
    have hr3_le : r3.val ≤ 7 * 4294967295 := by
      have hm : (Std.U64.wrapping_mul 2#u64 a).val = 2 * a.val := by rw [u64_mul_val_of_lt]; rfl; change 2 * a.val < _; omega
      rw [show r3.val = t01233.val + (Std.U64.wrapping_mul 2#u64 a).val from u64_add_val_of_lt _ _ (by omega), hm]; omega
    obtain ⟨ra0, back_r0, hm_r0, gra0, hbr0⟩ := arr_index_mut_ok raw s (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨ra0', hra0', gra0s, gra0n⟩ := arr_update_ok ra0 l r0 hl5
    set raw1 := back_r0 ra0'
    obtain ⟨ra1, back_r1, hm_r1, gra1, hbr1⟩ := arr_index_mut_ok raw1 (Std.Usize.wrapping_add s 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨ra1', hra1', gra1s, gra1n⟩ := arr_update_ok ra1 l r1 hl5
    set raw2 := back_r1 ra1'
    obtain ⟨ra2, back_r2, hm_r2, gra2, hbr2⟩ := arr_index_mut_ok raw2 (Std.Usize.wrapping_add s 2#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨ra2', hra2', gra2s, gra2n⟩ := arr_update_ok ra2 l r2 hl5
    set raw3 := back_r2 ra2'
    obtain ⟨ra3, back_r3, hm_r3, gra3, hbr3⟩ := arr_index_mut_ok raw3 (Std.Usize.wrapping_add s 3#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨ra3', hra3', gra3s, gra3n⟩ := arr_update_ok ra3 l r3 hl5
    set raw4 := back_r3 ra3'
    obtain ⟨sc0, hsc0, gsc0⟩ := arr_idx_ok sums 0#usize (by decide)
    obtain ⟨sv0, hsv0, gsv0⟩ := arr_idx_ok sc0 l hl5
    obtain ⟨sc0', back_s0, hm_s0, gsc0', hbs0⟩ := arr_index_mut_ok sums 0#usize (by decide)
    have hsc0_eq : sc0' = sc0 := Option.some.inj (gsc0'.symm.trans gsc0); subst sc0'
    obtain ⟨sa0, hsa0, gsa0s, gsa0n⟩ := arr_update_ok sc0 l (Std.U64.wrapping_add sv0 r0) hl5
    set sums1 := back_s0 sa0
    obtain ⟨sc1, hsc1, gsc1⟩ := arr_idx_ok sums1 1#usize (by decide)
    obtain ⟨sv1, hsv1, gsv1⟩ := arr_idx_ok sc1 l hl5
    obtain ⟨sc1', back_s1, hm_s1, gsc1', hbs1⟩ := arr_index_mut_ok sums1 1#usize (by decide)
    have hsc1_eq : sc1' = sc1 := Option.some.inj (gsc1'.symm.trans gsc1); subst sc1'
    obtain ⟨sa1, hsa1, gsa1s, gsa1n⟩ := arr_update_ok sc1 l (Std.U64.wrapping_add sv1 r1) hl5
    set sums2 := back_s1 sa1
    obtain ⟨sc2, hsc2, gsc2⟩ := arr_idx_ok sums2 2#usize (by decide)
    obtain ⟨sv2, hsv2, gsv2⟩ := arr_idx_ok sc2 l hl5
    obtain ⟨sc2', back_s2, hm_s2, gsc2', hbs2⟩ := arr_index_mut_ok sums2 2#usize (by decide)
    have hsc2_eq : sc2' = sc2 := Option.some.inj (gsc2'.symm.trans gsc2); subst sc2'
    obtain ⟨sa2, hsa2, gsa2s, gsa2n⟩ := arr_update_ok sc2 l (Std.U64.wrapping_add sv2 r2) hl5
    set sums3 := back_s2 sa2
    obtain ⟨sc3, hsc3, gsc3⟩ := arr_idx_ok sums3 3#usize (by decide)
    obtain ⟨sv3, hsv3, gsv3⟩ := arr_idx_ok sc3 l hl5
    obtain ⟨sc3', back_s3, hm_s3, gsc3', hbs3⟩ := arr_index_mut_ok sums3 3#usize (by decide)
    have hsc3_eq : sc3' = sc3 := Option.some.inj (gsc3'.symm.trans gsc3); subst sc3'
    obtain ⟨sa3, hsa3, gsa3s, gsa3n⟩ := arr_update_ok sc3 l (Std.U64.wrapping_add sv3 r3) hl5
    set sums4 := back_s3 sa3
    have hraw4 : ∀ idx < 24, ∀ ll < 5, ∀ row x, raw4.val[idx]? = some row → row.val[ll]? = some x → x.val ≤ 7 * 4294967295 := by
      intro idx hidx ll hll row x hrow hx
      by_cases h3 : idx = (Std.Usize.wrapping_add s 3#usize).val
      · rw [h3, (hbr3 ra3').1] at hrow; cases hrow
        by_cases hle : ll = l.val
        · rw [hle, gra3s] at hx; cases hx; exact hr3_le
        · rw [gra3n ll hle] at hx
          have gra3' : raw.val[idx]? = some ra3 := by
            rw [← h3] at gra3; rw [(hbr2 ra2').2 idx (by omega), (hbr1 ra1').2 idx (by omega), (hbr0 ra0').2 idx (by omega)] at gra3; exact gra3
          exact hraw idx hidx ll hll ra3 x gra3' hx
      · rw [(hbr3 ra3').2 idx h3] at hrow
        by_cases h2 : idx = (Std.Usize.wrapping_add s 2#usize).val
        · rw [h2, (hbr2 ra2').1] at hrow; cases hrow
          by_cases hle : ll = l.val
          · rw [hle, gra2s] at hx; cases hx; exact hr2_le
          · rw [gra2n ll hle] at hx
            have gra2' : raw.val[idx]? = some ra2 := by
              rw [← h2] at gra2; rw [(hbr1 ra1').2 idx (by omega), (hbr0 ra0').2 idx (by omega)] at gra2; exact gra2
            exact hraw idx hidx ll hll ra2 x gra2' hx
        · rw [(hbr2 ra2').2 idx h2] at hrow
          by_cases h1 : idx = (Std.Usize.wrapping_add s 1#usize).val
          · rw [h1, (hbr1 ra1').1] at hrow; cases hrow
            by_cases hle : ll = l.val
            · rw [hle, gra1s] at hx; cases hx; exact hr1_le
            · rw [gra1n ll hle] at hx
              have gra1' : raw.val[idx]? = some ra1 := by
                rw [← h1] at gra1; rw [(hbr0 ra0').2 idx (by omega)] at gra1; exact gra1
              exact hraw idx hidx ll hll ra1 x gra1' hx
          · rw [(hbr1 ra1').2 idx h1] at hrow
            by_cases h0 : idx = s.val
            · rw [h0, (hbr0 ra0').1] at hrow; cases hrow
              by_cases hle : ll = l.val
              · rw [hle, gra0s] at hx; cases hx; exact hr0_le
              · rw [gra0n ll hle] at hx; exact hraw s.val (by omega) ll hll ra0 x gra0 hx
            · rw [(hbr0 ra0').2 idx h0] at hrow; exact hraw idx hidx ll hll row x hrow hx
    simp only [UScalar.ofNatCore_val_eq] at gsc0 gsc1 gsc2 gsc3
    have hsums4 : ∀ cc (hcc : cc < 4), ∀ ll < 5, ∀ row x, sums4.val[cc]? = some row → row.val[ll]? = some x →
        x.val ≤ if ll < (Std.Usize.wrapping_add l 1#usize).val then B + 7 * 4294967295 else B := by
      intro cc hcc ll hll row x hrow hx
      have hsc1_orig : sums.val[1]? = some sc1 := by
        have := (hbs0 sa0).2 1 (by decide); rw [← this]; exact gsc1
      have hsc2_orig : sums.val[2]? = some sc2 := by
        have h1 := (hbs1 sa1).2 2 (by decide); have h2 := (hbs0 sa0).2 2 (by decide)
        rw [← h2, ← h1]; exact gsc2
      have hsc3_orig : sums.val[3]? = some sc3 := by
        have h1 := (hbs2 sa2).2 3 (by decide); have h2 := (hbs1 sa1).2 3 (by decide); have h3 := (hbs0 sa0).2 3 (by decide)
        rw [← h3, ← h2, ← h1]; exact gsc3
      have hsv0_le : sv0.val ≤ B := by
        have h1 := hsums 0 (by decide) l.val hl5 sc0 sv0 gsc0 gsv0; simp only [Nat.lt_irrefl, ↓reduceIte] at h1; exact h1
      have hsv1_le : sv1.val ≤ B := by
        have h1 := hsums 1 (by decide) l.val hl5 sc1 sv1 hsc1_orig gsv1; simp only [Nat.lt_irrefl, ↓reduceIte] at h1; exact h1
      have hsv2_le : sv2.val ≤ B := by
        have h1 := hsums 2 (by decide) l.val hl5 sc2 sv2 hsc2_orig gsv2; simp only [Nat.lt_irrefl, ↓reduceIte] at h1; exact h1
      have hsv3_le : sv3.val ≤ B := by
        have h1 := hsums 3 (by decide) l.val hl5 sc3 sv3 hsc3_orig gsv3; simp only [Nat.lt_irrefl, ↓reduceIte] at h1; exact h1
      have h0s : sums1.val[0]? = some sa0 := (hbs0 sa0).1
      have h1s : sums2.val[1]? = some sa1 := (hbs1 sa1).1
      have h2s : sums3.val[2]? = some sa2 := (hbs2 sa2).1
      have h3s : sums4.val[3]? = some sa3 := (hbs3 sa3).1
      match cc, hcc with
      | 0, _ =>
        have hrow' : row = sa0 := by
          rw [(hbs3 sa3).2 0 (by decide), (hbs2 sa2).2 0 (by decide), (hbs1 sa1).2 0 (by decide), h0s] at hrow
          exact Option.some.inj hrow.symm
        subst hrow'
        by_cases hle : ll = l.val
        · rw [hle, gsa0s] at hx; cases hx
          have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
          simp only [this, ↓reduceIte]; rw [u64_add_val_of_lt] <;> omega
        · rw [gsa0n ll hle] at hx
          have h1 := hsums 0 (by decide) ll hll sc0 x gsc0 hx
          by_cases hltl : ll < l.val
          · have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
          · have : ¬ ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
      | 1, _ =>
        have hrow' : row = sa1 := by
          rw [(hbs3 sa3).2 1 (by decide), (hbs2 sa2).2 1 (by decide), h1s] at hrow
          exact Option.some.inj hrow.symm
        subst hrow'
        by_cases hle : ll = l.val
        · rw [hle, gsa1s] at hx; cases hx
          have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
          simp only [this, ↓reduceIte]; rw [u64_add_val_of_lt] <;> omega
        · rw [gsa1n ll hle] at hx
          have h1 := hsums 1 (by decide) ll hll sc1 x hsc1_orig hx
          by_cases hltl : ll < l.val
          · have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
          · have : ¬ ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
      | 2, _ =>
        have hrow' : row = sa2 := by
          rw [(hbs3 sa3).2 2 (by decide), h2s] at hrow
          exact Option.some.inj hrow.symm
        subst hrow'
        by_cases hle : ll = l.val
        · rw [hle, gsa2s] at hx; cases hx
          have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
          simp only [this, ↓reduceIte]; rw [u64_add_val_of_lt] <;> omega
        · rw [gsa2n ll hle] at hx
          have h1 := hsums 2 (by decide) ll hll sc2 x hsc2_orig hx
          by_cases hltl : ll < l.val
          · have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
          · have : ¬ ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
      | 3, _ =>
        have hrow' : row = sa3 := by rw [h3s] at hrow; exact Option.some.inj hrow.symm
        subst hrow'
        by_cases hle : ll = l.val
        · rw [hle, gsa3s] at hx; cases hx
          have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
          simp only [this, ↓reduceIte]; rw [u64_add_val_of_lt] <;> omega
        · rw [gsa3n ll hle] at hx
          have h1 := hsums 3 (by decide) ll hll sc3 x hsc3_orig hx
          by_cases hltl : ll < l.val
          · have : ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
          · have : ¬ ll < (Std.Usize.wrapping_add l 1#usize).val := by omega
            simp only [hltl, ↓reduceIte] at h1; simp only [this, ↓reduceIte]; exact h1
    obtain ⟨raw', sums', hrec, hbd⟩ := ih raw4 sums4 (Std.Usize.wrapping_add l 1#usize) (by omega) (by omega) hraw4 hsums4
    have hstep : AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body
        s q0 q1 q2 q3 raw sums l = Result.ok (ControlFlow.cont (raw4, sums4, Std.Usize.wrapping_add l 1#usize)) := by
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body
      rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), hi0, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hi1, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hi2, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hi3, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_r0, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hra0', Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      dsimp only
      dsimp only [raw1, raw2, raw3, raw4, sums1, sums2, sums3, sums4] at hm_r1 hm_r2 hm_r3 hsc1 hm_s1 hsc2 hm_s2 hsc3 hm_s3 ⊢
      rw [hm_r1, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hra1', Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_r2, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hra2', Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_r3, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hra3', Aeneas.Std.bind_ok,
        hsc0, Aeneas.Std.bind_ok, hsv0, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_s0, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hsa0, Aeneas.Std.bind_ok,
        hsc1, Aeneas.Std.bind_ok, hsv1, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_s1, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hsa1, Aeneas.Std.bind_ok,
        hsc2, Aeneas.Std.bind_ok, hsv2, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_s2, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hsa2, Aeneas.Std.bind_ok,
        hsc3, Aeneas.Std.bind_ok, hsv3, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        hm_s3, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, hsa3, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    refine ⟨raw', sums', ?_, hbd⟩
    unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0; rw [loop]
    simp only [hstep, Aeneas.Std.bind_ok]
    unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 at hrec
    exact hrec

theorem external_linear_lazy_24_f_loop0_bound
    (state : Array AspisV2.aspis_core.field.quintic.Quintic 24#usize) :
    ∃ raw1 sums1,
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 state
        (Array.repeat 24#usize (Array.repeat 5#usize 0#u64))
        (Array.repeat 4#usize (Array.repeat 5#usize 0#u64)) 0#usize = Result.ok (raw1, sums1) ∧
      (∀ idx < 24, ∀ l < 5, ∀ row x, raw1.val[idx]? = some row → row.val[l]? = some x → x.val ≤ 7 * 4294967295) ∧
      (∀ c < 4, ∀ l < 5, ∀ row x, sums1.val[c]? = some row → row.val[l]? = some x → x.val ≤ 42 * 4294967295) := by
  have hloop : ∀ (steps : ℕ) (raw : Array (Array Std.U64 5#usize) 24#usize)
      (sums : Array (Array Std.U64 5#usize) 4#usize) (g : Usize),
      g.val ≤ 6 → 6 - g.val = steps →
      ExtLinBound raw sums (g.val * 7 * 4294967295) →
      ∃ raw1 sums1,
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 state raw sums g =
          Result.ok (raw1, sums1) ∧
        ExtLinBound raw1 sums1 (42 * 4294967295) := by
    intro steps
    induction steps with
    | zero =>
      intro raw sums g hg_le hg hinv
      have hge : ¬ g < 6#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨raw, sums, ?_, ?_⟩
      · unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0; rw [loop]
        simp only [AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body,
          hge, ↓reduceIte, Aeneas.Std.bind_ok]
      · have hg6 : g.val = 6 := by omega
        rw [hg6] at hinv; exact hinv
    | succ steps ih =>
      intro raw sums g hg_le hg hinv
      have hg6 : g.val < 6 := by omega
      have hlt : g < 6#usize := hg6
      have hs : (Std.Usize.wrapping_mul 4#usize g).val = 4 * g.val := usize_mul_val 4#usize g (by simp only [UScalar.ofNatCore_val_eq]; omega)
      set s := Std.Usize.wrapping_mul 4#usize g
      have hs1 : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 := usize_add_val s 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hs2 : (Std.Usize.wrapping_add s 2#usize).val = s.val + 2 := usize_add_val s 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hs3 : (Std.Usize.wrapping_add s 3#usize).val = s.val + 3 := usize_add_val s 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hg1 : (Std.Usize.wrapping_add g 1#usize).val = g.val + 1 := usize_add_val g 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨q0, hq0, _⟩ := arr_idx_ok state s (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨q1, hq1, _⟩ := arr_idx_ok state (Std.Usize.wrapping_add s 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨q2, hq2, _⟩ := arr_idx_ok state (Std.Usize.wrapping_add s 2#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨q3, hq3, _⟩ := arr_idx_ok state (Std.Usize.wrapping_add s 3#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨raw', sums', hinner, hbd⟩ := ext_lin_loop0_loop0_bound s (by omega) q0 q1 q2 q3
        (g.val * 7 * 4294967295) (by omega) 5 raw sums 0#usize (by decide) (by simp)
        hinv.1 (fun c hc ll hll row x hrow hx => by
          simp only [UScalar.ofNatCore_val_eq, Nat.not_lt_zero, ↓reduceIte]
          exact hinv.2 c hc ll hll row x hrow hx)
      have hbd' : ExtLinBound raw' sums' ((Std.Usize.wrapping_add g 1#usize).val * 7 * 4294967295) := by
        refine ⟨hbd.1, fun c hc l hl row x hrow hx => ?_⟩
        have := hbd.2 c hc l hl row x hrow hx
        rw [hg1]; omega
      obtain ⟨raw1, sums1, hrec, hfinal⟩ := ih raw' sums' (Std.Usize.wrapping_add g 1#usize) (by omega) (by omega) hbd'
      have hstep : AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
          state raw sums g = Result.ok (ControlFlow.cont (raw', sums', Std.Usize.wrapping_add g 1#usize)) := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        dsimp only [s] at hq0 hq1 hq2 hq3 hinner
        rw [hq0]; simp only [Aeneas.Std.bind_ok]
        rw [hq1]; simp only [Aeneas.Std.bind_ok]
        rw [hq2]; simp only [Aeneas.Std.bind_ok]
        rw [hq3]; simp only [Aeneas.Std.bind_ok]
        rw [hinner]; simp only [Aeneas.Std.bind_ok]; rfl
      refine ⟨raw1, sums1, ?_, hfinal⟩
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0; rw [loop]
      simp only [hstep, Aeneas.Std.bind_ok]
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 at hrec
      exact hrec
  have hinit : ExtLinBound (Array.repeat 24#usize (Array.repeat 5#usize 0#u64))
      (Array.repeat 4#usize (Array.repeat 5#usize 0#u64)) ((0#usize).val * 7 * 4294967295) := by
    refine ⟨?_, ?_⟩
    · intro idx hidx l hl row x hrow hx
      rw [arr_repeat_getElem? 24#usize _ idx hidx] at hrow; cases hrow
      rw [arr_repeat_getElem? 5#usize _ l hl] at hx; cases hx; simp
    · intro c hc l hl row x hrow hx
      rw [arr_repeat_getElem? 4#usize _ c hc] at hrow; cases hrow
      rw [arr_repeat_getElem? 5#usize _ l hl] at hx; cases hx; simp
  exact hloop 6 _ _ 0#usize (by decide) (by simp) hinit

theorem external_linear_lazy_24_f_loop1_eq_of_bound
    (raw : Array (Array Std.U64 5#usize) 24#usize) (sums : Array (Array Std.U64 5#usize) 4#usize)
    (hraw : ∀ idx < 24, ∀ l < 5, ∀ row x, raw.val[idx]? = some row → row.val[l]? = some x → x.val ≤ 7 * 4294967295)
    (hsums : ∀ c < 4, ∀ l < 5, ∀ row x, sums.val[c]? = some row → row.val[l]? = some x → x.val ≤ 42 * 4294967295)
    (state : Array AspisV2.aspis_core.field.quintic.Quintic 24#usize) (idx : Usize) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 state raw sums idx =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1 state raw sums idx := by
  have hbody : ∀ st i,
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body raw sums st i =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body raw sums st i := by
    intro st i
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body
    split_ifs with hlt
    · have hc4 : (i &&& 3#usize).val < 4 := by
        rw [UScalar.val_and]; change i.val &&& (2 ^ 2 - 1) < 4
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
      obtain ⟨r, hr, gr⟩ := arr_idx_ok raw i hlt
      obtain ⟨sc, hsc, gsc⟩ := arr_idx_ok sums (i &&& 3#usize) hc4
      obtain ⟨r0, hr0, gr0⟩ := arr_idx_ok r 0#usize (by decide); obtain ⟨s0, hs0, gs0⟩ := arr_idx_ok sc 0#usize (by decide)
      obtain ⟨r1, hr1, gr1⟩ := arr_idx_ok r 1#usize (by decide); obtain ⟨s1, hs1, gs1⟩ := arr_idx_ok sc 1#usize (by decide)
      obtain ⟨r2, hr2, gr2⟩ := arr_idx_ok r 2#usize (by decide); obtain ⟨s2, hs2, gs2⟩ := arr_idx_ok sc 2#usize (by decide)
      obtain ⟨r3, hr3, gr3⟩ := arr_idx_ok r 3#usize (by decide); obtain ⟨s3, hs3, gs3⟩ := arr_idx_ok sc 3#usize (by decide)
      obtain ⟨r4, hr4, gr4⟩ := arr_idx_ok r 4#usize (by decide); obtain ⟨s4, hs4, gs4⟩ := arr_idx_ok sc 4#usize (by decide)
      have br0 := hraw i.val hlt 0 (by decide) r r0 gr gr0; have bs0 := hsums _ hc4 0 (by decide) sc s0 gsc gs0
      have br1 := hraw i.val hlt 1 (by decide) r r1 gr gr1; have bs1 := hsums _ hc4 1 (by decide) sc s1 gsc gs1
      have br2 := hraw i.val hlt 2 (by decide) r r2 gr gr2; have bs2 := hsums _ hc4 2 (by decide) sc s2 gsc gs2
      have br3 := hraw i.val hlt 3 (by decide) r r3 gr gr3; have bs3 := hsums _ hc4 3 (by decide) sc s3 gsc gs3
      have br4 := hraw i.val hlt 4 (by decide) r r4 gr gr4; have bs4 := hsums _ hc4 4 (by decide) sc s4 gsc gs4
      simp only [hr, hsc, hr0, hs0, hr1, hs1, hr2, hs2, hr3, hs3, hr4, hs4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega)]
    · rfl
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1
  congr 1; funext ⟨st, i⟩; exact hbody st i

/-! ### 3. `internal_linear_lazy_24_f` (canonical lane 0) -/

theorem internal_linear_lazy_24_f_eq_of_lane0_lt
    (state : Array AspisV2.aspis_core.field.quintic.Quintic 24#usize)
    (hlane0 : ∀ q0, state.val[0]? = some q0 → ∀ l < 5, (q0.val[l]?.getD 0#u32).val < 2147483647) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f state =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f state := by
  have hloop0_eq :
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 := by
    have hb : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body := rfl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0
    rw [hb]
  obtain ⟨q0, hq0, gq0⟩ := arr_idx_ok state 0#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gq0
  have hloop0_ok : ∀ (steps : ℕ) (sums : Array Std.U64 5#usize) (lane : Usize),
      lane.val ≤ 24 → 24 - lane.val = steps →
      (∀ l < 5, ∀ x, sums.val[l]? = some x → x.val ≤ lane.val * 4294967295 ∧
        (1 ≤ lane.val → (q0.val[l]?.getD 0#u32).val ≤ x.val)) →
      ∃ sums1, AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 state sums lane =
        Result.ok sums1 ∧
        ∀ l < 5, ∀ x, sums1.val[l]? = some x → x.val ≤ 24 * 4294967295 ∧ (q0.val[l]?.getD 0#u32).val ≤ x.val := by
    intro steps
    induction steps with
    | zero =>
      intro sums lane hln_le hln hinv
      have hge : ¬ lane < 24#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨sums, ?_, fun l hl x hx => by
        have ⟨h1, h2⟩ := hinv l hl x hx
        have : lane.val = 24 := by omega
        rw [this] at h1 h2; exact ⟨h1, h2 (by decide)⟩⟩
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0; rw [loop]
      simp only [AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro sums lane hln_le hln hinv
      have hln24 : lane.val < 24 := by omega
      have hlt : lane < 24#usize := hln24
      have hln1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 := usize_add_val lane 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨ql, hql, gql⟩ := arr_idx_ok state lane hln24
      obtain ⟨a0, ha0, ga0⟩ := arr_idx_ok ql 0#usize (by decide)
      obtain ⟨a1, ha1, ga1⟩ := arr_idx_ok ql 1#usize (by decide)
      obtain ⟨a2, ha2, ga2⟩ := arr_idx_ok ql 2#usize (by decide)
      obtain ⟨a3, ha3, ga3⟩ := arr_idx_ok ql 3#usize (by decide)
      obtain ⟨a4, ha4, ga4⟩ := arr_idx_ok ql 4#usize (by decide)
      obtain ⟨s0, hs0, gs0⟩ := arr_idx_ok sums 0#usize (by decide)
      obtain ⟨sums1, hsu1, gsu1s, gsu1n⟩ := arr_update_ok sums 0#usize (Std.U64.wrapping_add s0 (UScalar.cast .U64 a0)) (by decide)
      obtain ⟨s1, hs1, gs1⟩ := arr_idx_ok sums1 1#usize (by decide)
      obtain ⟨sums2, hsu2, gsu2s, gsu2n⟩ := arr_update_ok sums1 1#usize (Std.U64.wrapping_add s1 (UScalar.cast .U64 a1)) (by decide)
      obtain ⟨s2, hs2, gs2⟩ := arr_idx_ok sums2 2#usize (by decide)
      obtain ⟨sums3, hsu3, gsu3s, gsu3n⟩ := arr_update_ok sums2 2#usize (Std.U64.wrapping_add s2 (UScalar.cast .U64 a2)) (by decide)
      obtain ⟨s3, hs3, gs3⟩ := arr_idx_ok sums3 3#usize (by decide)
      obtain ⟨sums4, hsu4, gsu4s, gsu4n⟩ := arr_update_ok sums3 3#usize (Std.U64.wrapping_add s3 (UScalar.cast .U64 a3)) (by decide)
      obtain ⟨s4, hs4, gs4⟩ := arr_idx_ok sums4 4#usize (by decide)
      obtain ⟨sums5, hsu5, gsu5s, gsu5n⟩ := arr_update_ok sums4 4#usize (Std.U64.wrapping_add s4 (UScalar.cast .U64 a4)) (by decide)
      simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4 gs0 gs1 gs2 gs3 gs4 gsu1s gsu2s gsu3s gsu4s gsu5s
      have gs1_o : sums.val[1]? = some s1 := by rw [gsu1n 1 (by decide)] at gs1; exact gs1
      have gs2_o : sums.val[2]? = some s2 := by rw [gsu2n 2 (by decide), gsu1n 2 (by decide)] at gs2; exact gs2
      have gs3_o : sums.val[3]? = some s3 := by rw [gsu3n 3 (by decide), gsu2n 3 (by decide), gsu1n 3 (by decide)] at gs3; exact gs3
      have gs4_o : sums.val[4]? = some s4 := by rw [gsu4n 4 (by decide), gsu3n 4 (by decide), gsu2n 4 (by decide), gsu1n 4 (by decide)] at gs4; exact gs4
      have hinv' : ∀ l (hl : l < 5), ∀ x, sums5.val[l]? = some x →
          x.val ≤ (Std.Usize.wrapping_add lane 1#usize).val * 4294967295 ∧
          (1 ≤ (Std.Usize.wrapping_add lane 1#usize).val → (q0.val[l]?.getD 0#u32).val ≤ x.val) := by
        intro l hl x hx
        have hstep_lane : ∀ (l' : ℕ) (sj : Std.U64) (aj : Std.U32),
            sj.val ≤ lane.val * 4294967295 →
            (1 ≤ lane.val → (q0.val[l']?.getD 0#u32).val ≤ sj.val) →
            (lane.val = 0 → q0.val[l']? = some aj) →
            (Std.U64.wrapping_add sj (UScalar.cast .U64 aj)).val ≤ (lane.val + 1) * 4294967295 ∧
            (q0.val[l']?.getD 0#u32).val ≤ (Std.U64.wrapping_add sj (UScalar.cast .U64 aj)).val := by
          intro l' sj aj hsj1 hsj2 h0eq
          have haj := cast_u32_u64_le aj
          have hadd : (Std.U64.wrapping_add sj (UScalar.cast .U64 aj)).val = sj.val + aj.val := by
            have h1 := u64_add_val_of_lt sj (UScalar.cast .U64 aj) (by omega)
            rw [h1, U32.cast_U64_val_eq]
          rw [hadd]
          refine ⟨by rw [U32.cast_U64_val_eq] at haj; omega, ?_⟩
          by_cases h0 : lane.val = 0
          · rw [h0eq h0]; simp
          · have := hsj2 (by omega); omega
        match l, hl, hx with
        | 0, _, hx =>
          rw [gsu5n 0 (by decide), gsu4n 0 (by decide), gsu3n 0 (by decide), gsu2n 0 (by decide), gsu1s] at hx; cases hx
          have ⟨h1, h2⟩ := hinv 0 (by decide) s0 gs0
          have ⟨r1, r2⟩ := hstep_lane 0 s0 a0 h1 h2 (fun h0 => by
            have : ql = q0 := Option.some.inj ((h0 ▸ gql).symm.trans gq0); subst this; exact ga0)
          rw [hln1]; exact ⟨r1, fun _ => r2⟩
        | 1, _, hx =>
          rw [gsu5n 1 (by decide), gsu4n 1 (by decide), gsu3n 1 (by decide), gsu2s] at hx; cases hx
          have ⟨h1, h2⟩ := hinv 1 (by decide) s1 gs1_o
          have ⟨r1, r2⟩ := hstep_lane 1 s1 a1 h1 h2 (fun h0 => by
            have : ql = q0 := Option.some.inj ((h0 ▸ gql).symm.trans gq0); subst this; exact ga1)
          rw [hln1]; exact ⟨r1, fun _ => r2⟩
        | 2, _, hx =>
          rw [gsu5n 2 (by decide), gsu4n 2 (by decide), gsu3s] at hx; cases hx
          have ⟨h1, h2⟩ := hinv 2 (by decide) s2 gs2_o
          have ⟨r1, r2⟩ := hstep_lane 2 s2 a2 h1 h2 (fun h0 => by
            have : ql = q0 := Option.some.inj ((h0 ▸ gql).symm.trans gq0); subst this; exact ga2)
          rw [hln1]; exact ⟨r1, fun _ => r2⟩
        | 3, _, hx =>
          rw [gsu5n 3 (by decide), gsu4s] at hx; cases hx
          have ⟨h1, h2⟩ := hinv 3 (by decide) s3 gs3_o
          have ⟨r1, r2⟩ := hstep_lane 3 s3 a3 h1 h2 (fun h0 => by
            have : ql = q0 := Option.some.inj ((h0 ▸ gql).symm.trans gq0); subst this; exact ga3)
          rw [hln1]; exact ⟨r1, fun _ => r2⟩
        | 4, _, hx =>
          rw [gsu5s] at hx; cases hx
          have ⟨h1, h2⟩ := hinv 4 (by decide) s4 gs4_o
          have ⟨r1, r2⟩ := hstep_lane 4 s4 a4 h1 h2 (fun h0 => by
            have : ql = q0 := Option.some.inj ((h0 ▸ gql).symm.trans gq0); subst this; exact ga4)
          rw [hln1]; exact ⟨r1, fun _ => r2⟩
      obtain ⟨sums_end, hrec, hbd⟩ := ih sums5 (Std.Usize.wrapping_add lane 1#usize) (by omega) (by omega) hinv'
      have hstep : AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body
          state sums lane = Result.ok (ControlFlow.cont (sums5, Std.Usize.wrapping_add lane 1#usize)) := by
        unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0.body
        simp only [hlt, ↓reduceIte, hql, ha0, ha1, ha2, ha3, ha4, hs0, hsu1, hs1, hsu2, hs2, hsu3, hs3, hsu4, hs4, hsu5,
          Aeneas.Std.lift, Aeneas.Std.bind_ok]
      refine ⟨sums_end, ?_, hbd⟩
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0; rw [loop]
      simp only [hstep, Aeneas.Std.bind_ok]
      unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop0 at hrec
      exact hrec
  obtain ⟨sums1, hsums1, hsums1_bd⟩ := hloop0_ok 24 (Array.repeat 5#usize 0#u64) 0#usize (by decide) (by simp)
    (fun l hl x hx => by rw [arr_repeat_getElem? 5#usize _ l hl] at hx; cases hx; simp)
  have hshifts_eq : AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 =
      AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24 := by
    unfold AspisV2Pin8.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
      AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24; rfl
  have hshifts_le : ∀ (idx : Usize) (v : U8), idx.val < 23 →
      AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val[idx.val]? = some v → v.val ≤ 22 := by
    intro idx v hidx hv
    have hval : AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24.val =
        [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8,
         12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8] := by
      unfold AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24; rfl
    rw [hval] at hv
    have hmem : v ∈ [0#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 9#u8, 10#u8, 11#u8,
         12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 18#u8, 19#u8, 20#u8, 21#u8, 22#u8] := List.mem_of_getElem? hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hloop1_eq : ∀ st lane, 1 ≤ lane.val → lane.val ≤ 24 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 st sums1 lane =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 st sums1 lane := by
    intro st lane h1 h24
    have hrec : ∀ (steps : ℕ) (st : Array AspisV2.aspis_core.field.quintic.Quintic 24#usize) (ln : Usize),
        ln.val ≤ 24 → 24 - ln.val = steps → 1 ≤ ln.val →
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 st sums1 ln =
          AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1 st sums1 ln := by
      intro steps
      induction steps with
      | zero =>
        intro st ln hln_le hln _
        have hge : ¬ ln < 24#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
          AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
        rw [loop, loop]
        simp only [AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body,
          AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body,
          hge, ↓reduceIte, Aeneas.Std.bind_ok]
      | succ steps ih =>
        intro st ln hln_le hln hge1
        have hln24 : ln.val < 24 := by omega
        have hlt : ln < 24#usize := hln24
        have hsub : (Std.Usize.wrapping_sub ln 1#usize).val = ln.val - 1 := usize_sub_val ln 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have hln1 : (Std.Usize.wrapping_add ln 1#usize).val = ln.val + 1 := usize_add_val ln 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        obtain ⟨sh8, hsh8, gsh8⟩ := arr_idx_ok AspisV2.aspis_statement.poseidon24.INTERNAL_SHIFTS_24
          (Std.Usize.wrapping_sub ln 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have hsh_le : sh8.val ≤ 22 := hshifts_le _ sh8 (by omega) gsh8
        obtain ⟨ql, hql, _⟩ := arr_idx_ok st ln hln24
        obtain ⟨s0, hs0, gs0⟩ := arr_idx_ok sums1 0#usize (by decide); obtain ⟨a0, ha0, _⟩ := arr_idx_ok ql 0#usize (by decide)
        obtain ⟨s1, hs1, gs1⟩ := arr_idx_ok sums1 1#usize (by decide); obtain ⟨a1, ha1, _⟩ := arr_idx_ok ql 1#usize (by decide)
        obtain ⟨s2, hs2, gs2⟩ := arr_idx_ok sums1 2#usize (by decide); obtain ⟨a2, ha2, _⟩ := arr_idx_ok ql 2#usize (by decide)
        obtain ⟨s3, hs3, gs3⟩ := arr_idx_ok sums1 3#usize (by decide); obtain ⟨a3, ha3, _⟩ := arr_idx_ok ql 3#usize (by decide)
        obtain ⟨s4, hs4, gs4⟩ := arr_idx_ok sums1 4#usize (by decide); obtain ⟨a4, ha4, _⟩ := arr_idx_ok ql 4#usize (by decide)
        simp only [UScalar.ofNatCore_val_eq] at gs0 gs1 gs2 gs3 gs4
        have bs0 := (hsums1_bd 0 (by decide) s0 gs0).1
        have bs1 := (hsums1_bd 1 (by decide) s1 gs1).1
        have bs2 := (hsums1_bd 2 (by decide) s2 gs2).1
        have bs3 := (hsums1_bd 3 (by decide) s3 gs3).1
        have bs4 := (hsums1_bd 4 (by decide) s4 gs4).1
        have hsh_bound : ∀ (sj : Std.U64) (aj : Std.U32), sj.val ≤ 24 * 4294967295 →
            (Std.U64.wrapping_add sj (Std.U64.wrapping_shl (UScalar.cast .U64 aj) (core.convert.num.FromU32U8.from sh8))).val < 2147483647 * 2147483648 := by
          intro sj aj hsj
          have haj := cast_u32_u64_le aj
          have hshv : (core.convert.num.FromU32U8.from sh8).val = sh8.val := by
            simp only [core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth]
            have hsh_b : sh8.bv.toNat < 256 := sh8.hBounds
            exact Nat.mod_eq_of_lt (by change sh8.bv.toNat < 4294967296; omega)
          have hshl : (Std.U64.wrapping_shl (UScalar.cast .U64 aj) (core.convert.num.FromU32U8.from sh8)).val ≤ 4294967295 * 4194304 := by
            change ((UScalar.cast .U64 aj).bv <<< ((core.convert.num.FromU32U8.from sh8).val % 64)).toNat ≤ _
            rw [BitVec.toNat_shiftLeft, hshv, show sh8.val % 64 = sh8.val from Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq]
            have hpow : 2 ^ sh8.val ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) hsh_le
            have hmul : (UScalar.cast .U64 aj).val * 2 ^ sh8.val ≤ 4294967295 * 4194304 :=
              le_trans (Nat.mul_le_mul haj hpow) (by decide)
            exact le_trans (Nat.mod_le _ _) hmul
          rw [u64_add_val_of_lt] <;> omega
        have hbody_eq : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body sums1 st ln =
            AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body sums1 st ln := by
          unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
            AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
          rw [hshifts_eq]
          simp only [hlt, ↓reduceIte, hsh8, hql, hs0, ha0, hs1, ha1, hs2, ha2, hs3, ha3, hs4, ha4,
            Aeneas.Std.lift, Aeneas.Std.bind_ok]
          rw [red1_eq_of_lt _ (hsh_bound s0 a0 bs0),
              red1_eq_of_lt _ (hsh_bound s1 a1 bs1),
              red1_eq_of_lt _ (hsh_bound s2 a2 bs2),
              red1_eq_of_lt _ (hsh_bound s3 a3 bs3),
              red1_eq_of_lt _ (hsh_bound s4 a4 bs4)]
        have hbody_ok : ∃ st', AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body sums1 st ln =
            Result.ok (ControlFlow.cont (st', Std.Usize.wrapping_add ln 1#usize)) := by
          rw [← hbody_eq]
          unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
          rw [hshifts_eq]
          simp only [hlt, ↓reduceIte, hsh8, hql, hs0, ha0, hs1, ha1, hs2, ha2, hs3, ha3, hs4, ha4,
            Aeneas.Std.lift, Aeneas.Std.bind_ok]
          obtain ⟨r0, hr0, _, _⟩ := red1_pin9_ok _; rw [hr0]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨r1, hr1, _, _⟩ := red1_pin9_ok _; rw [hr1]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨r2, hr2, _, _⟩ := red1_pin9_ok _; rw [hr2]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨r3, hr3, _, _⟩ := red1_pin9_ok _; rw [hr3]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨r4, hr4, _, _⟩ := red1_pin9_ok _; rw [hr4]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨st', hst', _, _⟩ := arr_update_ok st ln _ hln24
          rw [hst']; simp only [Aeneas.Std.bind_ok]; exact ⟨st', rfl⟩
        obtain ⟨st', hst'⟩ := hbody_ok
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
          AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
        rw [loop, loop]; dsimp only
        rw [hbody_eq, hst', Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
        exact ih st' (Std.Usize.wrapping_add ln 1#usize) (by omega) (by omega) (by omega)
    exact hrec (24 - lane.val) st lane h24 rfl h1
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f
  dsimp only
  rw [hloop0_eq, p_u64_eq, hsums1, hq0]
  obtain ⟨s0, hs0, gs0⟩ := arr_idx_ok sums1 0#usize (by decide); obtain ⟨a0, ha0, ga0⟩ := arr_idx_ok q0 0#usize (by decide)
  obtain ⟨s1, hs1, gs1⟩ := arr_idx_ok sums1 1#usize (by decide); obtain ⟨a1, ha1, ga1⟩ := arr_idx_ok q0 1#usize (by decide)
  obtain ⟨s2, hs2, gs2⟩ := arr_idx_ok sums1 2#usize (by decide); obtain ⟨a2, ha2, ga2⟩ := arr_idx_ok q0 2#usize (by decide)
  obtain ⟨s3, hs3, gs3⟩ := arr_idx_ok sums1 3#usize (by decide); obtain ⟨a3, ha3, ga3⟩ := arr_idx_ok q0 3#usize (by decide)
  obtain ⟨s4, hs4, gs4⟩ := arr_idx_ok sums1 4#usize (by decide); obtain ⟨a4, ha4, ga4⟩ := arr_idx_ok q0 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at gs0 gs1 gs2 gs3 gs4 ga0 ga1 ga2 ga3 ga4
  have hlane0_sub : ∀ (sj : Std.U64) (aj : Std.U32),
      sj.val ≤ 24 * 4294967295 → aj.val ≤ sj.val → aj.val < 2147483647 →
      (Std.U64.wrapping_sub (Std.U64.wrapping_add sj (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64))
        (Std.U64.wrapping_mul 2#u64 (UScalar.cast .U64 aj))).val < 2147483647 * 2147483648 := by
    intro sj aj hsj1 hsj2 haj
    have h2p : (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64).val = 2 * 2147483647 := by
      rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
    have hadd : (Std.U64.wrapping_add sj (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = sj.val + 2 * 2147483647 := by
      rw [u64_add_val_of_lt, h2p]; rw [h2p]; omega
    have h2a : (Std.U64.wrapping_mul 2#u64 (UScalar.cast .U64 aj)).val = 2 * aj.val := by
      rw [u64_mul_val_of_lt, U32.cast_U64_val_eq]; rfl
      rw [U32.cast_U64_val_eq]; change 2 * aj.val < 18446744073709551616; omega
    rw [u64_sub_val_of_le, hadd, h2a] <;> omega
  have b0 := hsums1_bd 0 (by decide) s0 gs0; have c0 := hlane0 q0 gq0 0 (by decide); rw [ga0] at b0 c0; simp only [Option.getD_some] at b0 c0
  have b1 := hsums1_bd 1 (by decide) s1 gs1; have c1 := hlane0 q0 gq0 1 (by decide); rw [ga1] at b1 c1; simp only [Option.getD_some] at b1 c1
  have b2 := hsums1_bd 2 (by decide) s2 gs2; have c2 := hlane0 q0 gq0 2 (by decide); rw [ga2] at b2 c2; simp only [Option.getD_some] at b2 c2
  have b3 := hsums1_bd 3 (by decide) s3 gs3; have c3 := hlane0 q0 gq0 3 (by decide); rw [ga3] at b3 c3; simp only [Option.getD_some] at b3 c3
  have b4 := hsums1_bd 4 (by decide) s4 gs4; have c4 := hlane0 q0 gq0 4 (by decide); rw [ga4] at b4 c4; simp only [Option.getD_some] at b4 c4
  simp only [hs0, ha0, hs1, ha1, hs2, ha2, hs3, ha3, hs4, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rw [red1_eq_of_lt _ (hlane0_sub s0 a0 b0.1 b0.2 c0),
      red1_eq_of_lt _ (hlane0_sub s1 a1 b1.1 b1.2 c1),
      red1_eq_of_lt _ (hlane0_sub s2 a2 b2.1 b2.2 c2),
      red1_eq_of_lt _ (hlane0_sub s3 a3 b3.1 b3.2 c3),
      red1_eq_of_lt _ (hlane0_sub s4 a4 b4.1 b4.2 c4)]
  obtain ⟨r0, hr0, _, _⟩ := red1_pin9_ok _; rw [← red1_eq_of_lt _ (hlane0_sub s0 a0 b0.1 b0.2 c0), hr0]
  obtain ⟨r1, hr1, _, _⟩ := red1_pin9_ok _; rw [← red1_eq_of_lt _ (hlane0_sub s1 a1 b1.1 b1.2 c1), hr1]
  obtain ⟨r2, hr2, _, _⟩ := red1_pin9_ok _; rw [← red1_eq_of_lt _ (hlane0_sub s2 a2 b2.1 b2.2 c2), hr2]
  obtain ⟨r3, hr3, _, _⟩ := red1_pin9_ok _; rw [← red1_eq_of_lt _ (hlane0_sub s3 a3 b3.1 b3.2 c3), hr3]
  obtain ⟨r4, hr4, _, _⟩ := red1_pin9_ok _; rw [← red1_eq_of_lt _ (hlane0_sub s4 a4 b4.1 b4.2 c4), hr4]
  simp only [Aeneas.Std.bind_ok]
  obtain ⟨u1, hu1, _, _⟩ := arr_update_ok (Array.repeat 5#usize 0#u32) 0#usize r0 (by decide)
  obtain ⟨u2, hu2, _, _⟩ := arr_update_ok u1 1#usize r1 (by decide)
  obtain ⟨u3, hu3, _, _⟩ := arr_update_ok u2 2#usize r2 (by decide)
  obtain ⟨u4, hu4, _, _⟩ := arr_update_ok u3 3#usize r3 (by decide)
  obtain ⟨u5, hu5, _, _⟩ := arr_update_ok u4 4#usize r4 (by decide)
  obtain ⟨st1, hst1, _, _⟩ := arr_update_ok state 0#usize u5 (by decide)
  simp only [hu1, hu2, hu3, hu4, hu5, hst1, Aeneas.Std.bind_ok]
  exact hloop1_eq st1 1#usize (by decide) (by decide)

theorem eq_pin9_external_linear_lazy_24_f :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f := by
  funext state
  have h00_eq : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0 := by
    have hb : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0.body := rfl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0_loop0
    rw [hb]
  have h0_eq : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0 := by
    have hb : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body := by
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0.body
      rw [h00_eq]
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop0
    rw [hb]
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f
  dsimp only
  rw [h0_eq]
  obtain ⟨raw1, sums1, hrun, hraw, hsums⟩ := external_linear_lazy_24_f_loop0_bound state
  rw [hrun]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
  exact external_linear_lazy_24_f_loop1_eq_of_bound raw1 sums1 hraw hsums state 0#usize

#print axioms ext_col_vals_f_loop0_bound
#print axioms ext_col_vals_f_loop1_eq_of_bound
#print axioms external_linear_lazy_24_f_loop0_bound
#print axioms external_linear_lazy_24_f_loop1_eq_of_bound
#print axioms eq_pin9_external_linear_lazy_24_f
#print axioms internal_linear_lazy_24_f_eq_of_lane0_lt

end V2.NKRefine.Pin9VerifierLoops
