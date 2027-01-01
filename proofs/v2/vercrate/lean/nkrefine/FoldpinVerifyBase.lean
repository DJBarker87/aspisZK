import nkrefine.FoldpinVerifyRows

/-!
# V2-FOLDPIN Verifier Base/Projection Helper Equalities (`FoldpinVerifyBase`)

Proves canonical-input equalities (between `AspisV2Pin8` with FOLDPIN A+B+C and
V2-PIN-7 `AspisV2`) and canonical-output preservation for:
- `canonical_scan_f5_words_ok`;
- `batch_parts_and_horner_g_commuted`;
- `projected_f5_ok_canon`;
- `c1c2_to_lane_openings_canon`, `ext_col_vals_f`, `joint_base_g`.
-/

namespace V2.NKRefine.FoldpinVerifyBase

open Aeneas Aeneas.Std
open V2.NKRefine.Pin9VerifierArith
open V2.NKRefine.FoldpinLaneVals
open V2.NKRefine.Pin9VerifierLoops
open V2.NKRefine.Pin9VerifierScan
open V2.NKRefine.FoldpinWeights
open V2.NKRefine.FoldpinStatement
open V2.NKRefine.VerifierLeaf
open V2.NKRefine.FoldpinVerifyCanon hiding Q D M31 Prep QCP
open V2.NKRefine.FoldpinVerifyRows

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

theorem bind_ok_step {α β : Type _} {x : Result α} {a : α} {f : α → Result β} {y : Result β}
    (hx : x = Result.ok a) (hf : f a = y) : Aeneas.Std.bind x f = y := by
  rw [hx, Aeneas.Std.bind_ok, hf]

theorem bind_tc_ok_step {α β : Type _} {x : Result α} {a : α} {f : α → Result β} {y : Result β}
    (hx : x = Result.ok a) (hf : f a = y) : (x >>= f) = y := by
  rw [hx, Aeneas.Std.bind_tc_ok, hf]

private theorem result_bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (hxy : (x >>= f) = Result.ok y) : ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
  cases hx : x with
  | vis _ _ => rw [hx, Aeneas.Std.bind_tc_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [hx, Aeneas.Std.bind_tc_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
  | ret a => rw [hx, Aeneas.Std.bind_tc_ok] at hxy; exact ⟨a, rfl, hxy⟩

private theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  have h := System.Platform.numBits_eq; rcases h with h | h <;> omega

private theorem usize_max_ge : 4294967295 ≤ UScalar.max .Usize := by
  rw [UScalar.max_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  omega

private theorem usize_add_val (a b : Usize) (h : a.val + b.val < 4294967296) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_mul_val (a b : Usize) (h : a.val * b.val < 4294967296) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  exact Nat.mod_eq_of_lt (by omega)

private theorem range_next_lt (st en : Usize) (hlt : st.val < en.val) (hen : en.val ≤ 64) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := en } =
      Result.ok (some st, { start := Std.Usize.wrapping_add st 1#usize, «end» := en }) := by
  have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 :=
    usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have hfwd : st.val + (1#usize).val ≤ UScalar.max .Usize :=
    le_trans (by simp only [UScalar.ofNatCore_val_eq]; omega) usize_max_ge
  have hlt_eq : core.cmp.impls.PartialOrdUsize.lt st en = true := by
    simp [core.cmp.impls.PartialOrdUsize.lt, hlt]
  have hcl_eq : core.clone.impls.CloneUsize.clone st = st := rfl
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.PartialOrdUsize, core.clone.CloneUsize,
    hlt_eq, hcl_eq, ↓reduceIte, hfwd, ↓reduceDIte, Aeneas.Std.bind_ok, Result.ok.injEq,
    Prod.mk.injEq, true_and]
  congr 1; apply UScalar.val_eq_imp; rw [hst1]; simp [UScalar.ofNatCore_val_eq]

private theorem range_next_ge (st en : Usize) (hge : en.val ≤ st.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := en } =
      Result.ok (none, { start := st, «end» := en }) := by
  have hlt_eq : core.cmp.impls.PartialOrdUsize.lt st en = false := by
    simp [core.cmp.impls.PartialOrdUsize.lt]; omega
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
    hlt_eq, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok]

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

private theorem arr_idx_mut_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = Result.ok (x, back) ∧
      a.val[i.val]? = some x ∧
      ∀ v, (back v).val[i.val]? = some v ∧ ∀ j, j ≠ i.val → (back v).val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨a.val[i.val], a.set i, ?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · simp [Array.index_mut_usize, Array.index_usize, List.getElem?_eq_getElem hlt, Aeneas.Std.bind_tc_ok]
  · exact List.getElem?_eq_getElem hlt
  · simp [Array.set, List.getElem?_set_self hlt]
  · intro j hne; simp [Array.set, List.getElem?_set_ne (Ne.symm hne)]

/-! ## Section 1: `canonical_scan_f5` word canonicality -/

theorem canonical_scan_f5_words_ok (proof : Slice Std.U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof =
      Result.ok (core.result.Result.Ok ())) :
    (∀ i0 i1 s0,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OOD = Result.ok i0 →
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_FOLDED_ROOT = Result.ok i1 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i0, «end» := i1 } = Result.ok s0 →
      WordsCanon s0) ∧
    (∀ i2 i3 s1,
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_ROUND1 = Result.ok i2 →
      AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok i3 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) proof
        { start := i2, «end» := i3 } = Result.ok s1 →
      WordsCanon s1) := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 at hscan
  rcases result_bind_ok_inv hscan with ⟨i0, hi0, hscan⟩
  rcases result_bind_ok_inv hscan with ⟨i1, hi1, hscan⟩
  rcases result_bind_ok_inv hscan with ⟨s0, hs0, hscan⟩
  rcases result_bind_ok_inv hscan with ⟨b0, hb0, hscan⟩
  split_ifs at hscan with hb0t
  · subst hb0t
    rcases result_bind_ok_inv hscan with ⟨i2, hi2, hscan⟩
    rcases result_bind_ok_inv hscan with ⟨i3, hi3, hscan⟩
    rcases result_bind_ok_inv hscan with ⟨s1, hs1, hscan⟩
    rcases result_bind_ok_inv hscan with ⟨b1, hb1, hscan⟩
    split_ifs at hscan with hb1t
    · subst hb1t
      refine ⟨fun a b s ha hb hs => ?_, fun a b s ha hb hs => ?_⟩
      · rw [hi0, Result.ok.injEq] at ha; subst ha
        rw [hi1, Result.ok.injEq] at hb; subst hb
        rw [hs0, Result.ok.injEq] at hs; subst hs
        exact scan_words_canonical_ok s0 hb0
      · rw [hi2, Result.ok.injEq] at ha; subst ha
        rw [hi3, Result.ok.injEq] at hb; subst hb
        rw [hs1, Result.ok.injEq] at hs; subst hs
        exact scan_words_canonical_ok s1 hb1
    · simp only [Result.ok.injEq] at hscan; cases hscan
  · simp only [Result.ok.injEq] at hscan; cases hscan

private abbrev DD9 := AspisV2Pin8.aspis_core.field.quintic.DenseDot
private abbrev Prep9 := AspisV2Pin8.aspis_core.field.quintic.Prepared

private def ResultErrMatch {α β : Type} (r1 : Result α) (r2 : Result β) : Prop :=
  (∃ e k1 k2, r1 = Result.vis e k1 ∧ r2 = Result.vis e k2) ∨ (r1 = Result.div ∧ r2 = Result.div)

/-! ## Section 2: `batch_parts_and_horner_g_commuted` -/

private theorem batch_parts_loop0_eq_canon (values : Slice Q) (ood_bytes : Slice U8)
    (p_kappa9 : Prep9) (p_kappa5 : Prep)
    (hv : AllP CanonF values.val) (hood : WordsCanon ood_bytes)
    (hp : V2.NKRefine.CrateFieldBridge.PreparedRel p_kappa9 p_kappa5) :
    ∀ (steps : ℕ) (h : Array Q 30#usize) (j : Usize),
      j.val ≤ 30 → 30 - j.val = steps → CanonArrF h →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa9 h j =
        AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa5 h j ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa5 h j =
        Result.ok res → CanonArrF res) := by
  have hcols_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS = AspisV2.aspis_r1_cost_probe.f5w24_format.COLS := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS AspisV2.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  have hcols_val : AspisV2.aspis_r1_cost_probe.f5w24_format.COLS.val = 30 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  have hunfold_p : ∀ h j,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa9 h j =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body values ood_bytes p_kappa9 h j >>= fun r =>
        match r with
        | ControlFlow.cont (h', j') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa9 h' j'
        | ControlFlow.done x => Result.ok x) := by
    intro h j
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ h j,
      AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa5 h j =
      (AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body values ood_bytes p_kappa5 h j >>= fun r =>
        match r with
        | ControlFlow.cont (h', j') =>
          AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0 values ood_bytes p_kappa5 h' j'
        | ControlFlow.done x => Result.ok x) := by
    intro h j
    conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro h j hle hst hh
    have hge : ¬ j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS :=
      Nat.not_lt.mpr (by rw [hcols_val]; omega)
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
    rw [hcols_eq]; simp only [hge, ↓reduceIte, Aeneas.Std.bind_tc_ok]
    exact ⟨trivial, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; exact hh⟩
  | succ steps ih =>
    intro h j hle hst hh
    have hlt : j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS := by
      change j.val < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS.val; rw [hcols_val]; omega
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop0.body
    rw [hcols_eq, eq_aspis_r1_cost_probe_f5w24_weights_field_f]
    simp only [hlt, ↓reduceIte, bind_assoc_local]
    apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro v hv0
    have cv : CanonF v := field_f_canon_of_words hood _ v hv0
    apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro q hq0
    have cq : CanonF q := field_f_canon_of_words hood _ q hq0
    have hm1 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v q hp cv cq
    rw [hm1.1]; apply bind_eq_and_post; intro v1 hv1
    have cv1 := hm1.2 v1 (by rw [hm1.1]; exact hv1)
    apply bind_eq_and_post; intro q1 hq1
    have cq1 : CanonF q1 := field_f_canon_of_words hood _ q1 hq1
    have hm2 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v1 q1 hp cv1 cq1
    rw [hm2.1]; apply bind_eq_and_post; intro v2 hv2
    have cv2 := hm2.2 v2 (by rw [hm2.1]; exact hv2)
    apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro q2 hq2
    have cq2 : CanonF q2 := slice_index_allP hv _ q2 hq2
    have hm3 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v2 q2 hp cv2 cq2
    rw [hm3.1]; apply bind_eq_and_post; intro v3 hv3
    have cv3 := hm3.2 v3 (by rw [hm3.1]; exact hv3)
    apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro q3 hq3
    have cq3 : CanonF q3 := slice_index_allP hv _ q3 hq3
    have hm4 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v3 q3 hp cv3 cq3
    rw [hm4.1]; apply bind_eq_and_post; intro v4 hv4
    have cv4 := hm4.2 v4 (by rw [hm4.1]; exact hv4)
    apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro q4 hq4
    have cq4 : CanonF q4 := slice_index_allP hv _ q4 hq4
    have hm5 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v4 q4 hp cv4 cq4
    rw [hm5.1]; apply bind_eq_and_post; intro v5 hv5
    have cv5 := hm5.2 v5 (by rw [hm5.1]; exact hv5)
    apply bind_eq_and_post; intro q5 hq5
    have cq5 : CanonF q5 := slice_index_allP hv _ q5 hq5
    have hm6 := Prepared_mul_add_eq_canon_rel p_kappa9 p_kappa5 v5 q5 hp cv5 cq5
    rw [hm6.1]; apply bind_eq_and_post; intro q6 hq6
    have cq6 := hm6.2 q6 (by rw [hm6.1]; exact hq6)
    apply bind_eq_and_post; intro a ha
    have ha_c : CanonArrF a := array_update_allP hh j cq6 a ha
    apply bind_lift_eq_post; intro j1 hj1
    simp only [Aeneas.Std.bind_tc_ok]
    have hj1_v : j1.val = j.val + 1 := by
      rw [hj1]; exact usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    exact ih a j1 (by omega) (by omega) ha_c

private theorem batch_parts_loop1_rel (g : Array D 30#usize) (h : Array Q 30#usize)
    (hg : CanonArrG g) (hh : CanonArrF h) :
    ∀ (steps : ℕ) (n : ℕ) (d9 : DD9) (d5 : DD) (j : Usize),
      j.val ≤ 30 → 30 - j.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
      ∃ d9' d5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 g h d9 j = Result.ok d9' ∧
        AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1 g h d5 j = Result.ok d5' ∧
        DenseDotRel (n + steps) d9' d5' := by
  have hcols_val : AspisV2.aspis_r1_cost_probe.f5w24_format.COLS.val = 30 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  have hcols_val8 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS.val = 30 := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  intro steps; induction steps with
  | zero =>
    intro n d9 d5 j hle hst _ hrel
    have hge8 : ¬ j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS :=
      Nat.not_lt.mpr (by rw [hcols_val8]; omega)
    have hge : ¬ j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS :=
      Nat.not_lt.mpr (by rw [hcols_val]; omega)
    refine ⟨d9, d5, ?_, ?_, by simpa using hrel⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body, hge8, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n d9 d5 j hle hst hn hrel
    have hlt8 : j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS := by
      change j.val < _; rw [hcols_val8]; omega
    have hlt : j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS := by
      change j.val < _; rw [hcols_val]; omega
    obtain ⟨dj, hdj, _⟩ := arr_idx_ok g j (by change j.val < 30; omega)
    obtain ⟨qj, hqj, _⟩ := arr_idx_ok h j (by change j.val < 30; omega)
    have cdj : CanonG dj := array_index_allP hg j dj hdj
    have cqj : CanonF qj := array_index_allP hh j qj hqj
    obtain ⟨d9m, d5m, hp9, hp5, hrelm⟩ := DenseDot_push_rel (by omega) hrel cdj.1 cqj
    have hj1_v : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨d9', d5', hr9, hr5, hrel'⟩ := ih (n + 1) d9m d5m (Std.Usize.wrapping_add j 1#usize)
      (by omega) (by omega) (by omega) hrelm
    refine ⟨d9', d5', ?_, ?_, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact hrel'⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1; rw [loop]; arg 1; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body
      simp only [hlt8, ↓reduceIte, hdj, hqj, hp9, Aeneas.Std.lift, Aeneas.Std.bind_ok]; exact hr9
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1; rw [loop]; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop1.body
      simp only [hlt, ↓reduceIte, hdj, hqj, hp5, Aeneas.Std.lift, Aeneas.Std.bind_ok]; exact hr5

private theorem batch_parts_loop2_rel (g : Array D 30#usize) (h : Array Q 30#usize)
    (hg : CanonArrG g) (hh : CanonArrF h) :
    ∀ (steps : ℕ) (n : ℕ) (d9 : DD9) (d5 : DD) (j : Usize),
      j.val ≤ 30 → 30 - j.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
      ∃ d9' d5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 g h d9 j = Result.ok d9' ∧
        AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2 g h d5 j = Result.ok d5' ∧
        DenseDotRel (n + steps) d9' d5' := by
  have hcols_val : AspisV2.aspis_r1_cost_probe.f5w24_format.COLS.val = 30 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  have hcols_val8 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS.val = 30 := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS; rfl
  intro steps; induction steps with
  | zero =>
    intro n d9 d5 j hle hst _ hrel
    have hge8 : ¬ j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS :=
      Nat.not_lt.mpr (by rw [hcols_val8]; omega)
    have hge : ¬ j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS :=
      Nat.not_lt.mpr (by rw [hcols_val]; omega)
    refine ⟨d9, d5, ?_, ?_, by simpa using hrel⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body, hge8, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n d9 d5 j hle hst hn hrel
    have hlt8 : j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.COLS := by
      change j.val < _; rw [hcols_val8]; omega
    have hlt : j < AspisV2.aspis_r1_cost_probe.f5w24_format.COLS := by
      change j.val < _; rw [hcols_val]; omega
    obtain ⟨dj, hdj, _⟩ := arr_idx_ok g j (by change j.val < 30; omega)
    obtain ⟨qj, hqj, _⟩ := arr_idx_ok h j (by change j.val < 30; omega)
    have cdj : CanonG dj := array_index_allP hg j dj hdj
    have cqj : CanonF qj := array_index_allP hh j qj hqj
    obtain ⟨d9m, d5m, hp9, hp5, hrelm⟩ := DenseDot_push_rel (by omega) hrel cdj.2 cqj
    have hj1_v : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨d9', d5', hr9, hr5, hrel'⟩ := ih (n + 1) d9m d5m (Std.Usize.wrapping_add j 1#usize)
      (by omega) (by omega) (by omega) hrelm
    refine ⟨d9', d5', ?_, ?_, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact hrel'⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2; rw [loop]; arg 1; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body
      simp only [hlt8, ↓reduceIte, hdj, hqj, hp9, Aeneas.Std.lift, Aeneas.Std.bind_ok]; exact hr9
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2; rw [loop]; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted_loop2.body
      simp only [hlt, ↓reduceIte, hdj, hqj, hp5, Aeneas.Std.lift, Aeneas.Std.bind_ok]; exact hr5

theorem batch_parts_and_horner_g_commuted_eq_canon
    (g : Array D 30#usize) (values : Slice Q) (ood_bytes : Slice U8) (inactive : D) (kappa : Q)
    (hg : CanonArrG g) (hv : AllP CanonF values.val) (hood : WordsCanon ood_bytes)
    (hin : CanonG inactive) (hkap : CanonF kappa) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted g values ood_bytes inactive kappa =
      AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted g values ood_bytes inactive kappa ∧
    (∀ d, AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted g values ood_bytes inactive kappa =
      Result.ok d → CanonG d) := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted
    AspisV2.aspis_r1_cost_probe.f5w24_verify.batch_parts_and_horner_g_commuted
  rw [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_decic_Decic_new]
  obtain ⟨p_kappa9, p_kappa5, hpk9, hpk5, hpk_rel⟩ := Prepared_new_rel_canon kappa hkap
  rw [hpk9, hpk5]; simp only [Aeneas.Std.bind_ok]
  have hh0 : CanonArrF (Array.repeat 30#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) :=
    array_repeat_allP 30#usize Quintic_ZERO_canon
  have hl0 := batch_parts_loop0_eq_canon values ood_bytes p_kappa9 p_kappa5 hv hood hpk_rel 30 _ 0#usize (by decide) (by decide) hh0
  rw [hl0.1]
  apply bind_eq_and_post; intro h1 hh1_ok
  have hh1_c : CanonArrF h1 := hl0.2 h1 hh1_ok
  obtain ⟨dd9, dd5, hdd9, hdd5, hrel0⟩ := DenseDot_new_rel
  obtain ⟨d9_1, d5_1, hl1_9, hl1_5, hrel1⟩ := batch_parts_loop1_rel g h1 hg hh1_c 29 0 dd9 dd5 1#usize (by decide) (by decide) (by decide) hrel0
  obtain ⟨q_lo, hqf9, hqf5, cq_lo⟩ := DenseDot_finish_eq hrel1
  obtain ⟨q1, hq1, _⟩ := arr_idx_ok h1 0#usize (by decide)
  have cq1 : CanonF q1 := array_index_allP hh1_c 0#usize q1 hq1
  obtain ⟨lo, hlo, clo⟩ := Quintic_add_canon q_lo q1 cq_lo cq1
  have hlo9 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add q_lo q1 = Result.ok lo :=
    (Quintic_add_eq_canon q_lo q1 cq_lo cq1).1.trans hlo
  obtain ⟨d9_2, d5_2, hl2_9, hl2_5, hrel2⟩ := batch_parts_loop2_rel g h1 hg hh1_c 29 0 dd9 dd5 1#usize (by decide) (by decide) (by decide) hrel0
  obtain ⟨hi, hhi9, hhi5, chi⟩ := DenseDot_finish_eq hrel2
  simp only [hdd9, hdd5, hl1_9, hl1_5, hqf9, hqf5, hq1, hlo9, hlo, hl2_9, hl2_5, hhi9, hhi5, Aeneas.Std.bind_ok]
  unfold AspisV2.aspis_core.field.decic.Decic.new
  simp only [Aeneas.Std.bind_ok]
  have hm := Decic_mul_f_add_eq_canon { lo := lo, hi := hi } kappa inactive ⟨clo, chi⟩ hkap hin
  exact ⟨hm.1, fun d hd => hm.2 d (by rw [hm.1]; exact hd)⟩

/-! ## Section 3: `projected_f5` canonical output -/

private theorem projected_f5_loop_pin8_canon (w : Array Q 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize)
      (circle : Array (Array Q 21#usize) 4#usize) (line : alloc.vec.Vec (Array Q 2#usize)),
      iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 21 → iter.«end».val - iter.start.val = steps →
      CircleCanon circle → AllP CanonArrF line.val →
      ∀ c1 l1, AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop iter w geo circle line = Result.ok (c1, l1) →
        CircleCanon c1 ∧ AllP CanonArrF l1.val := by
  intro steps; induction steps with
  | zero =>
    intro iter circle line hle hen hst hc hl c1 l1 hrun
    have hdone : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop iter w geo circle line = Result.ok (circle, line) := by
      conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop; rw [loop]
      apply bind_ok_step (a := ControlFlow.done (circle, line))
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    rw [hdone, Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl⟩; exact ⟨hc, hl⟩
  | succ steps ih =>
    intro iter circle line hle hen hst hc hl c1 l1 hrun
    conv at hrun => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop; rw [loop]
    dsimp only at hrun
    rcases result_bind_ok_inv hrun with ⟨cf, hcf, hrun_next⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body at hcf
    rw [range_next_lt iter.start iter.«end» (by omega) (by omega)] at hcf
    simp only [Aeneas.Std.bind_ok] at hcf
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨r, hr, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    have cr : CanonF r := Quintic_mul_m31_pin8_ok_canon _ _ r hr
    have hupd_c : ∀ (ci : Array (Array Q 21#usize) 4#usize) (row_idx : Usize) (hri : row_idx.val < 4)
        (hci : CircleCanon ci) (val : Q) (hval : CanonF val) (ai : Array Q 21#usize) (back : Array Q 21#usize → Array (Array Q 21#usize) 4#usize)
        (ai' : Array Q 21#usize),
        Array.index_mut_usize ci row_idx = Result.ok (ai, back) →
        Array.update ai iter.start val = Result.ok ai' →
        CircleCanon (back ai') := by
      intro ci row_idx hri hci val hval ai back ai' him hu
      obtain ⟨x, bk, hbk, gx, hbk_spec⟩ := arr_idx_mut_ok ci row_idx hri
      rw [hbk, Result.ok.injEq, Prod.mk.injEq] at him; rcases him with ⟨rfl, rfl⟩
      obtain ⟨a', ha', hself, hoth⟩ := arr_update_ok x iter.start val (by change iter.start.val < 21; omega)
      rw [ha', Result.ok.injEq] at hu; subst hu
      intro k hk idx hidx ck q hck hq
      by_cases hkr : k = row_idx.val
      · subst hkr; rw [(hbk_spec a').1] at hck; cases hck
        by_cases hi : idx = iter.start.val
        · subst hi; rw [hself] at hq; cases hq; exact hval
        · rw [hoth idx hi] at hq; exact hci row_idx.val hri idx hidx x q gx hq
      · rw [(hbk_spec a').2 k hkr] at hck; exact hci k hk idx hidx ck q hck hq
    rcases result_bind_ok_inv hcf with ⟨p0, hp0, hcf⟩; rcases p0 with ⟨a1, back0⟩
    rcases result_bind_ok_inv hcf with ⟨a2, ha2, hcf⟩
    have hc1 := hupd_c circle 0#usize (by decide) hc r cr a1 back0 a2 hp0 ha2
    rcases result_bind_ok_inv hcf with ⟨q1, hq1, hcf⟩
    have cq1 : CanonF q1 := Quintic_mul_m31_pin8_ok_canon _ _ q1 hq1
    rcases result_bind_ok_inv hcf with ⟨p1, hp1, hcf⟩; rcases p1 with ⟨a3, back1⟩
    rcases result_bind_ok_inv hcf with ⟨a4, ha4, hcf⟩
    have hc2 := hupd_c (back0 a2) 1#usize (by decide) hc1 q1 cq1 a3 back1 a4 hp1 ha4
    rcases result_bind_ok_inv hcf with ⟨q2, hq2, hcf⟩
    have cq2 : CanonF q2 := Quintic_mul_m31_pin8_ok_canon _ _ q2 hq2
    rcases result_bind_ok_inv hcf with ⟨p2, hp2, hcf⟩; rcases p2 with ⟨a5, back2⟩
    rcases result_bind_ok_inv hcf with ⟨a6, ha6, hcf⟩
    have hc3 := hupd_c (back1 a4) 2#usize (by decide) hc2 q2 cq2 a5 back2 a6 hp2 ha6
    rcases result_bind_ok_inv hcf with ⟨q3, hq3, hcf⟩
    have cq3 : CanonF q3 := Quintic_mul_m31_pin8_ok_canon _ _ q3 hq3
    rcases result_bind_ok_inv hcf with ⟨p3, hp3, hcf⟩; rcases p3 with ⟨a7, back3⟩
    rcases result_bind_ok_inv hcf with ⟨a8, ha8, hcf⟩
    have hc4 := hupd_c (back2 a6) 3#usize (by decide) hc3 q3 cq3 a7 back3 a8 hp3 ha8
    rcases result_bind_ok_inv hcf with ⟨q4, hq4, hcf⟩
    have cq4 : CanonF q4 := Quintic_mul_m31_pin8_ok_canon _ _ q4 hq4
    rcases result_bind_ok_inv hcf with ⟨line1, hline1, hcf⟩
    simp only [Result.ok.injEq] at hcf; subst hcf; dsimp only at hrun_next
    have hl1 : AllP CanonArrF line1.val := by
      simp only [alloc.vec.Vec.push] at hline1
      split at hline1
      · rw [Result.ok.injEq] at hline1; subst hline1
        intro x hx; rw [alloc.vec.Vec.from_val, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hl x hx
        · intro y hy; simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> assumption
      · exact absurd hline1 (Ne.symm Aeneas.Std.ok_not_vis)
    have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
      usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    exact ih _ (back3 a8) line1 (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega) hc4 hl1 c1 l1 hrun_next

theorem projected_f5_ok_canon (w : Array Q 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (hgeo : InversesCanon geo) :
    ∀ pf, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 w geo =
      Result.ok (core.result.Result.Ok pf) →
      CircleCanon pf.circle ∧ AllP CanonArrF pf.line.val := by
  intro pf hpf
  rw [← projected_f5_eq_of_inverses_canon w geo hgeo] at hpf
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 at hpf
  rcases result_bind_ok_inv hpf with ⟨⟨c1, l1⟩, hp, hpf⟩
  have hpf' : Result.ok (core.result.Result.Ok { circle := c1, line := l1 }) =
      Result.ok (core.result.Result.Ok pf) := hpf
  rw [Result.ok.injEq] at hpf'; cases hpf'
  have hq21 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES.val = 21 := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hc0 : CircleCanon (Array.repeat 4#usize (Array.repeat 21#usize AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO)) := by
    intro k hk idx hidx ck q hck hq
    simp only [Array.repeat, Array.from_val, List.getElem?_replicate, UScalar.ofNatCore_val_eq, hk, ↓reduceIte, Option.some.injEq] at hck; subst hck
    simp only [Array.repeat, Array.from_val, List.getElem?_replicate, UScalar.ofNatCore_val_eq, hidx, ↓reduceIte, Option.some.injEq] at hq; subst hq
    rw [eq_aspis_core_field_quintic_Quintic_ZERO]; exact Quintic_ZERO_canon
  have hl0 : AllP CanonArrF (alloc.vec.Vec.with_capacity (Array Q 2#usize) AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES).val := by
    intro x hx; simp [alloc.vec.Vec.with_capacity] at hx
  exact projected_f5_loop_pin8_canon w geo 21 _ _ _ (by simp [hq21]) (by simp [hq21]) (by simp [hq21]) hc0 hl0 c1 l1 hp

/-! ## Section 4: `c1c2_to_lane_openings_canon`, `ext_col_vals_f`, `joint_base_g` -/

private theorem usize_add_ok (a b c : Usize) (hc : a.val + b.val = c.val) (hb : c.val ≤ 4294967295) :
    a + b = Result.ok c := by
  have hle : a.val + b.val ≤ UScalar.max .Usize := le_trans (by omega) usize_max_ge
  have hspec := @UScalar.add_spec .Usize a b hle
  cases h : (a + b) with
  | ret r =>
    rw [h] at hspec
    have hv : r.val = a.val + b.val := by simpa [Aeneas.Std.WP.spec_ok] using hspec
    congr 1; apply UScalar.val_eq_imp; omega
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

private theorem usize_mul_ok (a b c : Usize) (hc : a.val * b.val = c.val) (hb : c.val ≤ 4294967295) :
    a * b = Result.ok c := by
  have hle : a.val * b.val ≤ UScalar.max .Usize := le_trans (by omega) usize_max_ge
  have hspec := @UScalar.mul_spec .Usize a b hle
  cases h : (a * b) with
  | ret r =>
    rw [h] at hspec
    have hv : r.val = a.val * b.val := by simpa [Aeneas.Std.WP.spec_ok] using hspec
    congr 1; apply UScalar.val_eq_imp; omega
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

private theorem opening_bytes_val :
    AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS
    AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
    AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES
  have hm1 := usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide)
  have ha1 := usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)
  have hm2 := usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)
  have hm3 := usize_mul_ok 2#usize 20#usize 40#usize (by decide) (by decide)
  have hm4 := usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have ha2 := usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide)
  have ha3 := usize_add_ok 672#usize 32#usize 704#usize (by decide) (by decide)
  have ha4 := usize_add_ok 704#usize 32#usize 736#usize (by decide) (by decide)
  have ha5 := usize_add_ok 736#usize 160#usize 896#usize (by decide) (by decide)
  have ha6 := usize_add_ok 896#usize 32#usize 928#usize (by decide) (by decide)
  simp only [hm1, ha1, hm2, hm3, hm4, ha2, ha3, ha4, ha5, ha6, Aeneas.Std.bind_ok]

theorem c1c2_to_lane_openings_canon (openings : Slice U8) (hopen : C1C2LeavesCanon openings)
    (STRIDE at_off : Usize) (hstr : STRIDE.val % 4 = 0) (hat : at_off.val % 4 = 0)
    (hbnd : at_off.val + 3 * STRIDE.val + 4 ≤ 672) :
    ∀ ob, AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok ob →
      LaneOpeningsCanon STRIDE ob openings at_off := by
  intro ob hob
  rw [opening_bytes_val, Result.ok.injEq] at hob; subst hob
  intro i1 hi1 chunk q hchunk hq off b0 b1 b2 b3 hoff hb0 hb1 hb2 hb3
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice] at hq
  split_ifs at hq with hle_q
  · rw [Result.ok.injEq] at hq
    have hq_val : q.val = (chunk.val.drop at_off.val).take
        ((Std.Usize.wrapping_add (Std.Usize.wrapping_add at_off (Std.Usize.wrapping_mul 3#usize STRIDE)) 4#usize).val - at_off.val) := by
      rw [← hq, Slice.from_val]; simp [List.slice]
    have h3s : (Std.Usize.wrapping_mul 3#usize STRIDE).val = 3 * STRIDE.val :=
      usize_mul_val 3#usize STRIDE (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have h2s : (Std.Usize.wrapping_mul 2#usize STRIDE).val = 2 * STRIDE.val :=
      usize_mul_val 2#usize STRIDE (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have ha3s : (Std.Usize.wrapping_add at_off (Std.Usize.wrapping_mul 3#usize STRIDE)).val = at_off.val + 3 * STRIDE.val := by
      rw [usize_add_val at_off _ (by rw [h3s]; omega), h3s]
    have hend_v : (Std.Usize.wrapping_add (Std.Usize.wrapping_add at_off (Std.Usize.wrapping_mul 3#usize STRIDE)) 4#usize).val =
        at_off.val + 3 * STRIDE.val + 4 := by
      rw [usize_add_val _ 4#usize (by rw [ha3s]; simp only [UScalar.ofNatCore_val_eq]; omega), ha3s]; rfl
    have hle' : at_off.val ≤ at_off.val + 3 * STRIDE.val + 4 ∧ at_off.val + 3 * STRIDE.val + 4 ≤ chunk.val.length := by
      simp only [Slice.length, hend_v] at hle_q; exact ⟨by omega, hle_q.2⟩
    have hq_len : q.val.length = 3 * STRIDE.val + 4 := by
      rw [hq_val, hend_v, List.length_take, List.length_drop]; omega
    have hoff_val : off.val ≤ 3 * STRIDE.val ∧ off.val % 4 = 0 := by
      rcases hoff with rfl | rfl | rfl | rfl
      · exact ⟨by simp, by simp⟩
      · exact ⟨by omega, hstr⟩
      · rw [h2s]; exact ⟨by omega, by omega⟩
      · rw [h3s]; exact ⟨by omega, by omega⟩
    have ho1 : (Std.Usize.wrapping_add off 1#usize).val = off.val + 1 := usize_add_val off 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have ho2 : (Std.Usize.wrapping_add off 2#usize).val = off.val + 2 := usize_add_val off 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have ho3 : (Std.Usize.wrapping_add off 3#usize).val = off.val + 3 := usize_add_val off 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hsi : ∀ (k : Usize) (b : U8), Slice.index_usize q k = Result.ok b → q.val[k.val]? = some b := by
      intro k b hk; unfold Slice.index_usize at hk
      cases hg : q[k]? with
      | none => rw [hg] at hk; exact absurd hk (Ne.symm Aeneas.Std.ok_not_vis)
      | some x => rw [hg, Result.ok.injEq] at hk; subst hk; rfl
    have hget : ∀ k < 3 * STRIDE.val + 4, q.val[k]? = chunk.val[at_off.val + k]? := by
      intro k hk; rw [hq_val, hend_v, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have c0 : chunk.val[4 * ((at_off.val + off.val) / 4)]? = some b0 := by
      have := hsi _ _ hb0; rw [hget _ (by omega)] at this
      rwa [show 4 * ((at_off.val + off.val) / 4) = at_off.val + off.val by omega]
    have c1 : chunk.val[4 * ((at_off.val + off.val) / 4) + 1]? = some b1 := by
      have := hsi _ _ hb1; rw [ho1, hget _ (by omega)] at this
      rwa [show 4 * ((at_off.val + off.val) / 4) + 1 = at_off.val + (off.val + 1) by omega]
    have c2 : chunk.val[4 * ((at_off.val + off.val) / 4) + 2]? = some b2 := by
      have := hsi _ _ hb2; rw [ho2, hget _ (by omega)] at this
      rwa [show 4 * ((at_off.val + off.val) / 4) + 2 = at_off.val + (off.val + 2) by omega]
    have c3 : chunk.val[4 * ((at_off.val + off.val) / 4) + 3]? = some b3 := by
      have := hsi _ _ hb3; rw [ho3, hget _ (by omega)] at this
      rwa [show 4 * ((at_off.val + off.val) / 4) + 3 = at_off.val + (off.val + 3) by omega]
    exact hopen i1 hi1 chunk hchunk ((at_off.val + off.val) / 4) (by omega) b0 b1 b2 b3 c0 c1 c2 c3
  · exact absurd hq (Ne.symm Aeneas.Std.ok_not_vis)

private theorem ext_col_vals_f_loop0_eq (STRIDE : Usize) (openings : Slice U8) (base_at : Usize)
    (circle : Array (Array Q 21#usize) 4#usize)
    (hopen : C1C2LeavesCanon openings) (hcircle : CircleCanon circle)
    (hstr : STRIDE.val % 4 = 0) (hbat : base_at.val % 4 = 0)
    (hbnd : base_at.val + 16 + 3 * STRIDE.val + 4 ≤ 672) :
    ∀ (steps : ℕ) (c : Array (Array Std.U64 9#usize) 4#usize) (m : Usize),
      m.val ≤ 5 → 5 - m.val = steps →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c m =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c m := by
  intro steps; induction steps with
  | zero =>
    intro c m hle hst
    have hge : ¬ m < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0; rw [loop]
    conv => rhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0; rw [loop]
    simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro c m hle hst
    have hlt : m < 5#usize := by change m.val < 5; omega
    have hunfold_p : ∀ c m,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c m =
        (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body STRIDE openings base_at circle c m >>= fun r =>
          match r with
          | ControlFlow.cont (c', m') => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c' m'
          | ControlFlow.done x => Result.ok x) := by
      intro c' m'; conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0; rw [loop]
      congr 1; funext r; cases r <;> rfl
    have hunfold_o : ∀ c m,
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c m =
        (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body STRIDE openings base_at circle c m >>= fun r =>
          match r with
          | ControlFlow.cont (c', m') => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0 STRIDE openings base_at circle c' m'
          | ControlFlow.done x => Result.ok x) := by
      intro c' m'; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0; rw [loop]
      congr 1; funext r; cases r <;> rfl
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop0.body
    rw [eq_aspis_r1_cost_probe_f5w24_one_tx_ext_col_vals_f_loop0_loop0]
    simp only [hlt, ↓reduceIte, bind_assoc_local, Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
    have h4m : (Std.Usize.wrapping_mul 4#usize m).val = 4 * m.val :=
      usize_mul_val 4#usize m (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hat1 : (Std.Usize.wrapping_add base_at (Std.Usize.wrapping_mul 4#usize m)).val = base_at.val + 4 * m.val := by
      rw [usize_add_val base_at _ (by rw [h4m]; omega), h4m]
    have hlv := (lane_vals_f_eq_of_canon STRIDE openings (Std.Usize.wrapping_add base_at (Std.Usize.wrapping_mul 4#usize m)) circle
      (c1c2_to_lane_openings_canon openings hopen STRIDE _ hstr (by rw [hat1]; omega) (by rw [hat1]; omega)) hcircle).1
    rw [hlv]
    have hm1 : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 :=
      usize_add_val m 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    congr 1; funext v; congr 1; funext c1
    exact ih c1 (Std.Usize.wrapping_add m 1#usize) (by omega) (by omega)

private theorem ext_col_vals_f_loop1_pin8_canon (c : Array (Array Std.U64 9#usize) 4#usize) :
    ∀ (steps : ℕ) (out : Array Q 4#usize) (k : Usize),
      k.val ≤ 4 → 4 - k.val = steps →
      (∀ j < k.val, ∀ q, out.val[j]? = some q → CanonF q) →
      ∀ res, AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1 c out k = Result.ok res →
        CanonArrF res := by
  intro steps; induction steps with
  | zero =>
    intro out k hle hst hprev res hres
    have hge : ¬ k < 4#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    conv at hres => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1; rw [loop]
    simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body,
      hge, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hres
    subst hres; rw [CanonArrF, allP_iff_getElem?]
    intro j q hq; have hj : j < out.val.length := (List.getElem?_eq_some_iff.mp hq).1
    rw [out.property] at hj; exact hprev j (by change j < 4 at hj; omega) q hq
  | succ steps ih =>
    intro out k hle hst hprev res hres
    have hlt : k < 4#usize := by change k.val < 4; omega
    conv at hres => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1; rw [loop]
    dsimp only at hres
    rcases result_bind_ok_inv hres with ⟨cf, hcf, hres_next⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f_loop1.body at hcf
    simp only [hlt, ↓reduceIte] at hcf
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨i4, hi4, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨i10, hi10, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨i16, hi16, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨i22, hi22, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩; rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨i25, hi25, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨a, ha, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨k1, hk1, hcf⟩
    simp only [Result.ok.injEq] at hcf; subst hcf; dsimp only at hres_next
    have hred : ∀ x u, AspisV2Pin8.solmath_fields.quintic.red1 x = Result.ok u → u.val < 2147483647 := by
      intro x u hu; obtain ⟨u', hu', _, cu'⟩ := red1_pin9_ok x; rw [hu', Result.ok.injEq] at hu; subst hu; exact cu'
    have hqc : CanonF (Array.make 5#usize [i4, i10, i16, i22, i25]) := by
      intro l hl
      rcases l with _ | _ | _ | _ | _ | l
      · exact hred _ _ hi4
      · exact hred _ _ hi10
      · exact hred _ _ hi16
      · exact hred _ _ hi22
      · exact hred _ _ hi25
      · omega
    obtain ⟨a', ha', hself, hoth⟩ := arr_update_ok out k (Array.make 5#usize [i4, i10, i16, i22, i25]) hlt
    rw [ha', Result.ok.injEq] at ha; subst ha
    have hk1_v : k1.val = k.val + 1 := by
      simp only [Aeneas.Std.lift, Result.ok.injEq] at hk1; rw [← hk1]
      exact usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ih a' k1 (by omega) (by omega) (fun j hj q hq => ?_) res hres_next
    by_cases hjk : j = k.val
    · subst hjk; rw [hself] at hq; cases hq; exact hqc
    · rw [hoth j hjk] at hq; exact hprev j (by omega) q hq

theorem ext_col_vals_f_eq_canon (STRIDE : Usize) (openings : Slice U8) (base_at : Usize)
    (circle : Array (Array Q 21#usize) 4#usize)
    (hopen : C1C2LeavesCanon openings) (hcircle : CircleCanon circle)
    (hstr : STRIDE.val % 4 = 0) (hbat : base_at.val % 4 = 0)
    (hbnd : base_at.val + 16 + 3 * STRIDE.val + 4 ≤ 672) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f STRIDE openings base_at circle =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f STRIDE openings base_at circle ∧
    (∀ out, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f STRIDE openings base_at circle =
      Result.ok out → CanonArrF out) := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ext_col_vals_f
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  dsimp only
  rw [ext_col_vals_f_loop0_eq STRIDE openings base_at circle hopen hcircle hstr hbat hbnd 5 _ 0#usize (by decide) (by decide)]
  apply bind_eq_and_post; intro c1 hc1
  have hb := ext_col_vals_f_loop0_bound STRIDE openings base_at circle c1 hc1
  have hl1 := ext_col_vals_f_loop1_eq_of_bound c1 hb (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize
  refine ⟨hl1, fun out hout => ?_⟩
  rw [← hl1] at hout
  exact ext_col_vals_f_loop1_pin8_canon c1 4 _ 0#usize (by decide) (by decide) (fun _ hj => by simp at hj) out hout

/-- Pointwise `DenseDotRel` invariant on a 4-lane array of `DenseDot`s. -/
private def Dots4Rel (n : ℕ) (a9 : Array DD9 4#usize) (a5 : Array DD 4#usize) : Prop :=
  ∀ k < 4, ∀ d9 d5, a9.val[k]? = some d9 → a5.val[k]? = some d5 → DenseDotRel n d9 d5

private theorem joint_base_g_loop0_loop0_rel (v : Array Q 4#usize) (gj : D)
    (hv : CanonArrF v) (hgj : CanonG gj) :
    ∀ (steps : ℕ) (n : ℕ) (lo9 hi9 : Array DD9 4#usize) (lo5 hi5 : Array DD 4#usize) (k : Usize),
      k.val ≤ 4 → 4 - k.val = steps → n < 1000000 →
      (∀ m < k.val, ∀ d9 d5, lo9.val[m]? = some d9 → lo5.val[m]? = some d5 → DenseDotRel (n + 1) d9 d5) →
      (∀ m, k.val ≤ m → m < 4 → ∀ d9 d5, lo9.val[m]? = some d9 → lo5.val[m]? = some d5 → DenseDotRel n d9 d5) →
      (∀ m < k.val, ∀ d9 d5, hi9.val[m]? = some d9 → hi5.val[m]? = some d5 → DenseDotRel (n + 1) d9 d5) →
      (∀ m, k.val ≤ m → m < 4 → ∀ d9 d5, hi9.val[m]? = some d9 → hi5.val[m]? = some d5 → DenseDotRel n d9 d5) →
      ∃ lo9' hi9' lo5' hi5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0 lo9 hi9 v gj k = Result.ok (lo9', hi9') ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0 lo5 hi5 v gj k = Result.ok (lo5', hi5') ∧
        Dots4Rel (n + 1) lo9' lo5' ∧ Dots4Rel (n + 1) hi9' hi5' := by
  intro steps; induction steps with
  | zero =>
    intro n lo9 hi9 lo5 hi5 k hle hst _ hlo_lt _ hhi_lt _
    have hge : ¬ k < 4#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨lo9, hi9, lo5, hi5, ?_, ?_, fun m hm => hlo_lt m (by omega), fun m hm => hhi_lt m (by omega)⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n lo9 hi9 lo5 hi5 k hle hst hn hlo_lt hlo_ge hhi_lt hhi_ge
    have hlt : k < 4#usize := by change k.val < 4; omega
    obtain ⟨dl9, bkl9, hdl9, gdl9, bl9_spec⟩ := arr_idx_mut_ok lo9 k hlt
    obtain ⟨dl5, bkl5, hdl5, gdl5, bl5_spec⟩ := arr_idx_mut_ok lo5 k hlt
    obtain ⟨dh9, bkh9, hdh9, gdh9, bh9_spec⟩ := arr_idx_mut_ok hi9 k hlt
    obtain ⟨dh5, bkh5, hdh5, gdh5, bh5_spec⟩ := arr_idx_mut_ok hi5 k hlt
    obtain ⟨qk, hqk, _⟩ := arr_idx_ok v k hlt
    have cqk : CanonF qk := array_index_allP hv k qk hqk
    obtain ⟨dl9', dl5', hpl9, hpl5, hrell⟩ := DenseDot_push_rel hn (hlo_ge k.val (le_refl _) hlt dl9 dl5 gdl9 gdl5) hgj.1 cqk
    obtain ⟨dh9', dh5', hph9, hph5, hrelh⟩ := DenseDot_push_rel hn (hhi_ge k.val (le_refl _) hlt dh9 dh5 gdh9 gdh5) hgj.2 cqk
    have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨lo9', hi9', lo5', hi5', hr9, hr5, hrl, hrh⟩ :=
      ih n (bkl9 dl9') (bkh9 dh9') (bkl5 dl5') (bkh5 dh5') (Std.Usize.wrapping_add k 1#usize)
        (by omega) (by omega) hn
        (fun m hm d9 d5 g9 g5 => by
          by_cases hmk : m = k.val
          · subst hmk; rw [(bl9_spec _).1] at g9; rw [(bl5_spec _).1] at g5; cases g9; cases g5; exact hrell
          · rw [(bl9_spec _).2 m hmk] at g9; rw [(bl5_spec _).2 m hmk] at g5; exact hlo_lt m (by omega) d9 d5 g9 g5)
        (fun m hge' hlt' d9 d5 g9 g5 => by
          have hne : m ≠ k.val := by omega
          rw [(bl9_spec _).2 m hne] at g9; rw [(bl5_spec _).2 m hne] at g5; exact hlo_ge m (by omega) hlt' d9 d5 g9 g5)
        (fun m hm d9 d5 g9 g5 => by
          by_cases hmk : m = k.val
          · subst hmk; rw [(bh9_spec _).1] at g9; rw [(bh5_spec _).1] at g5; cases g9; cases g5; exact hrelh
          · rw [(bh9_spec _).2 m hmk] at g9; rw [(bh5_spec _).2 m hmk] at g5; exact hhi_lt m (by omega) d9 d5 g9 g5)
        (fun m hge' hlt' d9 d5 g9 g5 => by
          have hne : m ≠ k.val := by omega
          rw [(bh9_spec _).2 m hne] at g9; rw [(bh5_spec _).2 m hne] at g5; exact hhi_ge m (by omega) hlt' d9 d5 g9 g5)
    refine ⟨lo9', hi9', lo5', hi5', ?_, ?_, hrl, hrh⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont (bkl9 dl9', bkh9 dh9', Std.Usize.wrapping_add k 1#usize))
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body
        simp only [hlt, ↓reduceIte]
        apply bind_ok_step hdl9; apply bind_ok_step hqk; apply bind_ok_step hpl9
        apply bind_ok_step hdh9; apply bind_ok_step hph9; apply bind_ok_step (a := Std.Usize.wrapping_add k 1#usize) rfl; rfl
      · exact hr9
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont (bkl5 dl5', bkh5 dh5', Std.Usize.wrapping_add k 1#usize))
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0_loop0.body
        simp only [hlt, ↓reduceIte]
        apply bind_ok_step hdl5; apply bind_ok_step hqk; apply bind_ok_step hpl5
        apply bind_ok_step hdh5; apply bind_ok_step hph5; apply bind_ok_step (a := Std.Usize.wrapping_add k 1#usize) rfl; rfl
      · exact hr5

private theorem joint_base_g_loop0_rel (openings : Slice U8) (g : Array D 30#usize)
    (circle : Array (Array Q 21#usize) 4#usize)
    (hopen : C1C2LeavesCanon openings) (hg : CanonArrG g) (hcircle : CircleCanon circle) :
    ∀ (steps : ℕ) (n : ℕ) (lo9 hi9 : Array DD9 4#usize) (lo5 hi5 : Array DD 4#usize) (j : Usize),
      j.val ≤ 27 → 27 - j.val = steps → n + steps < 1000000 →
      Dots4Rel n lo9 lo5 → Dots4Rel n hi9 hi5 →
      (∃ lo9' hi9' lo5' hi5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9 hi9 j = Result.ok (lo9', hi9') ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5 hi5 j = Result.ok (lo5', hi5') ∧
        Dots4Rel (n + steps) lo9' lo5' ∧ Dots4Rel (n + steps) hi9' hi5') ∨
      ResultErrMatch
        (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9 hi9 j)
        (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5 hi5 j) := by
  have hbc_val : AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS.val = 27 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS; rfl
  have hbc_val8 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS.val = 27 := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS; rfl
  intro steps; induction steps with
  | zero =>
    intro n lo9 hi9 lo5 hi5 j hle hst _ hrl hrh
    left
    have hge8 : ¬ j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS := Nat.not_lt.mpr (by rw [hbc_val8]; omega)
    have hge : ¬ j < AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS := Nat.not_lt.mpr (by rw [hbc_val]; omega)
    refine ⟨lo9, hi9, lo5, hi5, ?_, ?_, by simpa using hrl, by simpa using hrh⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body, hge8, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n lo9 hi9 lo5 hi5 j hle hst hn hrl hrh
    have hlt8 : j < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS := by change j.val < _; rw [hbc_val8]; omega
    have hlt : j < AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS := by change j.val < _; rw [hbc_val]; omega
    have h4j : (Std.Usize.wrapping_mul 4#usize j).val = 4 * j.val :=
      usize_mul_val 4#usize j (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hlv := lane_vals_f_eq_of_canon 128#usize openings (Std.Usize.wrapping_mul 4#usize j) circle
      (c1c2_to_lane_openings_canon openings hopen 128#usize _ (by decide) (by rw [h4j]; omega) (by rw [h4j]; simp only [UScalar.ofNatCore_val_eq]; omega)) hcircle
    cases hvo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f 128#usize openings (Std.Usize.wrapping_mul 4#usize j) circle with
    | vis e k =>
      right
      have hvn : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f 128#usize openings (Std.Usize.wrapping_mul 4#usize j) circle = Result.vis e k := hlv.1.trans hvo
      have heq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9 hi9 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
        simp only [hlt8, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hvn, Aeneas.Std.bind_vis]
        congr 1; funext r; exact PEmpty.elim r
      have heqo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5 hi5 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hvo, Aeneas.Std.bind_vis]
        congr 1; funext r; exact PEmpty.elim r
      exact Or.inl ⟨e, _, _, heq, heqo⟩
    | div =>
      right
      have hvn : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f 128#usize openings (Std.Usize.wrapping_mul 4#usize j) circle = Result.div := hlv.1.trans hvo
      have heq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9 hi9 j = Result.div := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
        simp only [hlt8, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hvn, Aeneas.Std.bind_div]
      have heqo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5 hi5 j = Result.div := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hvo, Aeneas.Std.bind_div]
      exact Or.inr ⟨heq, heqo⟩
    | ret v =>
      have hvn : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f 128#usize openings (Std.Usize.wrapping_mul 4#usize j) circle = Result.ok v := hlv.1.trans hvo
      have hv_c : CanonArrF v := by
        rw [CanonArrF, allP_iff_getElem?]; intro idx q hq
        have hidx : idx < v.val.length := (List.getElem?_eq_some_iff.mp hq).1
        rw [v.property] at hidx; exact hlv.2 v hvo idx hidx q hq
      obtain ⟨gj, hgj, _⟩ := arr_idx_ok g j (by change j.val < 30; omega)
      have cgj : CanonG gj := array_index_allP hg j gj hgj
      obtain ⟨lo9m, hi9m, lo5m, hi5m, hll9, hll5, hrlm, hrhm⟩ :=
        joint_base_g_loop0_loop0_rel v gj hv_c cgj 4 n lo9 hi9 lo5 hi5 0#usize (by decide) (by decide) (by omega)
          (fun _ hm => by simp at hm) (fun m _ hm => hrl m hm) (fun _ hm => by simp at hm) (fun m _ hm => hrh m hm)
      have hj1_v : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hstep9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9 hi9 j =
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo9m hi9m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        apply bind_ok_step (a := ControlFlow.cont (lo9m, hi9m, Std.Usize.wrapping_add j 1#usize))
        · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
          simp only [hlt8, ↓reduceIte]
          apply bind_ok_step (a := Std.Usize.wrapping_mul 4#usize j) rfl
          apply bind_ok_step hvn; apply bind_ok_step hgj; apply bind_ok_step hll9
          apply bind_ok_step (a := Std.Usize.wrapping_add j 1#usize) rfl; rfl
        · rfl
      have hstep5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5 hi5 j =
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0 openings g circle lo5m hi5m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0; rw [loop]
        apply bind_ok_step (a := ControlFlow.cont (lo5m, hi5m, Std.Usize.wrapping_add j 1#usize))
        · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop0.body
          simp only [hlt, ↓reduceIte]
          apply bind_ok_step (a := Std.Usize.wrapping_mul 4#usize j) rfl
          apply bind_ok_step hvo; apply bind_ok_step hgj; apply bind_ok_step hll5
          apply bind_ok_step (a := Std.Usize.wrapping_add j 1#usize) rfl; rfl
        · rfl
      rw [hstep9, hstep5]
      rcases ih (n + 1) lo9m hi9m lo5m hi5m (Std.Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega) hrlm hrhm with hok | herr
      · left; rcases hok with ⟨a, b, c, d, h1, h2, h3, h4⟩
        exact ⟨a, b, c, d, h1, h2, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact h3,
          by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact h4⟩
      · right; exact herr

private theorem joint_base_g_loop1_rel (g : Array D 30#usize) (v_d v_h1 v_h2 : Array Q 4#usize)
    (hg : CanonArrG g) (hvd : CanonArrF v_d) (hvh1 : CanonArrF v_h1) (hvh2 : CanonArrF v_h2) :
    ∀ (steps : ℕ) (n : ℕ) (lo9 hi9 : Array DD9 4#usize) (lo5 hi5 : Array DD 4#usize) (k : Usize),
      k.val ≤ 4 → 4 - k.val = steps → n + 3 < 1000000 →
      (∀ m < k.val, ∀ d9 d5, lo9.val[m]? = some d9 → lo5.val[m]? = some d5 → DenseDotRel (n + 3) d9 d5) →
      (∀ m, k.val ≤ m → m < 4 → ∀ d9 d5, lo9.val[m]? = some d9 → lo5.val[m]? = some d5 → DenseDotRel n d9 d5) →
      (∀ m < k.val, ∀ d9 d5, hi9.val[m]? = some d9 → hi5.val[m]? = some d5 → DenseDotRel (n + 3) d9 d5) →
      (∀ m, k.val ≤ m → m < 4 → ∀ d9 d5, hi9.val[m]? = some d9 → hi5.val[m]? = some d5 → DenseDotRel n d9 d5) →
      ∃ lo9' hi9' lo5' hi5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 g lo9 hi9 v_d v_h1 v_h2 k = Result.ok (lo9', hi9') ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 g lo5 hi5 v_d v_h1 v_h2 k = Result.ok (lo5', hi5') ∧
        Dots4Rel (n + 3) lo9' lo5' ∧ Dots4Rel (n + 3) hi9' hi5' := by
  intro steps; induction steps with
  | zero =>
    intro n lo9 hi9 lo5 hi5 k hle hst _ hlo_lt _ hhi_lt _
    have hge : ¬ k < 4#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨lo9, hi9, lo5, hi5, ?_, ?_, fun m hm => hlo_lt m (by omega), fun m hm => hhi_lt m (by omega)⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n lo9 hi9 lo5 hi5 k hle hst hn hlo_lt hlo_ge hhi_lt hhi_ge
    have hlt : k < 4#usize := by change k.val < 4; omega
    obtain ⟨g29, hg29, _⟩ := arr_idx_ok g 29#usize (by decide); have cg29 := array_index_allP hg 29#usize g29 hg29
    obtain ⟨g27, hg27, _⟩ := arr_idx_ok g 27#usize (by decide); have cg27 := array_index_allP hg 27#usize g27 hg27
    obtain ⟨g28, hg28, _⟩ := arr_idx_ok g 28#usize (by decide); have cg28 := array_index_allP hg 28#usize g28 hg28
    obtain ⟨q0, hq0, _⟩ := arr_idx_ok v_d k hlt; have cq0 := array_index_allP hvd k q0 hq0
    obtain ⟨q1, hq1, _⟩ := arr_idx_ok v_h1 k hlt; have cq1 := array_index_allP hvh1 k q1 hq1
    obtain ⟨q2, hq2, _⟩ := arr_idx_ok v_h2 k hlt; have cq2 := array_index_allP hvh2 k q2 hq2
    obtain ⟨dl9, bkl9_0, hdl9_0, gdl9, bl9_0⟩ := arr_idx_mut_ok lo9 k hlt
    obtain ⟨dl5, bkl5_0, hdl5_0, gdl5, bl5_0⟩ := arr_idx_mut_ok lo5 k hlt
    obtain ⟨dh9, bkh9_0, hdh9_0, gdh9, bh9_0⟩ := arr_idx_mut_ok hi9 k hlt
    obtain ⟨dh5, bkh5_0, hdh5_0, gdh5, bh5_0⟩ := arr_idx_mut_ok hi5 k hlt
    obtain ⟨dl9_1, dl5_1, hpl9_1, hpl5_1, r_l1⟩ := DenseDot_push_rel (by omega) (hlo_ge k.val (le_refl _) hlt dl9 dl5 gdl9 gdl5) cg29.1 cq0
    obtain ⟨dh9_1, dh5_1, hph9_1, hph5_1, r_h1⟩ := DenseDot_push_rel (by omega) (hhi_ge k.val (le_refl _) hlt dh9 dh5 gdh9 gdh5) cg29.2 cq0
    obtain ⟨dl9_1', bkl9_1, hdl9_1, gdl9_1, bl9_1⟩ := arr_idx_mut_ok (bkl9_0 dl9_1) k hlt
    obtain ⟨dl5_1', bkl5_1, hdl5_1, gdl5_1, bl5_1⟩ := arr_idx_mut_ok (bkl5_0 dl5_1) k hlt
    obtain ⟨dh9_1', bkh9_1, hdh9_1, gdh9_1, bh9_1⟩ := arr_idx_mut_ok (bkh9_0 dh9_1) k hlt
    obtain ⟨dh5_1', bkh5_1, hdh5_1, gdh5_1, bh5_1⟩ := arr_idx_mut_ok (bkh5_0 dh5_1) k hlt
    rw [(bl9_0 _).1, Option.some.injEq] at gdl9_1; subst gdl9_1
    rw [(bl5_0 _).1, Option.some.injEq] at gdl5_1; subst gdl5_1
    rw [(bh9_0 _).1, Option.some.injEq] at gdh9_1; subst gdh9_1
    rw [(bh5_0 _).1, Option.some.injEq] at gdh5_1; subst gdh5_1
    obtain ⟨dl9_2, dl5_2, hpl9_2, hpl5_2, r_l2⟩ := DenseDot_push_rel (by omega) r_l1 cg27.1 cq1
    obtain ⟨dh9_2, dh5_2, hph9_2, hph5_2, r_h2⟩ := DenseDot_push_rel (by omega) r_h1 cg27.2 cq1
    obtain ⟨dl9_2', bkl9_2, hdl9_2, gdl9_2, bl9_2⟩ := arr_idx_mut_ok (bkl9_1 dl9_2) k hlt
    obtain ⟨dl5_2', bkl5_2, hdl5_2, gdl5_2, bl5_2⟩ := arr_idx_mut_ok (bkl5_1 dl5_2) k hlt
    obtain ⟨dh9_2', bkh9_2, hdh9_2, gdh9_2, bh9_2⟩ := arr_idx_mut_ok (bkh9_1 dh9_2) k hlt
    obtain ⟨dh5_2', bkh5_2, hdh5_2, gdh5_2, bh5_2⟩ := arr_idx_mut_ok (bkh5_1 dh5_2) k hlt
    rw [(bl9_1 _).1, Option.some.injEq] at gdl9_2; subst gdl9_2
    rw [(bl5_1 _).1, Option.some.injEq] at gdl5_2; subst gdl5_2
    rw [(bh9_1 _).1, Option.some.injEq] at gdh9_2; subst gdh9_2
    rw [(bh5_1 _).1, Option.some.injEq] at gdh5_2; subst gdh5_2
    obtain ⟨dl9_3, dl5_3, hpl9_3, hpl5_3, r_l3⟩ := DenseDot_push_rel (by omega) r_l2 cg28.1 cq2
    obtain ⟨dh9_3, dh5_3, hph9_3, hph5_3, r_h3⟩ := DenseDot_push_rel (by omega) r_h2 cg28.2 cq2
    have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨lo9', hi9', lo5', hi5', hr9, hr5, hrl, hrh⟩ :=
      ih n (bkl9_2 dl9_3) (bkh9_2 dh9_3) (bkl5_2 dl5_3) (bkh5_2 dh5_3) (Std.Usize.wrapping_add k 1#usize)
        (by omega) (by omega) hn
        (fun m hm d9 d5 g9 g5 => by
          by_cases hmk : m = k.val
          · subst hmk; rw [(bl9_2 _).1] at g9; rw [(bl5_2 _).1] at g5; cases g9; cases g5; exact r_l3
          · rw [(bl9_2 _).2 m hmk, (bl9_1 _).2 m hmk, (bl9_0 _).2 m hmk] at g9
            rw [(bl5_2 _).2 m hmk, (bl5_1 _).2 m hmk, (bl5_0 _).2 m hmk] at g5
            exact hlo_lt m (by omega) d9 d5 g9 g5)
        (fun m hge' hlt' d9 d5 g9 g5 => by
          have hne : m ≠ k.val := by omega
          rw [(bl9_2 _).2 m hne, (bl9_1 _).2 m hne, (bl9_0 _).2 m hne] at g9
          rw [(bl5_2 _).2 m hne, (bl5_1 _).2 m hne, (bl5_0 _).2 m hne] at g5
          exact hlo_ge m (by omega) hlt' d9 d5 g9 g5)
        (fun m hm d9 d5 g9 g5 => by
          by_cases hmk : m = k.val
          · subst hmk; rw [(bh9_2 _).1] at g9; rw [(bh5_2 _).1] at g5; cases g9; cases g5; exact r_h3
          · rw [(bh9_2 _).2 m hmk, (bh9_1 _).2 m hmk, (bh9_0 _).2 m hmk] at g9
            rw [(bh5_2 _).2 m hmk, (bh5_1 _).2 m hmk, (bh5_0 _).2 m hmk] at g5
            exact hhi_lt m (by omega) d9 d5 g9 g5)
        (fun m hge' hlt' d9 d5 g9 g5 => by
          have hne : m ≠ k.val := by omega
          rw [(bh9_2 _).2 m hne, (bh9_1 _).2 m hne, (bh9_0 _).2 m hne] at g9
          rw [(bh5_2 _).2 m hne, (bh5_1 _).2 m hne, (bh5_0 _).2 m hne] at g5
          exact hhi_ge m (by omega) hlt' d9 d5 g9 g5)
    refine ⟨lo9', hi9', lo5', hi5', ?_, ?_, hrl, hrh⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont (bkl9_2 dl9_3, bkh9_2 dh9_3, Std.Usize.wrapping_add k 1#usize))
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body
        simp only [hlt, ↓reduceIte]
        apply bind_ok_step hdl9_0; apply bind_ok_step hg29; apply bind_ok_step hq0; apply bind_ok_step hpl9_1
        apply bind_ok_step hdh9_0; apply bind_ok_step hph9_1
        apply bind_ok_step hdl9_1; apply bind_ok_step hg27; apply bind_ok_step hq1; apply bind_ok_step hpl9_2
        apply bind_ok_step hdh9_1; apply bind_ok_step hph9_2
        apply bind_ok_step hdl9_2; apply bind_ok_step hg28; apply bind_ok_step hq2; apply bind_ok_step hpl9_3
        apply bind_ok_step hdh9_2; apply bind_ok_step hph9_3
        apply bind_ok_step (a := Std.Usize.wrapping_add k 1#usize) rfl; rfl
      · exact hr9
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont (bkl5_2 dl5_3, bkh5_2 dh5_3, Std.Usize.wrapping_add k 1#usize))
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1.body
        simp only [hlt, ↓reduceIte]
        apply bind_ok_step hdl5_0; apply bind_ok_step hg29; apply bind_ok_step hq0; apply bind_ok_step hpl5_1
        apply bind_ok_step hdh5_0; apply bind_ok_step hph5_1
        apply bind_ok_step hdl5_1; apply bind_ok_step hg27; apply bind_ok_step hq1; apply bind_ok_step hpl5_2
        apply bind_ok_step hdh5_1; apply bind_ok_step hph5_2
        apply bind_ok_step hdl5_2; apply bind_ok_step hg28; apply bind_ok_step hq2; apply bind_ok_step hpl5_3
        apply bind_ok_step hdh5_2; apply bind_ok_step hph5_3
        apply bind_ok_step (a := Std.Usize.wrapping_add k 1#usize) rfl; rfl
      · exact hr5

private theorem joint_base_g_loop2_eq_canon (col0 : Array Q 4#usize) (hcol0 : CanonArrF col0)
    {n : ℕ} (lo9 hi9 : Array DD9 4#usize) (lo5 hi5 : Array DD 4#usize) (hrl : Dots4Rel n lo9 lo5) (hrh : Dots4Rel n hi9 hi5) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize) (res : Array D 4#usize),
      iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 4 → iter.«end».val - iter.start.val = steps →
      CanonArrG res →
      ∃ out,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2 iter col0 lo9 hi9 res = Result.ok out ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2 iter col0 lo5 hi5 res = Result.ok out ∧
        CanonArrG out := by
  intro steps; induction steps with
  | zero =>
    intro iter res hle hen hst hres
    refine ⟨res, ?_, ?_, hres⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2; rw [loop]
      apply bind_ok_step (a := ControlFlow.done res)
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2; rw [loop]
      apply bind_ok_step (a := ControlFlow.done res)
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
  | succ steps ih =>
    intro iter res hle hen hst hres
    have hlt : iter.start.val < 4 := by omega
    obtain ⟨dl9, hdl9, gdl9⟩ := arr_idx_ok lo9 iter.start hlt
    obtain ⟨dl5, hdl5, gdl5⟩ := arr_idx_ok lo5 iter.start hlt
    obtain ⟨dh9, hdh9, gdh9⟩ := arr_idx_ok hi9 iter.start hlt
    obtain ⟨dh5, hdh5, gdh5⟩ := arr_idx_ok hi5 iter.start hlt
    obtain ⟨q_lo, hfl9, hfl5, cq_lo⟩ := DenseDot_finish_eq (hrl iter.start.val hlt dl9 dl5 gdl9 gdl5)
    obtain ⟨q_hi, hfh9, hfh5, cq_hi⟩ := DenseDot_finish_eq (hrh iter.start.val hlt dh9 dh5 gdh9 gdh5)
    obtain ⟨q1, hq1, _⟩ := arr_idx_ok col0 iter.start hlt
    have cq1 : CanonF q1 := array_index_allP hcol0 iter.start q1 hq1
    obtain ⟨q2, hq2, cq2⟩ := Quintic_add_canon q_lo q1 cq_lo cq1
    have hq2_8 : AspisV2Pin8.aspis_core.field.quintic.Quintic.add q_lo q1 = Result.ok q2 :=
      (Quintic_add_eq_canon q_lo q1 cq_lo cq1).1.trans hq2
    obtain ⟨res1, hres1, _, _⟩ := arr_update_ok res iter.start { lo := q2, hi := q_hi } hlt
    have hres1_c : CanonArrG res1 := array_update_allP hres iter.start ⟨cq2, cq_hi⟩ res1 hres1
    have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
      usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨out, ho9, ho5, cout⟩ := ih { start := Std.Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» } res1
      (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega) hres1_c
    refine ⟨out, ?_, ?_, cout⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont ({ start := Std.Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }, res1))
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body
        rw [eq_aspis_core_field_decic_Decic_new]
        apply bind_ok_step (range_next_lt iter.start iter.«end» (by omega) (by omega))
        apply bind_ok_step hdl9; apply bind_ok_step hfl9; apply bind_ok_step hq1; apply bind_ok_step hq2_8
        apply bind_ok_step hdh9; apply bind_ok_step hfh9
        apply bind_ok_step (a := ({ lo := q2, hi := q_hi } : D)) rfl
        apply bind_ok_step hres1; rfl
      · exact ho9
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2; rw [loop]
      apply bind_ok_step (a := ControlFlow.cont ({ start := Std.Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }, res1))
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2.body
        apply bind_ok_step (range_next_lt iter.start iter.«end» (by omega) (by omega))
        apply bind_ok_step hdl5; apply bind_ok_step hfl5; apply bind_ok_step hq1; apply bind_ok_step hq2
        apply bind_ok_step hdh5; apply bind_ok_step hfh5
        apply bind_ok_step (a := ({ lo := q2, hi := q_hi } : D)) rfl
        apply bind_ok_step hres1; rfl
      · exact ho5

theorem joint_base_g_eq_canon (openings : Slice U8) (g : Array D 30#usize)
    (circle : Array (Array Q 21#usize) 4#usize)
    (hopen : C1C2LeavesCanon openings) (hg : CanonArrG g) (hcircle : CircleCanon circle) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle ∧
    (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle =
      Result.ok (core.result.Result.Ok res) → CanonArrG res) := by
  let Post : core.result.Result (Array D 4#usize) AspisV2.aspis_r1_cost_probe.verifier.Error → Prop :=
    fun r => match r with | core.result.Result.Ok res => CanonArrG res | core.result.Result.Err _ => True
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle ∧
      (∀ r, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g openings g circle = Result.ok r → Post r) by
    exact ⟨h.1, fun res hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g
  rw [eq_aspis_r1_cost_probe_f5w24_format_OPENINGS_BYTES, eq_aspis_r1_cost_probe_f5w24_format_BASE_COLS,
    eq_aspis_r1_cost_probe_f5w24_format_C1_LEAF_BYTES, eq_aspis_core_field_decic_Decic_ZERO]
  apply bind_eq_and_post; intro i1 _
  split_ifs
  · exact ⟨rfl, fun r hr => by rw [Result.ok.injEq] at hr; subst hr; trivial⟩
  · have hlv0 := lane_vals_f_eq_of_canon 128#usize openings 0#usize circle
      (c1c2_to_lane_openings_canon openings hopen 128#usize 0#usize (by decide) (by decide) (by decide)) hcircle
    rw [hlv0.1]
    apply bind_eq_and_post; intro col0 hcol0
    have hcol0_c : CanonArrF col0 := by
      rw [CanonArrF, allP_iff_getElem?]; intro idx q hq
      have hidx : idx < col0.val.length := (List.getElem?_eq_some_iff.mp hq).1
      rw [col0.property] at hidx; exact hlv0.2 col0 hcol0 idx hidx q hq
    obtain ⟨dd9, dd5, hdd9, hdd5, hrel0⟩ := DenseDot_new_rel
    rw [hdd9, hdd5]; simp only [Aeneas.Std.bind_ok]
    have hd4 : Dots4Rel 0 (Array.make 4#usize [dd9, dd9, dd9, dd9]) (Array.make 4#usize [dd5, dd5, dd5, dd5]) := by
      intro k hk d9 d5 g9 g5
      rcases k with _ | _ | _ | _ | k
      · simp [Array.make] at g9 g5; subst g9; subst g5; exact hrel0
      · simp [Array.make] at g9 g5; subst g9; subst g5; exact hrel0
      · simp [Array.make] at g9 g5; subst g9; subst g5; exact hrel0
      · simp [Array.make] at g9 g5; subst g9; subst g5; exact hrel0
      · omega
    rcases joint_base_g_loop0_rel openings g circle hopen hg hcircle 26 0 _ _ _ _ 1#usize (by decide) (by decide) (by decide) hd4 hd4 with hok | herr
    · rcases hok with ⟨lo9, hi9, lo5, hi5, hl0_9, hl0_5, hrl0, hrh0⟩
      rw [hl0_9, hl0_5]; simp only [Aeneas.Std.bind_ok]
      apply bind_lift_eq_post; intro i2 hi2
      have hi2_v : i2.val = 108 := by
        rw [hi2]; have hbc : AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS.val = 27 := by
          unfold AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS; rfl
        rw [usize_mul_val 4#usize _ (by rw [hbc]; decide), hbc]; rfl
      have hvd := ext_col_vals_f_eq_canon 128#usize openings i2 circle hopen hcircle (by decide) (by rw [hi2_v]) (by rw [hi2_v]; decide)
      rw [hvd.1]
      apply bind_eq_and_post; intro v_d hvd_ok
      have cv_d := hvd.2 v_d hvd_ok
      have hc1_val : AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize := by
        unfold AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
          AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
          AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS
          AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
        have hm1 := usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide)
        have ha1 := usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)
        have hm2 := usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)
        simp only [hm1, ha1, hm2, Aeneas.Std.bind_ok]
      rw [hc1_val]; simp only [Aeneas.Std.bind_ok]
      have hvh1 := ext_col_vals_f_eq_canon 40#usize openings 512#usize circle hopen hcircle (by decide) (by decide) (by decide)
      rw [hvh1.1]
      apply bind_eq_and_post; intro v_h1 hvh1_ok
      have cv_h1 := hvh1.2 v_h1 hvh1_ok
      apply bind_lift_eq_post; intro i4 hi4
      have hi4_v : i4.val = 532 := by rw [hi4, usize_add_val 512#usize 20#usize (by decide)]; rfl
      have hvh2 := ext_col_vals_f_eq_canon 40#usize openings i4 circle hopen hcircle (by decide) (by rw [hi4_v]) (by rw [hi4_v]; decide)
      rw [hvh2.1]
      apply bind_eq_and_post; intro v_h2 hvh2_ok
      have cv_h2 := hvh2.2 v_h2 hvh2_ok
      obtain ⟨lo9_1, hi9_1, lo5_1, hi5_1, hl1_9, hl1_5, hrl1, hrh1⟩ :=
        joint_base_g_loop1_rel g v_d v_h1 v_h2 hg cv_d cv_h1 cv_h2 4 26 lo9 hi9 lo5 hi5 0#usize
          (by decide) (by decide) (by decide) (fun _ hm => by simp at hm) (fun m _ hm => hrl0 m hm)
          (fun _ hm => by simp at hm) (fun m _ hm => hrh0 m hm)
      have hres0 : CanonArrG (Array.repeat 4#usize AspisV2.aspis_core.field.decic.Decic.ZERO) :=
        array_repeat_allP 4#usize Decic_ZERO_canon
      obtain ⟨out, ho9, ho5, cout⟩ := joint_base_g_loop2_eq_canon col0 hcol0_c lo9_1 hi9_1 lo5_1 hi5_1 hrl1 hrh1
        4 { start := 0#usize, «end» := 4#usize } _ (by decide) (by decide) (by decide) hres0
      have hL : (Aeneas.Std.bind (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 g lo9 hi9 v_d v_h1 v_h2 0#usize)
          fun (dots_lo1, dots_hi1) =>
            Aeneas.Std.bind (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2
              { start := 0#usize, «end» := 4#usize } col0 dots_lo1 dots_hi1
              (Array.repeat 4#usize AspisV2.aspis_core.field.decic.Decic.ZERO))
              fun result1 => (Result.ok (core.result.Result.Ok result1) : Result (core.result.Result (Array D 4#usize) AspisV2.aspis_r1_cost_probe.verifier.Error))) =
          Result.ok (core.result.Result.Ok out) := by
        apply bind_ok_step hl1_9; apply bind_ok_step ho9; rfl
      have hR : (Aeneas.Std.bind (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop1 g lo5 hi5 v_d v_h1 v_h2 0#usize)
          fun (dots_lo1, dots_hi1) =>
            Aeneas.Std.bind (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.joint_base_g_loop2
              { start := 0#usize, «end» := 4#usize } col0 dots_lo1 dots_hi1
              (Array.repeat 4#usize AspisV2.aspis_core.field.decic.Decic.ZERO))
              fun result1 => (Result.ok (core.result.Result.Ok result1) : Result (core.result.Result (Array D 4#usize) AspisV2.aspis_r1_cost_probe.verifier.Error))) =
          Result.ok (core.result.Result.Ok out) := by
        apply bind_ok_step hl1_5; apply bind_ok_step ho5; rfl
      refine ⟨hL.trans hR.symm, fun r hr => ?_⟩
      have hr' : Result.ok (core.result.Result.Ok out) = Result.ok r := hR.symm.trans hr
      rw [Result.ok.injEq] at hr'; subst hr'; exact cout
    · rcases herr with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
      · rw [h9, h5]
        refine ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r,
          fun r hr => by rw [Aeneas.Std.bind_vis] at hr; exact absurd hr (Ne.symm Aeneas.Std.ok_not_vis)⟩
      · rw [h9, h5]
        refine ⟨by simp only [Aeneas.Std.bind_div],
          fun r hr => by rw [Aeneas.Std.bind_div] at hr; exact absurd hr (Ne.symm Aeneas.Std.ok_not_div)⟩

end V2.NKRefine.FoldpinVerifyBase
