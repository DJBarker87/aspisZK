import nkrefine.FoldpinVerifyBase

/-!
# V2-FOLDPIN Verifier Final-Round Helper Equalities (`FoldpinVerifyHelpers`)

Proves canonical-input equalities (between `AspisV2Pin8` with FOLDPIN A+B+C and
V2-PIN-7 `AspisV2`) and canonical-output preservation for:
- `line_sums_half_g`, `cubic_g`, `line_sums_and_cubic_g`;
- `finish_relation_round_g`, `final_rounds_g`;
- `equality_tables_f5`, `final_message_at_g`, `query_weight_mle_pairs_f5`.
-/

namespace V2.NKRefine.FoldpinVerifyHelpers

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
open V2.NKRefine.FoldpinVerifyBase

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

private abbrev DD9 := AspisV2Pin8.aspis_core.field.quintic.DenseDot
private abbrev Prep9 := AspisV2Pin8.aspis_core.field.quintic.Prepared

private def ResultErrMatch {α β : Type} (r1 : Result α) (r2 : Result β) : Prop :=
  (∃ e k1 k2, r1 = Result.vis e k1 ∧ r2 = Result.vis e k2) ∨ (r1 = Result.div ∧ r2 = Result.div)

private theorem M31_mul_ok_canon (a b : M31) :
    ∃ r, AspisV2.aspis_core.field.M31.mul a b = Result.ok r ∧ r.val < 2147483647 := by
  have h1 : AspisV2Pin8.aspis_core.field.M31.mul a b = AspisV2.aspis_core.field.M31.mul a b :=
    congrFun (congrFun eq_foldpin_M31_mul a) b
  rw [← h1]; unfold AspisV2Pin8.aspis_core.field.M31.mul
  rw [V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_reduce,
      V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_mul,
      V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_get]
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨ma, hma, hlta, _⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 a)
  obtain ⟨mb, hmb, hltb, _⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 b)
  obtain ⟨mr, hmr, hltr, _⟩ := SolmathFields.Correct.mul_correct ma mb hlta hltb
  refine ⟨mr, ?_, hltr⟩
  simp only [hma, hmb, hmr, SolmathFields.m31.M31.get, Aeneas.Std.bind_ok]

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
  · simp [List.getElem?_set_self hlt]
  · intro j hne; simp [List.getElem?_set_ne (Ne.symm hne)]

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

/-! ## Section 1: `line_sums_half_g`, `cubic_g`, `line_sums_and_cubic_g` -/

private theorem line_sums_loop0_loop0_pin8_canon (v0 v1 v2 v3 : Q) (lxu lyu : Std.U64) :
    ∀ (steps : ℕ) (o0 o1 o2 o3 : Array Std.U32 5#usize) (l : Usize),
      l.val ≤ 5 → 5 - l.val = steps →
      (∀ k < l.val, (o0.val[k]?.getD 0#u32).val < 2147483647 ∧
        (o1.val[k]?.getD 0#u32).val < 2147483647 ∧
        (o2.val[k]?.getD 0#u32).val < 2147483647 ∧
        (o3.val[k]?.getD 0#u32).val < 2147483647) →
      ∀ v0' v1' v2' v3' o0' o1' o2' o3',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l =
          Result.ok (v0', v1', v2', v3', o0', o1', o2', o3') →
        v0' = v0 ∧ v1' = v1 ∧ v2' = v2 ∧ v3' = v3 ∧ CanonF o0' ∧ CanonF o1' ∧ CanonF o2' ∧ CanonF o3' := by
  have hunfold : ∀ o0 o1 o2 o3 l,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0 o1 o2 o3 l >>= fun r =>
        match r with
        | ControlFlow.cont (v0', v1', v2', v3', o0', o1', o2', o3', l') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0' v1' v2' v3' lxu lyu o0' o1' o2' o3' l'
        | ControlFlow.done x => Result.ok x) := by
    intro o0 o1 o2 o3 l
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro o0 o1 o2 o3 l hle hst hprev v0' v1' v2' v3' o0' o1' o2' o3' hrun
    have hge : ¬ l < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    rw [hunfold] at hrun
    simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body,
      hge, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl,
      fun k hk => (hprev k (by omega)).1, fun k hk => (hprev k (by omega)).2.1,
      fun k hk => (hprev k (by omega)).2.2.1, fun k hk => (hprev k (by omega)).2.2.2⟩
  | succ steps ih =>
    intro o0 o1 o2 o3 l hle hst hprev v0' v1' v2' v3' o0' o1' o2' o3' hrun
    have hlt : l < 5#usize := by change l.val < 5; omega
    rw [hunfold] at hrun
    rcases result_bind_ok_inv hrun with ⟨cf, hcf, hrun_next⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body at hcf
    simp only [hlt, ↓reduceIte] at hcf
    obtain ⟨x0, hx0, _⟩ := arr_idx_ok v0 l hlt; obtain ⟨x1, hx1, _⟩ := arr_idx_ok v1 l hlt
    obtain ⟨x2, hx2, _⟩ := arr_idx_ok v2 l hlt; obtain ⟨x3, hx3, _⟩ := arr_idx_ok v3 l hlt
    simp only [hx0, hx1, hx2, hx3, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hcf
    obtain ⟨_, hfa, _, _⟩ := fold_m31_foldpin_ok _; rw [hfa] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨_, hfb, _, _⟩ := fold_m31_foldpin_ok _; rw [hfb] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨u0, hr0, _, cu0⟩ := red1_pin9_ok _; rw [hr0] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨r0, hu0, hs0, ho0⟩ := arr_update_ok o0 l u0 hlt; rw [hu0] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨u1, hr1, _, cu1⟩ := red1_pin9_ok _; rw [hr1] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨r1, hu1, hs1, ho1⟩ := arr_update_ok o1 l u1 hlt; rw [hu1] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨u2, hr2, _, cu2⟩ := red1_pin9_ok _; rw [hr2] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨r2, hu2, hs2, ho2⟩ := arr_update_ok o2 l u2 hlt; rw [hu2] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨u3, hr3, _, cu3⟩ := red1_pin9_ok _; rw [hr3] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    obtain ⟨r3, hu3, hs3, ho3⟩ := arr_update_ok o3 l u3 hlt; rw [hu3] at hcf; simp only [Aeneas.Std.bind_ok] at hcf
    simp only [Result.ok.injEq] at hcf; subst hcf; dsimp only at hrun_next
    have hl1 : (Std.Usize.wrapping_add l 1#usize).val = l.val + 1 :=
      usize_add_val l 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ih r0 r1 r2 r3 (Std.Usize.wrapping_add l 1#usize) (by omega) (by omega) (fun k hk => ?_)
      v0' v1' v2' v3' o0' o1' o2' o3' hrun_next
    by_cases hkl : k = l.val
    · subst hkl; rw [hs0, hs1, hs2, hs3]; exact ⟨cu0, cu1, cu2, cu3⟩
    · rw [ho0 k hkl, ho1 k hkl, ho2 k hkl, ho3 k hkl]; exact hprev k (by omega)

private theorem line_sums_loop0_pin8_canon (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5) (half_idx : Usize)
    (hopen : FoldedLeavesCanon openings) :
    ∀ (steps : ℕ) (terms : Array (Array Q 21#usize) 5#usize) (i : Usize),
      i.val ≤ 21 → 21 - i.val = steps → CanonMatF terms →
      ∀ out, AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i =
        Result.ok out → CanonMatF out := by
  have hq21 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES.val = 21 := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hob : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES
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
  have hfo : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = Result.ok 736#usize := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES
    have hm1 := usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide)
    have ha1 := usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)
    have hm2 := usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)
    have hm3 := usize_mul_ok 2#usize 20#usize 40#usize (by decide) (by decide)
    have hm4 := usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
    have ha2 := usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide)
    have ha3 := usize_add_ok 672#usize 64#usize 736#usize (by decide) (by decide)
    simp only [hm1, ha1, hm2, hm3, hm4, ha2, ha3, Aeneas.Std.bind_ok]
  have hfl : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES
    exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have hunfold : ∀ terms i,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body openings queries geo half_idx terms i >>= fun r =>
        match r with
        | ControlFlow.cont (t', i') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx t' i'
        | ControlFlow.done x => Result.ok x) := by
    intro terms i
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro terms i hle hst htm out hout
    have hge : ¬ i < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES := Nat.not_lt.mpr (by rw [hq21]; omega)
    rw [hunfold] at hout
    simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body,
      hge, ↓reduceIte, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, Result.ok.injEq] at hout
    subst hout; exact htm
  | succ steps ih =>
    intro terms i hle hst htm out hout
    have hlt : i < AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES := by change i.val < _; rw [hq21]; omega
    rw [hunfold] at hout
    rcases result_bind_ok_inv hout with ⟨cf, hcf, hout_next⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body at hcf
    rw [hob, hfo, hfl, eq_aspis_r1_cost_probe_f5w24_weights_field_f] at hcf
    simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hcf
    rcases result_bind_ok_inv hcf with ⟨s1, hs1, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨v0, hv0, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨v1, hv1, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨v2, hv2, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨v3, hv3, hcf⟩
    have cv0 : CanonF v0 := hopen i (by omega) s1 hs1 half_idx v0 hv0
    have cv1 : CanonF v1 := hopen i (by omega) s1 hs1 (Std.Usize.wrapping_add 2#usize half_idx) v1 hv1
    have cv2 : CanonF v2 := hopen i (by omega) s1 hs1 (Std.Usize.wrapping_add 4#usize half_idx) v2 hv2
    have cv3 : CanonF v3 := hopen i (by omega) s1 hs1 (Std.Usize.wrapping_add 6#usize half_idx) v3 hv3
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨_, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨tup, htup, hcf1⟩
    rcases tup with ⟨v01, v11, v21, v31, o01, o11, o21, o31⟩
    obtain ⟨rfl, rfl, rfl, rfl, co0, co1, co2, co3⟩ :=
      line_sums_loop0_loop0_pin8_canon v0 v1 v2 v3 _ _ 5 _ _ _ _ 0#usize (by decide) (by decide) (fun _ hk => by simp at hk)
        v01 v11 v21 v31 o01 o11 o21 o31 htup
    have hupd_m : ∀ (tm : Array (Array Q 21#usize) 5#usize) (ridx : Usize) (htm' : CanonMatF tm)
        (val : Q) (cval : CanonF val) (a : Array Q 21#usize) (bk : Array Q 21#usize → Array (Array Q 21#usize) 5#usize) (a' : Array Q 21#usize),
        Array.index_mut_usize tm ridx = Result.ok (a, bk) →
        Array.update a i val = Result.ok a' →
        CanonMatF (bk a') := by
      intro tm ridx htm' val cval a bk a' him hu
      have ca : AllP CanonF a.val := (array_index_mut_allP htm' ridx (a, bk) him).1
      have ca' : AllP CanonF a'.val := array_update_allP ca i cval a' hu
      exact (array_index_mut_allP htm' ridx (a, bk) him).2 a' ca'
    rcases result_bind_ok_inv hcf1 with ⟨p0, hp0, hcf⟩; rcases p0 with ⟨a1, bk0⟩
    rcases result_bind_ok_inv hcf with ⟨a2, ha2, hcf⟩
    have htm1 := hupd_m terms 0#usize htm o01 co0 a1 bk0 a2 hp0 ha2
    rcases result_bind_ok_inv hcf with ⟨p1, hp1, hcf⟩; rcases p1 with ⟨a3, bk1⟩
    rcases result_bind_ok_inv hcf with ⟨a4, ha4, hcf⟩
    have htm2 := hupd_m (bk0 a2) 1#usize htm1 o11 co1 a3 bk1 a4 hp1 ha4
    rcases result_bind_ok_inv hcf with ⟨p2, hp2, hcf⟩; rcases p2 with ⟨a5, bk2⟩
    rcases result_bind_ok_inv hcf with ⟨a6, ha6, hcf⟩
    have htm3 := hupd_m (bk1 a4) 2#usize htm2 o21 co2 a5 bk2 a6 hp2 ha6
    rcases result_bind_ok_inv hcf with ⟨p3, hp3, hcf⟩; rcases p3 with ⟨a7, bk3⟩
    rcases result_bind_ok_inv hcf with ⟨a8, ha8, hcf⟩
    have htm4 := hupd_m (bk2 a6) 3#usize htm3 o31 co3 a7 bk3 a8 hp3 ha8
    rcases result_bind_ok_inv hcf with ⟨q_i, _, hcf⟩
    rcases result_bind_ok_inv hcf with ⟨v02, hv02, hcf⟩
    have cv02 : CanonF v02 := by
      split at hv02
      · rw [Result.ok.injEq] at hv02; subst hv02; exact cv0
      · rw [Result.ok.injEq] at hv02; subst hv02; exact cv1
      · rw [Result.ok.injEq] at hv02; subst hv02; exact cv2
      · rw [Result.ok.injEq] at hv02; subst hv02; exact cv3
    rcases result_bind_ok_inv hcf with ⟨p4, hp4, hcf⟩; rcases p4 with ⟨a9, bk4⟩
    rcases result_bind_ok_inv hcf with ⟨a10, ha10, hcf⟩
    have htm5 := hupd_m (bk3 a8) 4#usize htm4 v02 cv02 a9 bk4 a10 hp4 ha10
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hcf; subst hcf; dsimp only at hout_next
    have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_add_val i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    exact ih (bk4 a10) (Std.Usize.wrapping_add i 1#usize) (by omega) (by omega) htm5 out hout_next

private theorem line_sums_dot_loop_rel
    {f9 : core.ops.range.Range Usize → DD9 → Result DD9}
    {f5 : core.ops.range.Range Usize → DD → Result DD}
    (hstep : ∀ (st en : Usize) (n : ℕ) (d9 : DD9) (d5 : DD),
      st.val < en.val → en.val ≤ 21 → n < 1000000 → DenseDotRel n d9 d5 →
      (∃ d9' d5',
        f9 { start := st, «end» := en } d9 = f9 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } d9' ∧
        f5 { start := st, «end» := en } d5 = f5 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } d5' ∧
        DenseDotRel (n + 1) d9' d5') ∨
      ResultErrMatch (f9 { start := st, «end» := en } d9) (f5 { start := st, «end» := en } d5))
    (hbase : ∀ (st en : Usize) (d9 : DD9) (d5 : DD), en.val ≤ st.val →
      f9 { start := st, «end» := en } d9 = Result.ok d9 ∧
      f5 { start := st, «end» := en } d5 = Result.ok d5) :
    ∀ (steps : ℕ) (st en : Usize) (n : ℕ) (d9 : DD9) (d5 : DD),
      st.val ≤ en.val → en.val ≤ 21 → en.val - st.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
      (∃ d9' d5',
        f9 { start := st, «end» := en } d9 = Result.ok d9' ∧
        f5 { start := st, «end» := en } d5 = Result.ok d5' ∧
        DenseDotRel (n + steps) d9' d5') ∨
      ResultErrMatch (f9 { start := st, «end» := en } d9) (f5 { start := st, «end» := en } d5) := by
  intro steps; induction steps with
  | zero =>
    intro st en n d9 d5 hle hen hst _ hrel
    left; obtain ⟨h9, h5⟩ := hbase st en d9 d5 (by omega)
    exact ⟨d9, d5, h9, h5, by simpa using hrel⟩
  | succ steps ih =>
    intro st en n d9 d5 hle hen hst hn hrel
    have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 :=
      usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    rcases hstep st en n d9 d5 (by omega) hen (by omega) hrel with ⟨d9m, d5m, h9m, h5m, hrelm⟩ | herr
    · rw [h9m, h5m]
      rcases ih (Std.Usize.wrapping_add st 1#usize) en (n + 1) d9m d5m (by omega) hen (by omega) (by omega) hrelm with ⟨a, b, h1, h2, h3⟩ | herr2
      · left; exact ⟨a, b, h1, h2, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact h3⟩
      · right; exact herr2
    · right; exact herr

private theorem line_sums_half_g_loop_1_4_rel
    (line : Slice (Array Q 2#usize)) (terms : Array (Array Q 21#usize) 5#usize)
    (hline : AllP CanonArrF line.val) (htms : CanonMatF terms)
    (row_idx col_idx : Usize) (hr : row_idx.val < 5) (hc : col_idx.val < 2)
    (f9 : core.ops.range.Range Usize → DD9 → Result DD9)
    (f5 : core.ops.range.Range Usize → DD → Result DD)
    (hf9 : ∀ iter d, f9 iter d = (do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => Result.ok d
      | some i =>
        let a ← Array.index_usize terms row_idx
        let q ← Array.index_usize a i
        let a1 ← Slice.index_usize line i
        let q1 ← Array.index_usize a1 col_idx
        let d1 ← AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d q q1
        f9 iter1 d1))
    (hf5 : ∀ iter d, f5 iter d = (do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
      match o with
      | none => Result.ok d
      | some i =>
        let a ← Array.index_usize terms row_idx
        let q ← Array.index_usize a i
        let a1 ← Slice.index_usize line i
        let q1 ← Array.index_usize a1 col_idx
        let d1 ← AspisV2.aspis_core.field.quintic.DenseDot.push d q q1
        f5 iter1 d1))
    (d0_9 : DD9) (d0_5 : DD) (hrel0 : DenseDotRel 0 d0_9 d0_5) :
    (∃ d9' d5',
      f9 { start := 0#usize, «end» := 21#usize } d0_9 = Result.ok d9' ∧
      f5 { start := 0#usize, «end» := 21#usize } d0_5 = Result.ok d5' ∧
      DenseDotRel 21 d9' d5') ∨
    ResultErrMatch (f9 { start := 0#usize, «end» := 21#usize } d0_9) (f5 { start := 0#usize, «end» := 21#usize } d0_5) := by
  refine line_sums_dot_loop_rel ?_ ?_ 21 0#usize 21#usize 0 d0_9 d0_5 (by decide) (by decide) (by decide) (by decide) hrel0
  · intro st en n d9 d5 hlt hen hn hrel
    obtain ⟨a, ha, _⟩ := arr_idx_ok terms row_idx hr
    have ca : AllP CanonF a.val := array_index_allP htms row_idx a ha
    obtain ⟨q, hq, _⟩ := arr_idx_ok a st (by change st.val < 21; omega)
    have cq : CanonF q := array_index_allP ca st q hq
    rw [hf9, hf5]
    have hstep9 : ∀ (r : Result DD9),
        (Slice.index_usize line st >>= fun a1 =>
          Array.index_usize a1 col_idx >>= fun q1 =>
          AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 q q1 >>= fun d1 =>
          f9 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } d1) = r →
        (do
          let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := en }
          match o with
          | none => Result.ok d9
          | some i =>
            let a ← Array.index_usize terms row_idx
            let q ← Array.index_usize a i
            let a1 ← Slice.index_usize line i
            let q1 ← Array.index_usize a1 col_idx
            let d1 ← AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 q q1
            f9 iter1 d1) = r := by
      intro r hr
      apply bind_tc_ok_step (range_next_lt st en hlt (by omega))
      apply bind_tc_ok_step ha; apply bind_tc_ok_step hq; exact hr
    have hstep5 : ∀ (r : Result DD),
        (Slice.index_usize line st >>= fun a1 =>
          Array.index_usize a1 col_idx >>= fun q1 =>
          AspisV2.aspis_core.field.quintic.DenseDot.push d5 q q1 >>= fun d1 =>
          f5 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } d1) = r →
        (do
          let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := en }
          match o with
          | none => Result.ok d5
          | some i =>
            let a ← Array.index_usize terms row_idx
            let q ← Array.index_usize a i
            let a1 ← Slice.index_usize line i
            let q1 ← Array.index_usize a1 col_idx
            let d1 ← AspisV2.aspis_core.field.quintic.DenseDot.push d5 q q1
            f5 iter1 d1) = r := by
      intro r hr
      apply bind_tc_ok_step (range_next_lt st en hlt (by omega))
      apply bind_tc_ok_step ha; apply bind_tc_ok_step hq; exact hr
    cases hs : Slice.index_usize line st with
    | vis e k =>
      right
      have h9 := hstep9 (Result.vis e (fun r => PEmpty.elim r)) (by rw [hs, Aeneas.Std.bind_tc_vis]; congr 1; funext r; exact PEmpty.elim r)
      have h5 := hstep5 (Result.vis e (fun r => PEmpty.elim r)) (by rw [hs, Aeneas.Std.bind_tc_vis]; congr 1; funext r; exact PEmpty.elim r)
      exact Or.inl ⟨e, _, _, h9, h5⟩
    | div =>
      right
      have h9 := hstep9 Result.div (by rw [hs, Aeneas.Std.bind_tc_div])
      have h5 := hstep5 Result.div (by rw [hs, Aeneas.Std.bind_tc_div])
      exact Or.inr ⟨h9, h5⟩
    | ret a1 =>
      left
      have ca1 : CanonArrF a1 := slice_index_allP hline st a1 hs
      obtain ⟨q1, hq1, _⟩ := arr_idx_ok a1 col_idx hc
      have cq1 : CanonF q1 := array_index_allP ca1 col_idx q1 hq1
      obtain ⟨d9', d5', hp9, hp5, hrel'⟩ := DenseDot_push_rel hn hrel cq cq1
      have h9 := hstep9 _ (by apply bind_tc_ok_step hs; apply bind_tc_ok_step hq1; apply bind_tc_ok_step hp9; rfl)
      have h5 := hstep5 _ (by apply bind_tc_ok_step hs; apply bind_tc_ok_step hq1; apply bind_tc_ok_step hp5; rfl)
      exact ⟨d9', d5', h9, h5, hrel'⟩
  · intro st en d9 d5 hge
    rw [hf9, hf5]
    exact ⟨by apply bind_tc_ok_step (range_next_ge st en hge); rfl,
           by apply bind_tc_ok_step (range_next_ge st en hge); rfl⟩

theorem line_sums_half_g_eq_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (w : Array Q 21#usize) (line : Slice (Array Q 2#usize)) (half_idx : Usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo)
    (hw : CanonArrF w) (hline : AllP CanonArrF line.val) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx ∧
    (∀ out, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx =
      Result.ok out → CanonArrF out) := by
  have hq_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hq_eq5 : AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g
  rw [eq_aspis_core_field_quintic_Quintic_ZERO, hq_eq, hq_eq5]
  dsimp only
  rw [line_sums_half_g_loop0_eq_of_canon openings queries geo half_idx hopen hgeo]
  apply bind_eq_and_post; intro terms1 hterms1
  have htm0 : CanonMatF (Array.repeat 5#usize (Array.repeat 21#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO)) :=
    array_repeat_allP 5#usize (array_repeat_allP 21#usize Quintic_ZERO_canon)
  have hterms1_p : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx
      (Array.repeat 5#usize (Array.repeat 21#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO)) 0#usize = Result.ok terms1 := by
    rw [line_sums_half_g_loop0_eq_of_canon openings queries geo half_idx hopen hgeo]; exact hterms1
  have htms : CanonMatF terms1 :=
    line_sums_loop0_pin8_canon openings queries geo half_idx hopen 21 _ 0#usize (by decide) (by decide) htm0 terms1 hterms1_p
  obtain ⟨dd9, dd5, hdd9, hdd5, hrel0⟩ := DenseDot_new_rel
  rw [hdd9, hdd5]; simp only [Aeneas.Std.bind_ok]
  have hout0 : CanonArrF (Array.repeat 5#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) :=
    array_repeat_allP 5#usize Quintic_ZERO_canon
  have hl1 := line_sums_half_g_loop_1_4_rel line terms1 hline htms 0#usize 0#usize (by decide) (by decide)
    (fun it d => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1 it line terms1 d)
    (fun it d => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1 it line terms1 d)
    (fun it d => by
      conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body
      rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
      · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
      · change (Aeneas.Std.bind (Array.index_usize terms1 0#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 0#usize) fun q1 => Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
        simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
    (fun it d => by
      conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop1.body
      rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
      · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
      · change (Aeneas.Std.bind (Array.index_usize terms1 0#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 0#usize) fun q1 => Aeneas.Std.bind (AspisV2.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
        simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
    dd9 dd5 hrel0
  rcases hl1 with ⟨d1_9, d1_5, hd1_9, hd1_5, hr1⟩ | herr1
  · rw [hd1_9, hd1_5]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨q0, hq0_9, hq0_5, cq0⟩ := DenseDot_finish_eq hr1
    rw [hq0_9, hq0_5]; simp only [Aeneas.Std.bind_ok]
    apply bind_eq_and_post; intro out1 hout1
    have hout1_c : CanonArrF out1 := array_update_allP hout0 0#usize cq0 out1 hout1
    have hl2 := line_sums_half_g_loop_1_4_rel line terms1 hline htms 1#usize 0#usize (by decide) (by decide)
      (fun it d => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2 it line terms1 d)
      (fun it d => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2 it line terms1 d)
      (fun it d => by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body
        rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
        · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
        · change (Aeneas.Std.bind (Array.index_usize terms1 1#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 0#usize) fun q1 => Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
          simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
      (fun it d => by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop2.body
        rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
        · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
        · change (Aeneas.Std.bind (Array.index_usize terms1 1#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 0#usize) fun q1 => Aeneas.Std.bind (AspisV2.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
          simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
      dd9 dd5 hrel0
    rcases hl2 with ⟨d2_9, d2_5, hd2_9, hd2_5, hr2⟩ | herr2
    · rw [hd2_9, hd2_5]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨q1, hq1_9, hq1_5, cq1⟩ := DenseDot_finish_eq hr2
      rw [hq1_9, hq1_5]; simp only [Aeneas.Std.bind_ok]
      apply bind_eq_and_post; intro out2 hout2
      have hout2_c : CanonArrF out2 := array_update_allP hout1_c 1#usize cq1 out2 hout2
      have hl3 := line_sums_half_g_loop_1_4_rel line terms1 hline htms 2#usize 1#usize (by decide) (by decide)
        (fun it d => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3 it line terms1 d)
        (fun it d => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3 it line terms1 d)
        (fun it d => by
          conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body
          rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
          · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
          · change (Aeneas.Std.bind (Array.index_usize terms1 2#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 1#usize) fun q1 => Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
            simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
        (fun it d => by
          conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop3.body
          rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
          · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
          · change (Aeneas.Std.bind (Array.index_usize terms1 2#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 1#usize) fun q1 => Aeneas.Std.bind (AspisV2.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
            simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
        dd9 dd5 hrel0
      rcases hl3 with ⟨d3_9, d3_5, hd3_9, hd3_5, hr3⟩ | herr3
      · rw [hd3_9, hd3_5]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨q2, hq2_9, hq2_5, cq2⟩ := DenseDot_finish_eq hr3
        rw [hq2_9, hq2_5]; simp only [Aeneas.Std.bind_ok]
        apply bind_eq_and_post; intro out3 hout3
        have hout3_c : CanonArrF out3 := array_update_allP hout2_c 2#usize cq2 out3 hout3
        have hl4 := line_sums_half_g_loop_1_4_rel line terms1 hline htms 3#usize 1#usize (by decide) (by decide)
          (fun it d => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4 it line terms1 d)
          (fun it d => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4 it line terms1 d)
          (fun it d => by
            conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body
            rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
            · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
            · change (Aeneas.Std.bind (Array.index_usize terms1 3#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 1#usize) fun q1 => Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
              simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
          (fun it d => by
            conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop4.body
            rw [Aeneas.Std.bind_assoc]; congr 1; funext p; rcases p with ⟨o, it1⟩; cases o
            · exact Aeneas.Std.bind_ok (ControlFlow.done d) _
            · change (Aeneas.Std.bind (Array.index_usize terms1 3#usize) fun a => Aeneas.Std.bind (Array.index_usize a _) fun q => Aeneas.Std.bind (Slice.index_usize line _) fun a1 => Aeneas.Std.bind (Array.index_usize a1 1#usize) fun q1 => Aeneas.Std.bind (AspisV2.aspis_core.field.quintic.DenseDot.push d q q1) fun d1 => Result.ok (ControlFlow.cont (it1, d1))) >>= _ = _
              simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]; rfl)
          dd9 dd5 hrel0
        rcases hl4 with ⟨d4_9, d4_5, hd4_9, hd4_5, hr4⟩ | herr4
        · rw [hd4_9, hd4_5]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨q3, hq3_9, hq3_5, cq3⟩ := DenseDot_finish_eq hr4
          rw [hq3_9, hq3_5]; simp only [Aeneas.Std.bind_ok]
          apply bind_eq_and_post; intro out4 hout4
          have hout4_c : CanonArrF out4 := array_update_allP hout3_c 3#usize cq3 out4 hout4
          have hl5 : ∃ d5_9 d5_5,
              AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 { start := 0#usize, «end» := 21#usize } w terms1 dd9 = Result.ok d5_9 ∧
              AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 { start := 0#usize, «end» := 21#usize } w terms1 dd5 = Result.ok d5_5 ∧
              DenseDotRel 21 d5_9 d5_5 := by
            have hrec : ∀ (steps : ℕ) (st : Usize) (n : ℕ) (d9 : DD9) (d5 : DD),
                st.val ≤ 21 → 21 - st.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
                ∃ d9' d5',
                  AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 { start := st, «end» := 21#usize } w terms1 d9 = Result.ok d9' ∧
                  AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5 { start := st, «end» := 21#usize } w terms1 d5 = Result.ok d5' ∧
                  DenseDotRel (n + steps) d9' d5' := by
              intro steps; induction steps with
              | zero =>
                intro st n d9 d5 hle hst _ hrel
                refine ⟨d9, d5, ?_, ?_, by simpa using hrel⟩
                · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5; rw [loop]
                  apply bind_ok_step (a := ControlFlow.done d9)
                  · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body
                    apply bind_ok_step (range_next_ge st 21#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)); rfl
                  · rfl
                · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5; rw [loop]
                  apply bind_ok_step (a := ControlFlow.done d5)
                  · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body
                    apply bind_ok_step (range_next_ge st 21#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)); rfl
                  · rfl
              | succ steps ih =>
                intro st n d9 d5 hle hst hn hrel
                obtain ⟨a, ha, _⟩ := arr_idx_ok terms1 4#usize (by decide)
                have ca : AllP CanonF a.val := array_index_allP htms 4#usize a ha
                obtain ⟨q, hq, _⟩ := arr_idx_ok a st (by change st.val < 21; omega)
                have cq : CanonF q := array_index_allP ca st q hq
                obtain ⟨q1, hq1, _⟩ := arr_idx_ok w st (by change st.val < 21; omega)
                have cq1 : CanonF q1 := array_index_allP hw st q1 hq1
                obtain ⟨d9m, d5m, hp9, hp5, hrelm⟩ := DenseDot_push_rel (by omega) hrel cq cq1
                have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 :=
                  usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
                obtain ⟨d9', d5', h9', h5', hr'⟩ := ih (Std.Usize.wrapping_add st 1#usize) (n + 1) d9m d5m
                  (by omega) (by omega) (by omega) hrelm
                refine ⟨d9', d5', ?_, ?_, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact hr'⟩
                · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5; rw [loop]
                  apply bind_ok_step (a := ControlFlow.cont ({ start := Std.Usize.wrapping_add st 1#usize, «end» := 21#usize }, d9m))
                  · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body
                    apply bind_ok_step (range_next_lt st 21#usize (by simp only [UScalar.ofNatCore_val_eq]; omega) (by decide))
                    apply bind_ok_step ha; apply bind_ok_step hq; apply bind_ok_step hq1; apply bind_ok_step hp9; rfl
                  · exact h9'
                · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5; rw [loop]
                  apply bind_ok_step (a := ControlFlow.cont ({ start := Std.Usize.wrapping_add st 1#usize, «end» := 21#usize }, d5m))
                  · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop5.body
                    apply bind_ok_step (range_next_lt st 21#usize (by simp only [UScalar.ofNatCore_val_eq]; omega) (by decide))
                    apply bind_ok_step ha; apply bind_ok_step hq; apply bind_ok_step hq1; apply bind_ok_step hp5; rfl
                  · exact h5'
            exact hrec 21 0#usize 0 dd9 dd5 (by decide) (by decide) (by decide) hrel0
          rcases hl5 with ⟨d5_9, d5_5, hd5_9, hd5_5, hr5⟩
          rw [hd5_9, hd5_5]; simp only [Aeneas.Std.bind_ok]
          obtain ⟨q4, hq4_9, hq4_5, cq4⟩ := DenseDot_finish_eq hr5
          rw [hq4_9, hq4_5]; simp only [Aeneas.Std.bind_ok]
          exact ⟨trivial, fun out hout => array_update_allP hout4_c 4#usize cq4 out hout⟩
        · rcases herr4 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
          · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
          · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩
      · rcases herr3 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
        · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
        · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩
    · rcases herr2 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
      · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
      · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩
  · rcases herr1 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩

theorem cubic_g_eq_canon (alpha : D) (h : Array D 4#usize) (ha : CanonG alpha) (hh : CanonArrG h) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.cubic_g alpha h =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.cubic_g alpha h ∧
    (∀ d, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.cubic_g alpha h = Result.ok d → CanonG d) := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.cubic_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.cubic_g
  apply bind_eq_and_post; intro d0 hd0; have cd0 := array_index_allP hh 3#usize d0 hd0
  apply bind_eq_and_post; intro d1 hd1; have cd1 := array_index_allP hh 2#usize d1 hd1
  have hm1 := Decic_mul_add_eq_canon d0 alpha d1 cd0 ha cd1
  rw [hm1.1]; apply bind_eq_and_post; intro d2 hd2
  have cd2 := hm1.2 d2 (by rw [hm1.1]; exact hd2)
  apply bind_eq_and_post; intro d3 hd3; have cd3 := array_index_allP hh 1#usize d3 hd3
  have hm2 := Decic_mul_add_eq_canon d2 alpha d3 cd2 ha cd3
  rw [hm2.1]; apply bind_eq_and_post; intro d4 hd4
  have cd4 := hm2.2 d4 (by rw [hm2.1]; exact hd4)
  apply bind_eq_and_post; intro d5 hd5; have cd5 := array_index_allP hh 0#usize d5 hd5
  have hm3 := Decic_mul_add_eq_canon d4 alpha d5 cd4 ha cd5
  exact ⟨hm3.1, fun d hd => hm3.2 d (by rw [hm3.1]; exact hd)⟩

theorem line_sums_and_cubic_g_eq_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (w : Array Q 21#usize) (line : Slice (Array Q 2#usize))
    (alpha : Array D 2#usize) (merged : Array D 4#usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo)
    (hw : CanonArrF w) (hline : AllP CanonArrF line.val)
    (ha : CanonArrG alpha) (hm : CanonArrG merged) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged ∧
    (∀ lhs1 rhs1 rhs2,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged =
        Result.ok (lhs1, rhs1, rhs2) →
      CanonG lhs1 ∧ CanonG rhs1 ∧ CanonG rhs2) := by
  let Post : (D × D × D) → Prop := fun t => CanonG t.1 ∧ CanonG t.2.1 ∧ CanonG t.2.2
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged ∧
      (∀ t, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged = Result.ok t → Post t) by
    exact ⟨h.1, fun a b c hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_and_cubic_g
  rw [eq_aspis_core_field_decic_Decic_new]
  apply bind_eq_and_post; intro a0 ha0; have ca0 := array_index_allP ha 0#usize a0 ha0
  have hc0 := cubic_g_eq_canon a0 merged ca0 hm
  rw [hc0.1]; apply bind_eq_and_post; intro lhs1 hlhs1; have clhs1 := hc0.2 lhs1 hlhs1
  have hlo := line_sums_half_g_eq_canon openings queries geo w line 0#usize hopen hgeo hw hline
  rw [hlo.1]; apply bind_eq_and_post; intro lo hlo_ok; have clo := hlo.2 lo hlo_ok
  have hhi := line_sums_half_g_eq_canon openings queries geo w line 1#usize hopen hgeo hw hline
  rw [hhi.1]; apply bind_eq_and_post; intro hi hhi_ok; have chi := hhi.2 hi hhi_ok
  apply bind_eq_and_post; intro q0 hq0; apply bind_eq_and_post; intro q1 hq1; apply bind_eq_and_post; intro d1 hd1
  apply bind_eq_and_post; intro q2 hq2; apply bind_eq_and_post; intro q3 hq3; apply bind_eq_and_post; intro d2 hd2
  apply bind_eq_and_post; intro q4 hq4; apply bind_eq_and_post; intro q5 hq5; apply bind_eq_and_post; intro d3 hd3
  apply bind_eq_and_post; intro q6 hq6; apply bind_eq_and_post; intro q7 hq7; apply bind_eq_and_post; intro d4 hd4
  apply bind_eq_and_post; intro q8 hq8; apply bind_eq_and_post; intro q9 hq9; apply bind_eq_and_post; intro d5 hd5
  have hnew : ∀ (x y : Q) (d : D), CanonF x → CanonF y → AspisV2.aspis_core.field.decic.Decic.new x y = Result.ok d → CanonG d := by
    intro x y d cx cy hd; unfold AspisV2.aspis_core.field.decic.Decic.new at hd; rw [Result.ok.injEq] at hd; subst hd; exact ⟨cx, cy⟩
  have cd1 := hnew _ _ _ (array_index_allP clo 0#usize q0 hq0) (array_index_allP chi 0#usize q1 hq1) hd1
  have cd2 := hnew _ _ _ (array_index_allP clo 1#usize q2 hq2) (array_index_allP chi 1#usize q3 hq3) hd2
  have cd3 := hnew _ _ _ (array_index_allP clo 2#usize q4 hq4) (array_index_allP chi 2#usize q5 hq5) hd3
  have cd4 := hnew _ _ _ (array_index_allP clo 3#usize q6 hq6) (array_index_allP chi 3#usize q7 hq7) hd4
  have cd5 := hnew _ _ _ (array_index_allP clo 4#usize q8 hq8) (array_index_allP chi 4#usize q9 hq9) hd5
  apply bind_eq_and_post; intro a1 ha1; have ca1 := array_index_allP ha 1#usize a1 ha1
  have harr : CanonArrG (Array.make 4#usize [d1, d2, d3, d4]) := by
    apply array_make_allP; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hc1 := cubic_g_eq_canon a1 (Array.make 4#usize [d1, d2, d3, d4]) ca1 harr
  rw [hc1.1]; apply bind_eq_and_post; intro d7 hd7; have cd7 := hc1.2 d7 hd7
  exact ⟨rfl, fun t ht => by rw [Result.ok.injEq] at ht; subst ht; exact ⟨clhs1, cd5, cd7⟩⟩

/-! ## Section 2: `finish_relation_round_g` and `final_rounds_g` -/

theorem finish_relation_round_g_eq_canon (round_bytes : Slice U8) (alpha claim : D)
    (hrb : WordsCanon round_bytes) (ha : CanonG alpha) (hc : CanonG claim) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim ∧
    (∀ acc, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim =
      Result.ok (core.result.Result.Ok acc) → CanonG acc) := by
  let Post : core.result.Result D AspisV2.aspis_r1_cost_probe.verifier.Error → Prop :=
    fun r => match r with | core.result.Result.Ok acc => CanonG acc | core.result.Result.Err _ => True
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim ∧
      (∀ r, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g round_bytes alpha claim = Result.ok r → Post r) by
    exact ⟨h.1, fun acc hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.finish_relation_round_g
  have hq_eq : AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER = AspisV2.aspis_r1_cost_probe.weights.QUARTER := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER AspisV2.aspis_r1_cost_probe.weights.QUARTER; rfl
  have hq_lt : AspisV2.aspis_r1_cost_probe.weights.QUARTER.val < 2147483647 := by
    unfold AspisV2.aspis_r1_cost_probe.weights.QUARTER; decide
  rw [eq_aspis_r1_cost_probe_f5w24_weights_field_g, hq_eq]
  apply bind_eq_and_post; intro c0 hc0; have cc0 := field_g_canon_of_words hrb 0#usize c0 hc0
  apply bind_eq_and_post; intro c1 hc1; have cc1 := field_g_canon_of_words hrb 1#usize c1 hc1
  apply bind_eq_and_post; intro c2 hc2; have cc2 := field_g_canon_of_words hrb 2#usize c2 hc2
  apply bind_eq_and_post; intro c3 hc3; have cc3 := field_g_canon_of_words hrb 3#usize c3 hc3
  have hmulq := Decic_mul_m31_eq_canon claim AspisV2.aspis_r1_cost_probe.weights.QUARTER hc hq_lt
  rw [hmulq.1]; apply bind_eq_and_post; intro d hd; have cd := hmulq.2 d (by rw [hmulq.1]; exact hd)
  have hsub := Decic_sub_eq_canon d c0 cd cc0
  rw [hsub.1]; apply bind_eq_and_post; intro c4 hc4; have cc4 := hsub.2 c4 (by rw [hsub.1]; exact hc4)
  apply bind_eq_and_post; intro c5 hc5; have cc5 := field_g_canon_of_words hrb 4#usize c5 hc5
  apply bind_eq_and_post; intro c6 hc6; have cc6 := field_g_canon_of_words hrb 5#usize c6 hc6
  have hm1 := Decic_mul_add_eq_canon c6 alpha c5 cc6 ha cc5
  rw [hm1.1]; apply bind_eq_and_post; intro d1 hd1; have cd1 := hm1.2 d1 (by rw [hm1.1]; exact hd1)
  have hm2 := Decic_mul_add_eq_canon d1 alpha c4 cd1 ha cc4
  rw [hm2.1]; apply bind_eq_and_post; intro d2 hd2; have cd2 := hm2.2 d2 (by rw [hm2.1]; exact hd2)
  have hm3 := Decic_mul_add_eq_canon d2 alpha c3 cd2 ha cc3
  rw [hm3.1]; apply bind_eq_and_post; intro d3 hd3; have cd3 := hm3.2 d3 (by rw [hm3.1]; exact hd3)
  have hm4 := Decic_mul_add_eq_canon d3 alpha c2 cd3 ha cc2
  rw [hm4.1]; apply bind_eq_and_post; intro d4 hd4; have cd4 := hm4.2 d4 (by rw [hm4.1]; exact hd4)
  have hm5 := Decic_mul_add_eq_canon d4 alpha c1 cd4 ha cc1
  rw [hm5.1]; apply bind_eq_and_post; intro d5 hd5; have cd5 := hm5.2 d5 (by rw [hm5.1]; exact hd5)
  have hm6 := Decic_mul_add_eq_canon d5 alpha c0 cd5 ha cc0
  rw [hm6.1]; apply bind_eq_and_post; intro acc hacc; have cacc := hm6.2 acc (by rw [hm6.1]; exact hacc)
  exact ⟨rfl, fun r hr => by rw [Result.ok.injEq] at hr; subst hr; exact cacc⟩

private theorem final_rounds_g_loop_eq_canon {H : Type} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (certificate : Slice U8) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize) (t : AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5 H)
      (current : D) (r : Array Q 6#usize),
      iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 6 → iter.«end».val - iter.start.val = steps →
      CanonG current → CanonArrF r →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r = Result.ok res →
        match res.1 with | core.result.Result.Ok (cur, r1) => CanonG cur ∧ CanonArrF r1 | core.result.Result.Err _ => True) := by
  have hunfold_p : ∀ iter t current r,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body inst certificate iter t current r >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', t', c', r') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst it' t' certificate c' r'
        | ControlFlow.done x => Result.ok x) := by
    intro iter t current r
    conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ iter t current r,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r =
      (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body inst certificate iter t current r >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', t', c', r') =>
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst it' t' certificate c' r'
        | ControlFlow.done x => Result.ok x) := by
    intro iter t current r
    conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro iter t current r hle hen hst hc hr
    have hL : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r =
        Result.ok (core.result.Result.Ok (current, r), t) := by
      rw [hunfold_p]; apply bind_tc_ok_step (a := ControlFlow.done (core.result.Result.Ok (current, r), t))
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    have hR : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop inst iter t certificate current r =
        Result.ok (core.result.Result.Ok (current, r), t) := by
      rw [hunfold_o]; apply bind_tc_ok_step (a := ControlFlow.done (core.result.Result.Ok (current, r), t))
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    rw [hL, hR]; exact ⟨rfl, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; exact ⟨hc, hr⟩⟩
  | succ steps ih =>
    intro iter t current r hle hen hst hc hr
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g_loop.body
    rw [range_next_lt iter.start iter.«end» (by omega) (by omega),
      eq_aspis_core_field_decic_Decic_from_le_bytes, eq_aspis_r1_cost_probe_f5w24_one_tx_ROW_ROUND,
      eq_aspis_r1_cost_probe_f5w24_verify_TranscriptF5_scalar_f]
    simp only [Aeneas.Std.bind_ok]
    change ((Aeneas.Std.lift (Std.Usize.wrapping_mul 80#usize iter.start) >>= _) >>= _) =
      ((Aeneas.Std.lift (Std.Usize.wrapping_mul 80#usize iter.start) >>= _) >>= _) ∧
      (∀ res, ((Aeneas.Std.lift (Std.Usize.wrapping_mul 80#usize iter.start) >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_lift_eq_post; intro _ _; apply bind_eq_and_post; intro bytes _
    apply bind_eq_and_post; intro s _; apply bind_eq_and_post; intro o1 ho1
    cases o1 with
    | none =>
      simp only [Aeneas.Std.bind_tc_ok]
      exact ⟨trivial, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; trivial⟩
    | some v =>
      have cv : CanonG v := Decic_from_le_bytes_canon s v ho1
      simp only [bind_assoc_local]
      apply bind_eq_and_post; intro s1 _; apply bind_eq_and_post; intro o2 ho2
      cases o2 with
      | none =>
        simp only [Aeneas.Std.bind_tc_ok]
        exact ⟨trivial, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; trivial⟩
      | some v1 =>
        have cv1 : CanonG v1 := Decic_from_le_bytes_canon s1 v1 ho2
        simp only [bind_assoc_local]
        apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
        apply bind_eq_and_post; intro qt hqt; rcases qt with ⟨q, t1⟩
        have cq : CanonF q := TranscriptF5_scalar_f_canon inst t _ bytes false (q, t1) hqt
        change ((Array.update r iter.start q >>= _) >>= _) =
          ((Array.update r iter.start q >>= _) >>= _) ∧
          (∀ res, ((Array.update r iter.start q >>= _) >>= _) = Result.ok res → _)
        simp only [bind_assoc_tc, bind_assoc_local]
        apply bind_eq_and_post; intro r1 hr1
        have cr1 : CanonArrF r1 := array_update_allP hr iter.start cq r1 hr1
        have hsub0 := Decic_sub_eq_canon current v hc cv
        rw [hsub0.1]; apply bind_eq_and_post; intro d hd
        have cd : CanonG d := hsub0.2 d (by rw [hsub0.1]; exact hd)
        have hsub1 := Decic_sub_eq_canon d v cd cv
        rw [hsub1.1]; apply bind_eq_and_post; intro d1 hd1
        have cd1 : CanonG d1 := hsub1.2 d1 (by rw [hsub1.1]; exact hd1)
        have hsub2 := Decic_sub_eq_canon d1 v1 cd1 cv1
        rw [hsub2.1]; apply bind_eq_and_post; intro c1 hc1
        have cc1 : CanonG c1 := hsub2.2 c1 (by rw [hsub2.1]; exact hc1)
        apply bind_eq_and_post; intro q1 hq1; have cq1 : CanonF q1 := array_index_allP cr1 iter.start q1 hq1
        have hm1 := Decic_mul_f_add_eq_canon v1 q1 c1 cv1 cq1 cc1
        rw [hm1.1]; apply bind_eq_and_post; intro d2 hd2
        have cd2 := hm1.2 d2 (by rw [hm1.1]; exact hd2)
        have hm2 := Decic_mul_f_add_eq_canon d2 q1 v cd2 cq1 cv
        rw [hm2.1]; apply bind_eq_and_post; intro current1 hcur1
        have ccur1 := hm2.2 current1 (by rw [hm2.1]; exact hcur1)
        simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
        have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
          usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        exact ih _ t1 current1 r1 (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega) ccur1 cr1

theorem final_rounds_g_eq_canon {H : Type} (inst : AspisV2.aspis_core.digest.Digest32 H)
    (t : AspisV2.aspis_r1_cost_probe.f5w24_verify.TranscriptF5 H) (certificate : Slice U8) (start : D)
    (hstart : CanonG start) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g inst t certificate start =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g inst t certificate start ∧
    (∀ cur r t1, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g inst t certificate start =
      Result.ok (core.result.Result.Ok (cur, r), t1) → CanonG cur ∧ CanonArrF r) := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_rounds_g
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  have hr0 : CanonArrF (Array.repeat 6#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) :=
    array_repeat_allP 6#usize Quintic_ZERO_canon
  have hl := final_rounds_g_loop_eq_canon inst certificate 6 { start := 0#usize, «end» := 6#usize } t start _
    (by decide) (by decide) (by decide) hstart hr0
  exact ⟨hl.1, fun cur r t1 hok => hl.2 _ hok⟩

/-! ## Section 3: `equality_tables_f5`, `final_message_at_g`, `query_weight_mle_pairs_f5` -/

private theorem array_from_fn_3_eq_allP {α F : Type}
    (inst9 inst5 : core.ops.function.FnMut F Usize α) (f : F) (P : α → Prop)
    (hcall : ∀ (i : Usize), i.val < 3 →
      ∃ x, inst9.call_mut f i = Result.ok (x, f) ∧ inst5.call_mut f i = Result.ok (x, f) ∧ P x) :
    ∃ (arr : Array α 3#usize), core.array.from_fn 3#usize inst9 f = Result.ok arr ∧
      core.array.from_fn 3#usize inst5 f = Result.ok arr ∧
      AllP P arr.val := by
  obtain ⟨x0, h09, h05, p0⟩ := hcall 0#usize (by decide)
  obtain ⟨x1, h19, h15, p1⟩ := hcall 1#usize (by decide)
  obtain ⟨x2, h29, h25, p2⟩ := hcall 2#usize (by decide)
  have hspec9 := core.array.from_fn.spec_stateless 3#usize inst9 f
    (post := fun i p => p.2 = f ∧ (i = 0 → p.1 = x0) ∧ (i = 1 → p.1 = x1) ∧ (i = 2 → p.1 = x2))
    (by
      intro i hi
      rcases hv : i.val with _ | _ | _ | k
      · have hi0 : i = 0#usize := UScalar.val_eq_imp i 0#usize (by rw [hv]; rfl)
        subst hi0; rw [h09, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
      · have hi1 : i = 1#usize := UScalar.val_eq_imp i 1#usize (by rw [hv]; rfl)
        subst hi1; rw [h19, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun h => by simp at h, fun _ => rfl, fun h => by simp at h⟩
      · have hi2 : i = 2#usize := UScalar.val_eq_imp i 2#usize (by rw [hv]; rfl)
        subst hi2; rw [h29, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩
      · change i.val < 3 at hi; omega)
    (fun _ _ hp => hp.1)
  have hspec5 := core.array.from_fn.spec_stateless 3#usize inst5 f
    (post := fun i p => p.2 = f ∧ (i = 0 → p.1 = x0) ∧ (i = 1 → p.1 = x1) ∧ (i = 2 → p.1 = x2))
    (by
      intro i hi
      rcases hv : i.val with _ | _ | _ | k
      · have hi0 : i = 0#usize := UScalar.val_eq_imp i 0#usize (by rw [hv]; rfl)
        subst hi0; rw [h05, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun _ => rfl, fun h => by simp at h, fun h => by simp at h⟩
      · have hi1 : i = 1#usize := UScalar.val_eq_imp i 1#usize (by rw [hv]; rfl)
        subst hi1; rw [h15, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun h => by simp at h, fun _ => rfl, fun h => by simp at h⟩
      · have hi2 : i = 2#usize := UScalar.val_eq_imp i 2#usize (by rw [hv]; rfl)
        subst hi2; rw [h25, Aeneas.Std.WP.spec_ok]; exact ⟨rfl, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩
      · change i.val < 3 at hi; omega)
    (fun _ _ hp => hp.1)
  cases h9 : core.array.from_fn 3#usize inst9 f with
  | vis e _ => rw [h9] at hspec9; cases e; simp at hspec9
  | div => rw [h9] at hspec9; simp [Aeneas.Std.WP.spec_div] at hspec9
  | ret a9 =>
    rw [h9, Aeneas.Std.WP.spec_ok] at hspec9
    cases h5 : core.array.from_fn 3#usize inst5 f with
    | vis e _ => rw [h5] at hspec5; cases e; simp at hspec5
    | div => rw [h5] at hspec5; simp [Aeneas.Std.WP.spec_div] at hspec5
    | ret a5 =>
      rw [h5, Aeneas.Std.WP.spec_ok] at hspec5
      have heq_val : a9.val = a5.val := by
        apply List.ext_getElem (by rw [a9.property, a5.property])
        intro i hi1 hi2
        have g9 := hspec9 i hi1
        have g5 := hspec5 i hi2
        have hi3 : i < 3 := by rw [a9.property] at hi1; exact hi1
        rcases i with _ | _ | _ | k
        · exact (g9.2.1 rfl).trans (g5.2.1 rfl).symm
        · exact (g9.2.2.1 rfl).trans (g5.2.2.1 rfl).symm
        · exact (g9.2.2.2 rfl).trans (g5.2.2.2 rfl).symm
        · omega
      have heq : a9 = a5 := by
        have hln : ∀ {n : ℕ} (l1 l2 : Data.ListN.ListN α n), l1.toList = l2.toList → l1 = l2 := by
          intro n; induction n with
          | zero => intro l1 l2 _; cases l1; cases l2; rfl
          | succ n ih => intro l1 l2 h; cases l1; cases l2; simp only [Data.ListN.ListN.toList, List.cons.injEq] at h; rw [h.1, ih _ _ h.2]
        rcases a9 with ⟨l9⟩; rcases a5 with ⟨l5⟩; have hl := hln l9 l5 heq_val; subst hl; rfl
      subst heq
      refine ⟨a9, rfl, rfl, ?_⟩
      rw [allP_iff_getElem?]; intro i x hx
      have hi : i < a9.val.length := (List.getElem?_eq_some_iff.mp hx).1
      have hi3 : i < 3 := by rw [a9.property] at hi; exact hi
      have gi := hspec9 i hi
      have hxe : a9.val[i]'hi = x := by rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx; exact hx
      rw [← hxe]
      rcases i with _ | _ | _ | k
      · have h0 : a9.val[0]'hi = x0 := gi.2.1 rfl; rw [h0]; exact p0
      · have h1 : a9.val[1]'hi = x1 := gi.2.2.1 rfl; rw [h1]; exact p1
      · have h2 : a9.val[2]'hi = x2 := gi.2.2.2 rfl; rw [h2]; exact p2
      · omega

private def PrefixCanon (k : ℕ) (v : alloc.vec.Vec Q) : Prop :=
  v.val.length = 64 ∧ ∀ i < k, ∀ q, v.val[i]? = some q → CanonF q

private theorem vec_index_prefix {v : alloc.vec.Vec Q} {k : ℕ} (hp : PrefixCanon k v)
    (i : Usize) (hi : i.val < k) (q : Q)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) v i = Result.ok q) :
    CanonF q := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, Slice.index_usize] at h
  cases hg : v.val[i.val]? with
  | none =>
    have hg' : v.slice[i]? = none := hg
    rw [hg'] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  | some x =>
    have hg' : v.slice[i]? = some x := hg
    rw [hg', Result.ok.injEq] at h; subst h; exact hp.2 i.val hi x hg

private theorem equality_tables_loop0_loop0_eq_canon (n : Usize) (hn32 : n.val ≤ 32)
    (pr9 : Prep9) (pr5 : Prep) (hpr : V2.NKRefine.CrateFieldBridge.PreparedRel pr9 pr5) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize) (eq : alloc.vec.Vec Q),
      iter.start.val ≤ iter.«end».val → iter.«end».val = n.val → iter.«end».val - iter.start.val = steps →
      PrefixCanon (n.val + iter.start.val) eq →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr9 =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr5 ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr5 = Result.ok res →
        PrefixCanon (2 * n.val) res) := by
  have hunfold_p : ∀ iter eq,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr9 =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body n pr9 iter eq >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', eq') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 it' eq' n pr9
        | ControlFlow.done x => Result.ok x) := by
    intro iter eq; conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ iter eq,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr5 =
      (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body n pr5 iter eq >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', eq') =>
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 it' eq' n pr5
        | ControlFlow.done x => Result.ok x) := by
    intro iter eq; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro iter eq hle hen hst heq
    have hL : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr9 = Result.ok eq := by
      rw [hunfold_p]; apply bind_tc_ok_step (a := ControlFlow.done eq)
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    have hR : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0 iter eq n pr5 = Result.ok eq := by
      rw [hunfold_o]; apply bind_tc_ok_step (a := ControlFlow.done eq)
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    rw [hL, hR]; exact ⟨rfl, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; rw [show 2 * n.val = n.val + iter.start.val by omega]; exact heq⟩
  | succ steps ih =>
    intro iter eq hle hen hst heq
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0_loop0.body
    rw [range_next_lt iter.start iter.«end» (by omega) (by omega)]
    simp only [Aeneas.Std.bind_ok]
    change ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) eq iter.start >>= _) >>= _) =
      ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) eq iter.start >>= _) >>= _) ∧
      (∀ res, ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) eq iter.start >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    apply bind_eq_and_post; intro q hq; have cq := vec_index_prefix heq iter.start (by omega) q hq
    have hm := Prepared_mul_eq_canon_rel pr9 pr5 q hpr cq
    rw [hm.1]; apply bind_eq_and_post; intro high hhigh; have chigh := hm.2 high (by rw [hm.1]; exact hhigh)
    apply bind_lift_eq_post; intro i hi_eq
    have hi_v : i.val = iter.start.val + n.val := by rw [hi_eq]; exact usize_add_val iter.start n (by omega)
    apply bind_eq_and_post; intro p1 hp1; rcases p1 with ⟨_, bk1⟩
    have hset1 := vec_index_mut_set hp1
    have heq1 : PrefixCanon (n.val + iter.start.val + 1) (bk1 high) := by
      refine ⟨by rw [hset1.2.2 high, List.length_set, heq.1], fun j hj x hx => ?_⟩
      rw [hset1.2.2 high] at hx
      by_cases hji : j = i.val
      · subst hji; rw [List.getElem?_set_self (by rw [heq.1]; omega), Option.some.injEq] at hx; subst hx; exact chigh
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hx; exact heq.2 j (by omega) x hx
    change ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) (bk1 high) iter.start >>= _) >>= _) =
      ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) (bk1 high) iter.start >>= _) >>= _) ∧
      (∀ res, ((alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) (bk1 high) iter.start >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    apply bind_eq_and_post; intro q1 hq1; have cq1 := vec_index_prefix heq1 iter.start (by omega) q1 hq1
    have hsub := Quintic_sub_eq_canon q1 high cq1 chigh
    rw [hsub.1]; apply bind_eq_and_post; intro q2 hq2
    have cq2 := hsub.2 q2 (by rw [hsub.1]; exact hq2)
    apply bind_eq_and_post; intro p2 hp2; rcases p2 with ⟨_, bk2⟩
    have hset2 := vec_index_mut_set hp2
    have heq2 : PrefixCanon (n.val + (iter.start.val + 1)) (bk2 q2) := by
      refine ⟨by rw [hset2.2.2 q2, List.length_set, heq1.1], fun j hj x hx => ?_⟩
      rw [hset2.2.2 q2] at hx
      by_cases hji : j = iter.start.val
      · subst hji; rw [List.getElem?_set_self (by rw [heq1.1]; omega), Option.some.injEq] at hx; subst hx; exact cq2
      · rw [List.getElem?_set_ne (Ne.symm hji)] at hx; exact heq1.2 j (by omega) x hx
    let nextIt : core.ops.range.Range Usize := { start := Std.Usize.wrapping_add iter.start 1#usize, «end» := iter.«end» }
    change (Result.ok (ControlFlow.cont (nextIt, bk2 q2)) >>= _) =
      (Result.ok (ControlFlow.cont (nextIt, bk2 q2)) >>= _) ∧
      (∀ res, (Result.ok (ControlFlow.cont (nextIt, bk2 q2)) >>= _) = Result.ok res → _)
    simp only [Aeneas.Std.bind_tc_ok]
    have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
      usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    exact ih nextIt (bk2 q2) (by simp [nextIt, hst1]; omega) hen (by simp [nextIt, hst1]; omega) (by simpa [nextIt, hst1] using heq2)

private theorem equality_tables_loop0_eq_canon (r : Array Q 6#usize) (hr : CanonArrF r) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize) (eq : alloc.vec.Vec Q) (n : Usize),
      iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 6 → iter.«end».val - iter.start.val = steps →
      n.val * 2 ^ steps = 64 → PrefixCanon n.val eq →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n = Result.ok res →
        AllP CanonF res.val) := by
  have hunfold_p : ∀ iter eq n,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body r iter eq n >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', eq', n') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 it' r eq' n'
        | ControlFlow.done x => Result.ok x) := by
    intro iter eq n; conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ iter eq n,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n =
      (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body r iter eq n >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', eq', n') =>
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 it' r eq' n'
        | ControlFlow.done x => Result.ok x) := by
    intro iter eq n; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro iter eq n hle hen hst hnb heq
    have hL : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n = Result.ok eq := by
      rw [hunfold_p]; apply bind_tc_ok_step (a := ControlFlow.done eq)
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    have hR : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0 iter r eq n = Result.ok eq := by
      rw [hunfold_o]; apply bind_tc_ok_step (a := ControlFlow.done eq)
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    rw [hL, hR]; refine ⟨rfl, fun res hres => ?_⟩
    rw [Result.ok.injEq] at hres; subst hres
    rw [allP_iff_getElem?]; intro k q hq
    have hk : k < eq.val.length := (List.getElem?_eq_some_iff.mp hq).1
    exact heq.2 k (by rw [heq.1] at hk; simp at hnb; omega) q hq
  | succ steps ih =>
    intro iter eq n hle hen hst hnb heq
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5_loop0.body
    rw [range_next_lt iter.start iter.«end» (by omega) (by omega)]
    simp only [Aeneas.Std.bind_ok]
    change ((Array.index_usize r iter.start >>= _) >>= _) =
      ((Array.index_usize r iter.start >>= _) >>= _) ∧
      (∀ res, ((Array.index_usize r iter.start >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    apply bind_eq_and_post; intro q hq; have cq := array_index_allP hr iter.start q hq
    obtain ⟨pr9, pr5, hpr9, hpr5, hpr_rel⟩ := Prepared_new_rel_canon q cq
    rw [hpr9, hpr5]; simp only [Aeneas.Std.bind_tc_ok]
    have hn32 : n.val ≤ 32 := by
      have hpow : 2 ≤ 2 ^ (steps + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := steps); omega
      nlinarith
    have hinner := equality_tables_loop0_loop0_eq_canon n hn32 pr9 pr5 hpr_rel n.val { start := 0#usize, «end» := n } eq
      (by simp) rfl (by simp) (by simpa using heq)
    rw [hinner.1]; apply bind_eq_and_post; intro eq1 heq1; have ceq1 := hinner.2 eq1 heq1
    apply bind_lift_eq_post; intro n1 hn1
    have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
      usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have hn1_v : n1.val = n.val * 2 := by
      rw [hn1]; exact usize_mul_val n 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    exact ih _ eq1 n1 (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega)
      (by rw [hn1_v]; rw [Nat.pow_succ] at hnb; linarith) (by rw [hn1_v, Nat.mul_comm]; exact ceq1)

private theorem Quintic_sub_ok_canon (a b : Q) (ha : CanonF a) (hb : CanonF b) :
    ∃ c, AspisV2.aspis_core.field.quintic.Quintic.sub a b = Result.ok c ∧ CanonF c := by
  have hloop : ∀ (steps : ℕ) (out : Array Std.U32 5#usize) (i : Usize),
      i.val ≤ 5 → 5 - i.val = steps →
      ∃ out', AspisV2.aspis_core.field.quintic.Quintic.sub_loop a b out i = Result.ok out' := by
    intro steps; induction steps with
    | zero =>
      intro out i hle hst
      have hge : ¬ i < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨out, ?_⟩
      conv => lhs; unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop; rw [loop]
      simp only [AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro out i hle hst
      have hlt : i < 5#usize := by change i.val < 5; omega
      obtain ⟨ai, hai, _⟩ := arr_idx_ok a i hlt
      obtain ⟨bi, hbi, _⟩ := arr_idx_ok b i hlt
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      by_cases hge : ai >= bi
      · obtain ⟨o1, ho1, _, _⟩ := arr_update_ok out i (Std.U32.wrapping_sub ai bi) hlt
        obtain ⟨out', hout'⟩ := ih o1 (Std.Usize.wrapping_add i 1#usize) (by omega) (by omega)
        refine ⟨out', ?_⟩
        conv => lhs; unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body
        simp only [hlt, ↓reduceIte, hai, hbi, hge, Aeneas.Std.lift, Aeneas.Std.bind_ok, ho1]; exact hout'
      · obtain ⟨o1, ho1, _, _⟩ := arr_update_ok out i
          (Std.U32.wrapping_add ai (Std.U32.wrapping_sub AspisV2.aspis_core.field.quintic.P_U32 bi)) hlt
        obtain ⟨out', hout'⟩ := ih o1 (Std.Usize.wrapping_add i 1#usize) (by omega) (by omega)
        refine ⟨out', ?_⟩
        conv => lhs; unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body
        simp only [hlt, ↓reduceIte, hai, hbi, hge, Aeneas.Std.lift, Aeneas.Std.bind_ok, ho1]; exact hout'
  obtain ⟨c, hc⟩ := hloop 5 (Array.repeat 5#usize 0#u32) 0#usize (by decide) (by decide)
  have hsub : AspisV2.aspis_core.field.quintic.Quintic.sub a b = Result.ok c := by
    unfold AspisV2.aspis_core.field.quintic.Quintic.sub; dsimp only; rw [hc]; simp only [Aeneas.Std.bind_ok]
  exact ⟨c, hsub, (Quintic_sub_eq_canon a b ha hb).2 c (by rw [(Quintic_sub_eq_canon a b ha hb).1]; exact hsub)⟩

theorem equality_tables_f5_eq_canon (r : Array Q 6#usize) (hr : CanonArrF r) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r ∧
    (∀ eq digits, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r =
      Result.ok (core.result.Result.Ok (eq, digits)) →
      AllP CanonF eq.val ∧ AllP CanonArrF digits.val) := by
  let Post : core.result.Result (alloc.vec.Vec Q × Array (Array Q 4#usize) 3#usize) AspisV2.aspis_r1_cost_probe.verifier.Error → Prop :=
    fun res => match res with | core.result.Result.Ok (eq, digits) => AllP CanonF eq.val ∧ AllP CanonArrF digits.val | core.result.Result.Err _ => True
  suffices h : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5 r = Result.ok res → Post res) by
    exact ⟨h.1, fun eq digits hok => h.2 _ hok⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5
  rw [eq_aspis_core_r0_heap_filled, eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_one_tx_equality_tables_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError]
  apply bind_eq_and_post; intro r1 hr1
  apply bind_eq_and_post; intro r2 hr2
  apply bind_eq_and_post; intro cf hcf
  cases cf with
  | Break res =>
    cases res with
    | Ok n => cases n
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Aeneas.Std.bind_tc_ok]
      exact ⟨trivial, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; trivial⟩
  | Continue val =>
    have hval_len : val.val.length = 64 := by
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.map_err, Aeneas.Std.bind_ok] at hr2
        rcases result_bind_ok_inv hr2 with ⟨_, _, hr2⟩; rw [Result.ok.injEq] at hr2; subst hr2
        simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      | Ok v =>
        simp only [core.result.Result.map_err, Result.ok.injEq] at hr2; subst hr2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Result.ok.injEq, core.ops.control_flow.ControlFlow.Continue.injEq] at hcf
        subst hcf
        exact filled_zero_len 64#usize v hr1
    obtain ⟨digits, hd9, hd5, hdig_c⟩ := array_from_fn_3_eq_allP
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4
      r CanonArrF (by
        intro i hi
        change i.val < 3 at hi
        have h2i : (Std.Usize.wrapping_mul 2#usize i).val = 2 * i.val :=
          usize_mul_val 2#usize i (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have h2i1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize i) 1#usize).val = 2 * i.val + 1 := by
          rw [usize_add_val _ 1#usize (by rw [h2i]; simp only [UScalar.ofNatCore_val_eq]; omega), h2i]; rfl
        obtain ⟨a, ha, _⟩ := arr_idx_ok r (Std.Usize.wrapping_mul 2#usize i) (by rw [h2i]; change _ < 6; omega)
        obtain ⟨b, hb, _⟩ := arr_idx_ok r (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize i) 1#usize) (by rw [h2i1]; change _ < 6; omega)
        have ca := array_index_allP hr _ a ha; have cb := array_index_allP hr _ b hb
        obtain ⟨ab, hab9, hab5, cab⟩ := Quintic_mul_eq_of_canon a b ca cb
        obtain ⟨q, hq, cq⟩ := Quintic_sub_ok_canon AspisV2.aspis_core.field.quintic.Quintic.ONE a Quintic_ONE_canon ca
        have hq9 := (Quintic_sub_eq_canon AspisV2.aspis_core.field.quintic.Quintic.ONE a Quintic_ONE_canon ca).1.trans hq
        obtain ⟨q1, hq1, cq1⟩ := Quintic_sub_ok_canon q b cq cb
        have hq1_9 := (Quintic_sub_eq_canon q b cq cb).1.trans hq1
        obtain ⟨q2, hq2, cq2⟩ := Quintic_add_canon q1 ab cq1 cab
        have hq2_9 := (Quintic_add_eq_canon q1 ab cq1 cab).1.trans hq2
        obtain ⟨q3, hq3, cq3⟩ := Quintic_sub_ok_canon a ab ca cab
        have hq3_9 := (Quintic_sub_eq_canon a ab ca cab).1.trans hq3
        obtain ⟨q4, hq4, cq4⟩ := Quintic_sub_ok_canon b ab cb cab
        have hq4_9 := (Quintic_sub_eq_canon b ab cb cab).1.trans hq4
        refine ⟨Array.make 4#usize [q2, q3, q4, ab], ?_, ?_, ?_⟩
        · dsimp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4]
          unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut
          rw [eq_aspis_core_field_quintic_Quintic_ONE]
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, ha, hb, hab9, hq9, hq1_9, hq2_9, hq3_9, hq4_9]
        · dsimp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4]
          unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.equality_tables_f5.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayQuintic4.call_mut
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, ha, hb, hab5, hq, hq1, hq2, hq3, hq4]
        · apply array_make_allP; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    rw [hd9, hd5]; simp only [Aeneas.Std.bind_ok]
    apply bind_eq_and_post; intro p hp; rcases p with ⟨s, bk⟩
    apply bind_eq_and_post; intro a ha; have ca : CanonArrF a := array_index_allP hdig_c 0#usize a ha
    apply bind_lift_eq_post; intro s1 hs1
    apply bind_eq_and_post; intro s2 hs2
    have hval1_c : PrefixCanon 4 (bk s2) := by
      have hs2_c : AllP CanonF s2.val ∧ s2.val.length = 4 := by
        unfold core.slice.Slice.copy_from_slice at hs2
        split_ifs at hs2
        · rw [Result.ok.injEq] at hs2; rw [← hs2, hs1]
          exact ⟨by unfold CanonArrF at ca; simpa [Array.to_slice] using ca, by simp [Array.to_slice, a.property]⟩
        · exact absurd hs2 (Ne.symm Aeneas.Std.ok_not_vis)
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hp
      split_ifs at hp
      · simp only [Aeneas.Std.bind_tc_ok, pure, Result.ok.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩
        have hval_slice_len : val.slice.val.length = 64 := hval_len
        have hlen : ({ slice := Slice.from (List.setSlice! val.slice.val 0 s2.val) (by simp [List.length_setSlice!, val.slice.property]) } : alloc.vec.Vec Q).val.length = 64 := by
          simp only [alloc.vec.Vec.val, Slice.from_val, List.length_setSlice!]; exact hval_slice_len
        refine ⟨hlen, fun k hk q hq => ?_⟩
        simp only [alloc.vec.Vec.val, Slice.from_val] at hq
        rw [List.setSlice!] at hq
        simp only [List.take_zero, List.nil_append] at hq
        have hmin : min s2.val.length (val.slice.val.length - 0) = 4 := by rw [hs2_c.2, hval_slice_len]; decide
        rw [hmin] at hq
        have hlt_take : k < (s2.val.take 4).length := by rw [List.length_take, hs2_c.2]; omega
        rw [List.getElem?_append_left hlt_take, List.getElem?_take_of_lt (by omega)] at hq
        exact (allP_iff_getElem?.mp hs2_c.1) k q hq
      · simp only [Result.fail, Aeneas.Std.bind_tc_vis] at hp; exact absurd hp (Ne.symm Aeneas.Std.ok_not_vis)
    have hl0 := equality_tables_loop0_eq_canon r hr 4 { start := 2#usize, «end» := 6#usize } (bk s2) 4#usize
      (by decide) (by decide) (by decide) (by decide) hval1_c
    rw [hl0.1]; apply bind_eq_and_post; intro eq heq
    exact ⟨rfl, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; exact ⟨hl0.2 eq heq, hdig_c⟩⟩

private theorem final_message_loop0_rel (fm : Slice U8) (eq : Array Q 64#usize)
    (hfm : WordsCanon fm) (heq : CanonArrF eq) :
    ∀ (steps : ℕ) (n : ℕ) (d9 : DD9) (d5 : DD) (j : Usize),
      j.val ≤ 64 → 64 - j.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
      (∃ d9' d5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9 j = Result.ok d9' ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5 j = Result.ok d5' ∧
        DenseDotRel (n + steps) d9' d5') ∨
      ResultErrMatch
        (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9 j)
        (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5 j) := by
  intro steps; induction steps with
  | zero =>
    intro n d9 d5 j hle hst _ hrel
    left; have hge : ¬ j < 64#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨d9, d5, ?_, ?_, by simpa using hrel⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n d9 d5 j hle hst hn hrel
    have hlt : j < 64#usize := by change j.val < 64; omega
    have hff := congrFun (congrFun eq_aspis_r1_cost_probe_f5w24_weights_field_f fm) (Std.Usize.wrapping_mul 2#usize j)
    cases hqo : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f fm (Std.Usize.wrapping_mul 2#usize j) with
    | vis e k =>
      right
      have h9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
      have h5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
      exact Or.inl ⟨e, _, _, h9, h5⟩
    | div =>
      right
      have h9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9 j = Result.div := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, Aeneas.Std.bind_div]
      have h5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5 j = Result.div := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, Aeneas.Std.bind_div]
      exact Or.inr ⟨h9, h5⟩
    | ret q =>
      have cq := field_f_canon_of_words hfm _ q hqo
      obtain ⟨q1, hq1, _⟩ := arr_idx_ok eq j hlt; have cq1 := array_index_allP heq j q1 hq1
      obtain ⟨d9m, d5m, hp9, hp5, hrelm⟩ := DenseDot_push_rel (by omega) hrel cq cq1
      have hj1 : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hs9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9 j =
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d9m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, hq1, hp9]; rfl
      have hs5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5 j =
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0 fm eq d5m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop0.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, hq1, hp5]; rfl
      rw [hs9, hs5]
      rcases ih (n + 1) d9m d5m (Std.Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega) hrelm with ⟨a, b, h1, h2, h3⟩ | herr
      · left; exact ⟨a, b, h1, h2, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact h3⟩
      · right; exact herr

private theorem final_message_loop1_rel (fm : Slice U8) (eq : Array Q 64#usize)
    (hfm : WordsCanon fm) (heq : CanonArrF eq) :
    ∀ (steps : ℕ) (n : ℕ) (d9 : DD9) (d5 : DD) (j : Usize),
      j.val ≤ 64 → 64 - j.val = steps → n + steps < 1000000 → DenseDotRel n d9 d5 →
      (∃ d9' d5',
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9 j = Result.ok d9' ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5 j = Result.ok d5' ∧
        DenseDotRel (n + steps) d9' d5') ∨
      ResultErrMatch
        (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9 j)
        (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5 j) := by
  intro steps; induction steps with
  | zero =>
    intro n d9 d5 j hle hst _ hrel
    left; have hge : ¬ j < 64#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨d9, d5, ?_, ?_, by simpa using hrel⟩
    · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
      simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro n d9 d5 j hle hst hn hrel
    have hlt : j < 64#usize := by change j.val < 64; omega
    have hff := congrFun (congrFun eq_aspis_r1_cost_probe_f5w24_weights_field_f fm) (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize j) 1#usize)
    cases hqo : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f fm (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize j) 1#usize) with
    | vis e k =>
      right
      have h9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
      have h5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5 j = Result.vis e (fun r => PEmpty.elim r) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
      exact Or.inl ⟨e, _, _, h9, h5⟩
    | div =>
      right
      have h9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9 j = Result.div := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
        dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, Aeneas.Std.bind_div]
      have h5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5 j = Result.div := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]
        dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, Aeneas.Std.bind_div]
      exact Or.inr ⟨h9, h5⟩
    | ret q =>
      have cq := field_f_canon_of_words hfm _ q hqo
      obtain ⟨q1, hq1, _⟩ := arr_idx_ok eq j hlt; have cq1 := array_index_allP heq j q1 hq1
      obtain ⟨d9m, d5m, hp9, hp5, hrelm⟩ := DenseDot_push_rel (by omega) hrel cq cq1
      have hj1 : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 := usize_add_val j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hs9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9 j =
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d9m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]; arg 1; dsimp only; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hff, hqo, hq1, hp9]; rfl
      have hs5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5 j =
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1 fm eq d5m (Std.Usize.wrapping_add j 1#usize) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1; rw [loop]; arg 1; dsimp only; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g_loop1.body
        simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok, hqo, hq1, hp5]; rfl
      rw [hs9, hs5]
      rcases ih (n + 1) d9m d5m (Std.Usize.wrapping_add j 1#usize) (by omega) (by omega) (by omega) hrelm with ⟨a, b, h1, h2, h3⟩ | herr
      · left; exact ⟨a, b, h1, h2, by rw [show n + (steps + 1) = (n + 1) + steps by omega]; exact h3⟩
      · right; exact herr

theorem final_message_at_g_eq_canon (final_message : Slice U8) (eq : Array Q 64#usize)
    (hfm : WordsCanon final_message) (heq : CanonArrF eq) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g final_message eq =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g final_message eq ∧
    (∀ d, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g final_message eq = Result.ok d → CanonG d) := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.final_message_at_g
  rw [eq_aspis_core_field_decic_Decic_new]
  obtain ⟨dd9, dd5, hdd9, hdd5, hrel0⟩ := DenseDot_new_rel
  rw [hdd9, hdd5]; simp only [Aeneas.Std.bind_ok]
  rcases final_message_loop0_rel final_message eq hfm heq 64 0 dd9 dd5 0#usize (by decide) (by decide) (by decide) hrel0 with ⟨d0_9, d0_5, h0_9, h0_5, hr0⟩ | herr0
  · rw [h0_9, h0_5]; simp only [Aeneas.Std.bind_ok]
    obtain ⟨lo, hlo9, hlo5, clo⟩ := DenseDot_finish_eq hr0
    rw [hlo9, hlo5]; simp only [Aeneas.Std.bind_ok]
    rcases final_message_loop1_rel final_message eq hfm heq 64 0 dd9 dd5 0#usize (by decide) (by decide) (by decide) hrel0 with ⟨d1_9, d1_5, h1_9, h1_5, hr1⟩ | herr1
    · rw [h1_9, h1_5]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨hi, hhi9, hhi5, chi⟩ := DenseDot_finish_eq hr1
      rw [hhi9, hhi5]; simp only [Aeneas.Std.bind_ok]
      unfold AspisV2.aspis_core.field.decic.Decic.new
      exact ⟨trivial, fun d hd => by rw [Result.ok.injEq] at hd; subst hd; exact ⟨clo, chi⟩⟩
    · rcases herr1 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
      · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
      · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩
  · rcases herr0 with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩

private theorem qwm_loop0_loop0_eq_canon (pairs : Array (Array (Array Std.U64 5#usize) 3#usize) 3#usize) :
    ∀ (steps : ℕ) (iter : core.ops.range.Range Usize) (node : M31) (product : Q),
      iter.start.val ≤ iter.«end».val → iter.«end».val ≤ 3 → iter.«end».val - iter.start.val = steps →
      node.val < 2147483647 → CanonF product →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE iter pairs node product =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 iter pairs node product ∧
      (∀ res, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 iter pairs node product =
        Result.ok res → CanonF res) := by
  have hone_lt : AspisV2.aspis_core.field.M31.ONE.val < 2147483647 := by
    unfold AspisV2.aspis_core.field.M31.ONE; decide
  have hunfold_p : ∀ iter node product,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE iter pairs node product =
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body AspisV2.aspis_core.field.M31.ONE pairs iter node product >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', nd', pr') =>
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE it' pairs nd' pr'
        | ControlFlow.done x => Result.ok x) := by
    intro iter node product; conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  have hunfold_o : ∀ iter node product,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 iter pairs node product =
      (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body pairs iter node product >>= fun cf =>
        match cf with
        | ControlFlow.cont (it', nd', pr') =>
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 it' pairs nd' pr'
        | ControlFlow.done x => Result.ok x) := by
    intro iter node product; conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0; rw [loop]
    congr 1; funext r; cases r <;> rfl
  intro steps; induction steps with
  | zero =>
    intro iter node product hle hen hst _ hprod
    have hL : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE iter pairs node product = Result.ok product := by
      rw [hunfold_p]; apply bind_tc_ok_step (a := ControlFlow.done product)
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    have hR : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 iter pairs node product = Result.ok product := by
      rw [hunfold_o]; apply bind_tc_ok_step (a := ControlFlow.done product)
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body
        apply bind_ok_step (range_next_ge iter.start iter.«end» (by omega)); rfl
      · rfl
    rw [hL, hR]; exact ⟨rfl, fun res hres => by rw [Result.ok.injEq] at hres; subst hres; exact hprod⟩
  | succ steps ih =>
    intro iter node product hle hen hst hnode hprod
    rw [hunfold_p, hunfold_o]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0.body
    rw [range_next_lt iter.start iter.«end» (by omega) (by omega), eq_foldpin_M31_mul, eq_pin9_red_u64]
    simp only [Aeneas.Std.bind_ok]
    change ((AspisV2Pin8.aspis_core.field.M31.sub node AspisV2.aspis_core.field.M31.ONE >>= _) >>= _) =
      ((AspisV2.aspis_core.field.M31.sub node AspisV2.aspis_core.field.M31.ONE >>= _) >>= _) ∧
      (∀ res, ((AspisV2.aspis_core.field.M31.sub node AspisV2.aspis_core.field.M31.ONE >>= _) >>= _) = Result.ok res → _)
    simp only [bind_assoc_tc, bind_assoc_local]
    obtain ⟨hs0_eq, a0, ha0_9, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon node AspisV2.aspis_core.field.M31.ONE hnode hone_lt
    have ha0_5 : AspisV2.aspis_core.field.M31.sub node AspisV2.aspis_core.field.M31.ONE = Result.ok a0 := hs0_eq.symm.trans ha0_9
    obtain ⟨m1, hm1, hm1_lt⟩ := M31_mul_ok_canon node node
    obtain ⟨hd1_eq, m2, hm2_9, hm2_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_double_eq_of_canon m1 hm1_lt
    have hm2_5 : AspisV2.aspis_core.field.M31.double m1 = Result.ok m2 := hd1_eq.symm.trans hm2_9
    obtain ⟨hs1_eq, node1, hnode1_9, hnode1_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m2 AspisV2.aspis_core.field.M31.ONE hm2_lt hone_lt
    have hnode1_5 : AspisV2.aspis_core.field.M31.sub m2 AspisV2.aspis_core.field.M31.ONE = Result.ok node1 := hs1_eq.symm.trans hnode1_9
    obtain ⟨hs2_eq, a1, ha1_9, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon node1 AspisV2.aspis_core.field.M31.ONE hnode1_lt hone_lt
    have ha1_5 : AspisV2.aspis_core.field.M31.sub node1 AspisV2.aspis_core.field.M31.ONE = Result.ok a1 := hs2_eq.symm.trans ha1_9
    have hnode2 : ∃ node2,
        (if iter.start < 2#usize then do
          let m3 ← AspisV2.aspis_core.field.M31.mul node1 node1
          let m4 ← AspisV2Pin8.aspis_core.field.M31.double m3
          AspisV2Pin8.aspis_core.field.M31.sub m4 AspisV2.aspis_core.field.M31.ONE
         else Result.ok node1) = Result.ok node2 ∧
        (if iter.start < 2#usize then do
          let m3 ← AspisV2.aspis_core.field.M31.mul node1 node1
          let m4 ← AspisV2.aspis_core.field.M31.double m3
          AspisV2.aspis_core.field.M31.sub m4 AspisV2.aspis_core.field.M31.ONE
         else Result.ok node1) = Result.ok node2 ∧
        node2.val < 2147483647 := by
      split_ifs
      · obtain ⟨m3, hm3, hm3_lt⟩ := M31_mul_ok_canon node1 node1
        obtain ⟨hd2_eq, m4, hm4_9, hm4_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_double_eq_of_canon m3 hm3_lt
        have hm4_5 : AspisV2.aspis_core.field.M31.double m3 = Result.ok m4 := hd2_eq.symm.trans hm4_9
        obtain ⟨hs3_eq, nd2, hnd2_9, hnd2_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m4 AspisV2.aspis_core.field.M31.ONE hm4_lt hone_lt
        have hnd2_5 : AspisV2.aspis_core.field.M31.sub m4 AspisV2.aspis_core.field.M31.ONE = Result.ok nd2 := hs3_eq.symm.trans hnd2_9
        exact ⟨nd2, by simp only [hm3, hm4_9, hnd2_9, Aeneas.Std.bind_ok], by simp only [hm3, hm4_5, hnd2_5, Aeneas.Std.bind_ok], hnd2_lt⟩
      · exact ⟨node1, rfl, rfl, hnode1_lt⟩
    obtain ⟨node2, hnd2_9, hnd2_5, hnd2_lt⟩ := hnode2
    rw [ha0_9, ha0_5]; simp only [Aeneas.Std.bind_tc_ok]
    rw [hm1]; simp only [Aeneas.Std.bind_tc_ok]
    rw [hm2_9, hm2_5]; simp only [Aeneas.Std.bind_tc_ok]
    rw [hnode1_9, hnode1_5]; simp only [Aeneas.Std.bind_tc_ok]
    rw [ha1_9, ha1_5]; simp only [Aeneas.Std.bind_tc_ok]
    rw [hnd2_9, hnd2_5]; simp only [Aeneas.Std.bind_tc_ok]
    apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_eq_and_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro i9 hi9
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro i18 hi18
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro i27 hi27
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro i36 hi36
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro _ _; apply bind_lift_eq_post; intro _ _; apply bind_lift_eq_post; intro _ _
    apply bind_eq_and_post; intro i45 hi45
    have hfac : CanonF (Array.make 5#usize [i9, i18, i27, i36, i45]) := by
      intro k hk
      rcases k with _ | _ | _ | _ | _ | k
      · exact red_u64_pin9_canon _ i9 (by rwa [eq_pin9_red_u64])
      · exact red_u64_pin9_canon _ i18 (by rwa [eq_pin9_red_u64])
      · exact red_u64_pin9_canon _ i27 (by rwa [eq_pin9_red_u64])
      · exact red_u64_pin9_canon _ i36 (by rwa [eq_pin9_red_u64])
      · exact red_u64_pin9_canon _ i45 (by rwa [eq_pin9_red_u64])
      · omega
    have hst1 : (Std.Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 :=
      usize_add_val iter.start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    by_cases hq0 : iter.start = 0#usize
    · simp only [if_pos hq0, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      exact ih _ node2 _ (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega) hnd2_lt hfac
    · simp only [if_neg hq0, bind_assoc_local]
      have hm := Quintic_mul_eq_canon product (Array.make 5#usize [i9, i18, i27, i36, i45]) hprod hfac
      rw [hm.1]; apply bind_eq_and_post; intro prod1 hprod1
      simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
      exact ih _ node2 prod1 (by simp [hst1]; omega) (by simp; omega) (by simp [hst1]; omega) hnd2_lt (hm.2 prod1 (by rw [hm.1]; exact hprod1))

theorem query_weight_mle_pairs_f5_eq_canon
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (r : Array Q 6#usize) (digits : Array (Array Q 4#usize) 3#usize)
    (powers : Array Q 21#usize) (hp : CanonArrF powers) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 geo r digits powers =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 geo r digits powers ∧
    (∀ q, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5 geo r digits powers =
      Result.ok q → CanonF q) := by
  have hq21_9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hq21_5 : AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hcl_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayArrayU6453 := by
    rfl
  have hone_lt : AspisV2.aspis_core.field.M31.ONE.val < 2147483647 := by
    unfold AspisV2.aspis_core.field.M31.ONE; decide
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5
  rw [hcl_eq, hq21_9, hq21_5]
  apply bind_eq_and_post; intro pairs _
  obtain ⟨dd9, dd5, hdd9, hdd5, hrel0⟩ := DenseDot_new_rel
  rw [hdd9, hdd5]; simp only [Aeneas.Std.bind_ok]
  have hloop := line_sums_dot_loop_rel
    (f9 := fun it d => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 it geo powers pairs d)
    (f5 := fun it d => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 it geo powers pairs d)
    (by
      intro st en n d9 d5 hlt hen hn hrel
      have hu9 : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := st, «end» := en } geo powers pairs d9 =
          (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body geo powers pairs { start := st, «end» := en } d9 >>= fun cf =>
            match cf with
            | ControlFlow.cont (it', d') => AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 it' geo powers pairs d'
            | ControlFlow.done x => Result.ok x) := by
        conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0; rw [loop]
        congr 1; funext r; cases r <;> rfl
      have hu5 : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := st, «end» := en } geo powers pairs d5 =
          (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body geo powers pairs { start := st, «end» := en } d5 >>= fun cf =>
            match cf with
            | ControlFlow.cont (it', d') => AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 it' geo powers pairs d'
            | ControlFlow.done x => Result.ok x) := by
        conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0; rw [loop]
        congr 1; funext r; cases r <;> rfl
      have h9_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := st, «end» := en } geo powers pairs d9 =
          (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) geo.line_z st >>= fun z =>
            AspisV2.aspis_core.field.M31.mul z z >>= fun m =>
            AspisV2Pin8.aspis_core.field.M31.double m >>= fun m1 =>
            AspisV2Pin8.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE >>= fun node =>
            AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE { start := 0#usize, «end» := 3#usize } pairs node AspisV2.aspis_core.field.quintic.Quintic.ONE >>= fun prod =>
            Array.index_usize powers st >>= fun q =>
            AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 prod q >>= fun d1 =>
            AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } geo powers pairs d1) := by
        rw [hu9]
        unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body
        rw [range_next_lt st en hlt (by omega), eq_foldpin_M31_mul,
          V2.NKRefine.CrateFieldBridge.eq_crate_M31_ONE, eq_aspis_core_field_quintic_Quintic_ONE]
        simp only [Aeneas.Std.bind_ok]
        change (Aeneas.Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) geo.line_z st) fun z =>
          Aeneas.Std.bind (AspisV2.aspis_core.field.M31.mul z z) fun m =>
          Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.M31.double m) fun m1 =>
          Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE) fun node =>
          Aeneas.Std.bind (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 AspisV2.aspis_core.field.M31.ONE { start := 0#usize, «end» := 3#usize } pairs node AspisV2.aspis_core.field.quintic.Quintic.ONE) fun prod =>
          Aeneas.Std.bind (Array.index_usize powers st) fun q =>
          Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 prod q) fun d1 =>
          Result.ok (ControlFlow.cont (({ start := Std.Usize.wrapping_add st 1#usize, «end» := en } : core.ops.range.Range Usize), d1))) >>= _ = _
        simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]
      have h5_eq : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := st, «end» := en } geo powers pairs d5 =
          (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) geo.line_z st >>= fun z =>
            AspisV2.aspis_core.field.M31.mul z z >>= fun m =>
            AspisV2.aspis_core.field.M31.double m >>= fun m1 =>
            AspisV2.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE >>= fun node =>
            AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 { start := 0#usize, «end» := 3#usize } pairs node AspisV2.aspis_core.field.quintic.Quintic.ONE >>= fun prod =>
            Array.index_usize powers st >>= fun q =>
            AspisV2.aspis_core.field.quintic.DenseDot.push d5 prod q >>= fun d1 =>
            AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0 { start := Std.Usize.wrapping_add st 1#usize, «end» := en } geo powers pairs d1) := by
        rw [hu5]
        unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body
        rw [range_next_lt st en hlt (by omega)]
        simp only [Aeneas.Std.bind_ok]
        change (Aeneas.Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) geo.line_z st) fun z =>
          Aeneas.Std.bind (AspisV2.aspis_core.field.M31.mul z z) fun m =>
          Aeneas.Std.bind (AspisV2.aspis_core.field.M31.double m) fun m1 =>
          Aeneas.Std.bind (AspisV2.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE) fun node =>
          Aeneas.Std.bind (AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0 { start := 0#usize, «end» := 3#usize } pairs node AspisV2.aspis_core.field.quintic.Quintic.ONE) fun prod =>
          Aeneas.Std.bind (Array.index_usize powers st) fun q =>
          Aeneas.Std.bind (AspisV2.aspis_core.field.quintic.DenseDot.push d5 prod q) fun d1 =>
          Result.ok (ControlFlow.cont (({ start := Std.Usize.wrapping_add st 1#usize, «end» := en } : core.ops.range.Range Usize), d1))) >>= _ = _
        simp only [bind_assoc_local, Aeneas.Std.bind_tc_ok]
      rw [h9_eq, h5_eq]
      cases hz : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) geo.line_z st with
      | vis e k =>
        right
        exact Or.inl ⟨e, _, _, by simp only [Aeneas.Std.bind_tc_vis]; rfl, by simp only [Aeneas.Std.bind_tc_vis]; rfl⟩
      | div =>
        right
        exact Or.inr ⟨by simp only [Aeneas.Std.bind_tc_div], by simp only [Aeneas.Std.bind_tc_div]⟩
      | ret z =>
        simp only [Aeneas.Std.bind_tc_ok]
        obtain ⟨m, hm, hm_lt⟩ := M31_mul_ok_canon z z
        obtain ⟨hd_eq, m1, hm1_9, hm1_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_double_eq_of_canon m hm_lt
        have hm1_5 : AspisV2.aspis_core.field.M31.double m = Result.ok m1 := hd_eq.symm.trans hm1_9
        obtain ⟨hs_eq, node, hnode_9, hnode_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m1 AspisV2.aspis_core.field.M31.ONE hm1_lt hone_lt
        have hnode_5 : AspisV2.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE = Result.ok node := hs_eq.symm.trans hnode_9
        rw [hm]; simp only [Aeneas.Std.bind_tc_ok]
        rw [hm1_9, hm1_5]; simp only [Aeneas.Std.bind_tc_ok]
        rw [hnode_9, hnode_5]; simp only [Aeneas.Std.bind_tc_ok]
        have hinner := qwm_loop0_loop0_eq_canon pairs 3 { start := 0#usize, «end» := 3#usize } node
          AspisV2.aspis_core.field.quintic.Quintic.ONE (by decide) (by decide) (by decide) hnode_lt Quintic_ONE_canon
        rw [hinner.1]
        cases hpr : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0_loop0
            { start := 0#usize, «end» := 3#usize } pairs node AspisV2.aspis_core.field.quintic.Quintic.ONE with
        | vis e k =>
          right
          exact Or.inl ⟨e, _, _, by simp only [Aeneas.Std.bind_tc_vis]; rfl, by simp only [Aeneas.Std.bind_tc_vis]; rfl⟩
        | div =>
          right
          exact Or.inr ⟨by simp only [Aeneas.Std.bind_tc_div], by simp only [Aeneas.Std.bind_tc_div]⟩
        | ret prod =>
          left
          have cprod := hinner.2 prod hpr
          obtain ⟨q, hq, _⟩ := arr_idx_ok powers st (by change st.val < 21; omega)
          have cq := array_index_allP hp st q hq
          obtain ⟨d9', d5', hp9, hp5, hrel'⟩ := DenseDot_push_rel hn hrel cprod cq
          simp only [Aeneas.Std.bind_tc_ok, hq, hp9, hp5]
          exact ⟨d9', d5', rfl, rfl, hrel'⟩)
    (by
      intro st en d9 d5 hge; constructor
      · conv => lhs; unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0; rw [loop]
        apply bind_ok_step (a := ControlFlow.done d9)
        · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body
          apply bind_ok_step (range_next_ge st en hge); rfl
        · rfl
      · conv => lhs; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0; rw [loop]
        apply bind_ok_step (a := ControlFlow.done d5)
        · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.query_weight_mle_pairs_f5_loop0.body
          apply bind_ok_step (range_next_ge st en hge); rfl
        · rfl)
    21 0#usize 21#usize 0 dd9 dd5 (by decide) (by decide) (by decide) (by decide) hrel0
  rcases hloop with ⟨d9', d5', h9', h5', hrel'⟩ | herr
  · rw [h9', h5']; simp only [Aeneas.Std.bind_ok]
    obtain ⟨q, hq9, hq5, cq⟩ := DenseDot_finish_eq hrel'
    rw [hq9, hq5]; exact ⟨rfl, fun q' hq' => by rw [Result.ok.injEq] at hq'; subst hq'; exact cq⟩
  · rcases herr with ⟨e, k9, k5, h9, h5⟩ | ⟨h9, h5⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r, fun _ h => by rw [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
    · rw [h9, h5]; exact ⟨by simp only [Aeneas.Std.bind_div], fun _ h => by rw [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩

theorem eq_PaymentPublic24_encode :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode =
      AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
    AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.encode
  simp only [eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_validate,
    eq_aspis_statement_pool_v1_f5w24_types_MAGIC_TRANSFER_24,
    eq_aspis_statement_pool_v1_f5w24_types_MAGIC_WITHDRAWAL_24,
    eq_aspis_statement_poseidon24_encode_digest24_canonical]
  rfl

theorem eq_PairForestTerminalStatement24_encode_public_bytes :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes =
      AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
    AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes
  simp only [eq_PaymentPublic24_encode,
    eq_aspis_statement_pool_v1_f5w24_types_IncrementalMerkleTree24_encode,
    eq_aspis_statement_pool_v1_f5w24_types_PairVerifiedAfterstate24_encode,
    eq_aspis_statement_pool_v1_f5w24_types_PAYMENT_STATEMENT_24_BYTES,
    eq_aspis_statement_pool_v1_f5w24_types_TREE_STATE_24_BYTES]
  rfl

private theorem M31_mul_ok_canon_ev (a b : AspisV2.aspis_core.field.M31) :
    ∃ r, AspisV2.aspis_core.field.M31.mul a b = Result.ok r ∧ r.val < 2147483647 := by
  have h1 : AspisV2Pin8.aspis_core.field.M31.mul a b = AspisV2.aspis_core.field.M31.mul a b :=
    congrFun (congrFun V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_mul a) b
  rw [← h1]; unfold AspisV2Pin8.aspis_core.field.M31.mul
  rw [V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_reduce,
      V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_mul,
      V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_get]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨ma, hma, hlta, _⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 a)
  obtain ⟨mb, hmb, hltb, _⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 b)
  obtain ⟨mr, hmr, hltr, _⟩ := SolmathFields.Correct.mul_correct ma mb hlta hltb
  refine ⟨mr, ?_, hltr⟩
  simp only [hma, hmb, hmr, SolmathFields.m31.M31.get, Aeneas.Std.bind_ok]

private theorem M31_reduce_u64_ok_canon_ev (x : Std.U64) :
    ∃ r, AspisV2.aspis_core.field.M31.reduce_u64 x = Result.ok r ∧ r.val < 2147483647 := by
  have h1 : AspisV2Pin8.aspis_core.field.M31.reduce_u64 x = AspisV2.aspis_core.field.M31.reduce_u64 x :=
    congrFun V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_reduce_u64 x
  rw [← h1]; unfold AspisV2Pin8.aspis_core.field.M31.reduce_u64
  rw [V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_reduce,
      V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_get]
  obtain ⟨mr, hmr, hltr, _⟩ := SolmathFields.Correct.reduce_correct x
  refine ⟨mr, ?_, hltr⟩
  simp only [hmr, SolmathFields.m31.M31.get, Aeneas.Std.bind_ok]

private theorem eq_CM31_mul :
    AspisV2Pin8.aspis_core.field.CM31.mul = AspisV2.aspis_core.field.CM31.mul := by
  funext self rhs
  unfold AspisV2Pin8.aspis_core.field.CM31.mul AspisV2.aspis_core.field.CM31.mul
  rw [V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_mul,
    V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_reduce_u64]
  obtain ⟨m0, hm0, hm0_lt⟩ := M31_mul_ok_canon_ev self.a rhs.a
  obtain ⟨m1, hm1, hm1_lt⟩ := M31_mul_ok_canon_ev self.b rhs.b
  rw [hm0, hm1]; simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨m2, hm2, hm2_lt⟩ := M31_reduce_u64_ok_canon_ev
    (Std.U64.wrapping_mul
      (Std.U64.wrapping_add (core.convert.num.FromU64U32.from self.a) (core.convert.num.FromU64U32.from self.b))
      (Std.U64.wrapping_add (core.convert.num.FromU64U32.from rhs.a) (core.convert.num.FromU64U32.from rhs.b)))
  rw [hm2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨hs0_eq, m, hm_9, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m0 m1 hm0_lt hm1_lt
  obtain ⟨hs1_eq, m3, hm3_9, hm3_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m2 m0 hm2_lt hm0_lt
  obtain ⟨hs2_eq, m4, hm4_9, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m3 m1 hm3_lt hm1_lt
  have hm_5 := hs0_eq.symm.trans hm_9
  have hm3_5 := hs1_eq.symm.trans hm3_9
  rw [hm_9, hm_5]; simp only [Aeneas.Std.bind_ok]
  rw [hm3_9, hm3_5]; simp only [Aeneas.Std.bind_ok, hs2_eq]

private theorem bind_congr_r {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := by
  rw [funext h]

private theorem eq_fast_domain_fibre_point :
    AspisV2Pin8.aspis_r1_cost_probe.fast_domain.fibre_point =
      AspisV2.aspis_r1_cost_probe.fast_domain.fibre_point := by
  funext u
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.fibre_point
    AspisV2.aspis_r1_cost_probe.fast_domain.fibre_point
  simp only [eq_aspis_core_r0_domain_FibreIndex_get, eq_aspis_r1_cost_probe_fast_domain_TABLE_A,
    eq_aspis_r1_cost_probe_fast_domain_TABLE_B, eq_aspis_r1_cost_probe_fast_domain_table_value,
    eq_CM31_mul]

private theorem eq_fast_domain_line_node :
    AspisV2Pin8.aspis_r1_cost_probe.fast_domain.line_node =
      AspisV2.aspis_r1_cost_probe.fast_domain.line_node := by
  funext u
  have hone_lt : AspisV2.aspis_core.field.M31.ONE.val < 2147483647 := by
    unfold AspisV2.aspis_core.field.M31.ONE; decide
  unfold AspisV2Pin8.aspis_r1_cost_probe.fast_domain.line_node
    AspisV2.aspis_r1_cost_probe.fast_domain.line_node
  rw [eq_fast_domain_fibre_point, V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_mul,
    V2.NKRefine.CrateFieldBridge.eq_crate_M31_ONE]
  apply bind_congr_r; intro p
  obtain ⟨sq, hsq, hsq_lt⟩ := M31_mul_ok_canon_ev p.x p.x
  obtain ⟨hd_eq, m, hm_9, hm_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_double_eq_of_canon sq hsq_lt
  obtain ⟨hs_eq, _, _, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m AspisV2.aspis_core.field.M31.ONE hm_lt hone_lt
  have hm_5 := hd_eq.symm.trans hm_9
  rw [hsq]; simp only [Aeneas.Std.bind_ok]; rw [hm_9, hm_5]; simp only [Aeneas.Std.bind_ok, hs_eq]

private theorem eq_checked_geometry_f5_closure_3 :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call := by
  funext c tupled_args
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
  simp only [eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_3_closure_Insts_CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
    eq_aspis_core_field_P, V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_mul,
    V2.NKRefine.CrateFieldBridge.eq_crate_M31_ONE, eq_aspis_core_field_M31_Insts_CoreCmpPartialEqM31,
    Aeneas.Std.bind_ok]
  rfl

private theorem bind_congr_lr {α β : Type} {x y : Result α} {f g : α → Result β}
    (hxy : x = y) (hfg : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [hxy, funext hfg]

private theorem checked_geom_z_eq {β : Type} (line_x : AspisV2.aspis_core.field.M31)
    (k : AspisV2.aspis_core.field.M31 → Result β) :
    (AspisV2Pin8.aspis_core.field.M31.mul line_x line_x >>= fun m =>
      AspisV2Pin8.aspis_core.field.M31.double m >>= fun m1 =>
        AspisV2Pin8.aspis_core.field.M31.ONE >>= fun m2 =>
          AspisV2Pin8.aspis_core.field.M31.sub m1 m2 >>= k) =
    (AspisV2.aspis_core.field.M31.mul line_x line_x >>= fun m =>
      AspisV2.aspis_core.field.M31.double m >>= fun m1 =>
        AspisV2.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE >>= k) := by
  have hone_lt : AspisV2.aspis_core.field.M31.ONE.val < 2147483647 := by
    unfold AspisV2.aspis_core.field.M31.ONE; decide
  obtain ⟨m, hm, hm_lt⟩ := M31_mul_ok_canon_ev line_x line_x
  obtain ⟨hd_eq, m1, hm1_9, hm1_lt⟩ := V2.NKRefine.CrateFieldBridge.M31_double_eq_of_canon m hm_lt
  obtain ⟨hs_eq, z0, hz_9, _⟩ := V2.NKRefine.CrateFieldBridge.M31_sub_eq_of_canon m1 AspisV2.aspis_core.field.M31.ONE hm1_lt hone_lt
  have hm_9 : AspisV2Pin8.aspis_core.field.M31.mul line_x line_x = Result.ok m := by
    rw [V2.NKRefine.Pin9VerifierArith.eq_foldpin_M31_mul]; exact hm
  have hm1_5 := hd_eq.symm.trans hm1_9
  have hz_5 := hs_eq.symm.trans hz_9
  rw [hm_9, hm]; simp only [Aeneas.Std.bind_tc_ok]
  rw [hm1_9, hm1_5]; simp only [Aeneas.Std.bind_tc_ok]
  rw [V2.NKRefine.CrateFieldBridge.eq_crate_M31_ONE]; simp only [Aeneas.Std.bind_tc_ok]
  rw [hz_9, hz_5]

private theorem checked_geom_z_eq_std {β : Type} (line_x : AspisV2.aspis_core.field.M31)
    (k : AspisV2.aspis_core.field.M31 → Result β) :
    (Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.M31.mul line_x line_x) fun m =>
      Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.M31.double m) fun m1 =>
        Aeneas.Std.bind AspisV2Pin8.aspis_core.field.M31.ONE fun m2 =>
          Aeneas.Std.bind (AspisV2Pin8.aspis_core.field.M31.sub m1 m2) k) =
    (Aeneas.Std.bind (AspisV2.aspis_core.field.M31.mul line_x line_x) fun m =>
      Aeneas.Std.bind (AspisV2.aspis_core.field.M31.double m) fun m1 =>
        Aeneas.Std.bind (AspisV2.aspis_core.field.M31.sub m1 AspisV2.aspis_core.field.M31.ONE) k) :=
  checked_geom_z_eq line_x k

private theorem eq_checked_geometry_f5_loop_body :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body
  simp only [eq_aspis_core_r0_domain_FibreIndex_new,
    eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError,
    eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_1_Insts_CoreOpsFunctionFnOnceTupleErrorError,
    eq_aspis_r1_cost_probe_f5w24_one_tx_checked_geometry_f5_closure_2_Insts_CoreOpsFunctionFnOnceTupleErrorError,
    eq_fast_domain_fibre_point, eq_fast_domain_line_node,
    eq_checked_geometry_f5_closure_3, checked_geom_z_eq_std]
  rfl

private theorem eq_checked_geometry_f5_loop :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop := by
  funext iter queries inverses line_z
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop
  rw [eq_checked_geometry_f5_loop_body]

theorem eq_checked_geometry_f5 :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 := by
  funext queries hints
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5
  simp only [eq_aspis_r1_cost_probe_f5w24_format_GEOMETRY_BYTES,
    eq_aspis_r1_cost_probe_f5w24_format_QUERIES, eq_checked_geometry_f5_loop]

end V2.NKRefine.FoldpinVerifyHelpers
