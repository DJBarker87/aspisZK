import nkrefine.FoldpinArithExtra

/-!
# FOLDPIN Component B: `lane_vals_f` Lazy-Reduction No-Overflow and Exact Equality (`FoldpinLaneVals`)

Proves Component B for `aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f`:
1. `lane_vals_f_loop0_rel`: on canonically-scanned C1/C2 opening words (`< P`), FOLDPIN's
   `fold_m31` (`% P_U64`) produces `m0..m3` entries `< P`, while PIN-7's `fold_m31`
   produces entries `≤ P + 2 = 2147483649` congruent modulo `P`.
2. `lane_vals_f_loop1_foldpin_no_overflow`: explicit `u64` no-overflow proof for the
   4-element lazy accumulator (`(P - 1) + 4 * (P - 1)^2 = 18446744041497296910 < 2^64`)
   and the tail element `20` (`(P - 1) + (P - 1)^2 < 2^64`), computing the exact
   21-term dot product modulo `P`.
3. `lane_vals_f_eq_of_canon`: exact equality between FOLDPIN and PIN-7 `lane_vals_f`
   on canonical C1/C2 openings and canonical `circle` weights, plus canonical output.
-/

namespace V2.NKRefine.FoldpinLaneVals
open Aeneas Aeneas.Std V2.NKRefine.Pin9VerifierArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]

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

private theorem range_next_lt (st en : Usize) (hlt : st.val < en.val) (hen : en.val ≤ 21) :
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

/-- Predicate: every `Quintic` in the `4 × 21` `circle` array is canonical (`< P`). -/
def CircleCanon (circle : Array (Array AspisV2.aspis_core.field.quintic.Quintic 21#usize) 4#usize) : Prop :=
  ∀ k < 4, ∀ idx < 21, ∀ ck q,
    circle.val[k]? = some ck → ck.val[idx]? = some q → CanonF q

/-- Predicate: for each query `i1 < 21`, the 4 opening words read at `at_off + {0,1,2,3} * STRIDE`
within chunk `i1` of `openings` (stride `open_bytes`) are canonical (`< P`). -/
def LaneOpeningsCanon (STRIDE open_bytes : Usize) (openings : Slice U8) (at_off : Usize) : Prop :=
  ∀ (i1 : Usize), i1.val < 21 →
    ∀ (chunk q : Slice U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
        { start := Std.Usize.wrapping_mul i1 open_bytes,
          «end» := Std.Usize.wrapping_mul (Std.Usize.wrapping_add i1 1#usize) open_bytes } = Result.ok chunk →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) chunk
        { start := at_off,
          «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_add at_off (Std.Usize.wrapping_mul 3#usize STRIDE)) 4#usize } = Result.ok q →
      ∀ (off : Usize) (b0 b1 b2 b3 : U8),
        (off = 0#usize ∨ off = STRIDE ∨ off = Std.Usize.wrapping_mul 2#usize STRIDE ∨ off = Std.Usize.wrapping_mul 3#usize STRIDE) →
        Slice.index_usize q off = Result.ok b0 →
        Slice.index_usize q (Std.Usize.wrapping_add off 1#usize) = Result.ok b1 →
        Slice.index_usize q (Std.Usize.wrapping_add off 2#usize) = Result.ok b2 →
        Slice.index_usize q (Std.Usize.wrapping_add off 3#usize) = Result.ok b3 →
        (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647

/-- Coupling relation between FOLDPIN (`< P`) and PIN-7 (`≤ P + 2`) `m_k` arrays. -/
def LaneMRel (mn mo : Array Std.U32 21#usize) : Prop :=
  ∀ idx < 21, ∀ xn xo,
    mn.val[idx]? = some xn → mo.val[idx]? = some xo →
    xn.val < 2147483647 ∧ xo.val ≤ 2147483649 ∧ xn.val % 2147483647 = xo.val % 2147483647

private theorem fold_m31_small_rel (s : Std.U64) (hs : s.val ≤ 4 * 2147483647 - 2) :
    ∃ fn fo : Std.U64,
      AspisV2Pin8.aspis_core.field.quintic.fold_m31 s = Result.ok fn ∧
      AspisV2.aspis_core.field.quintic.fold_m31 s = Result.ok fo ∧
      (UScalar.cast .U32 fn).val < 2147483647 ∧
      (UScalar.cast .U32 fo).val ≤ 2147483649 ∧
      (UScalar.cast .U32 fn).val % 2147483647 = (UScalar.cast .U32 fo).val % 2147483647 := by
  obtain ⟨fn, hfn, fnv, fnlt⟩ := fold_m31_foldpin_ok s
  obtain ⟨fo, hfo, fov, _⟩ := fold_m31_ok s
  have hfo_le : fo.val ≤ 2147483649 := by clear fnv; omega
  have hcn : (UScalar.cast .U32 fn).val = fn.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by clear fnv fov; change fn.val < 4294967296; omega)
  have hco : (UScalar.cast .U32 fo).val = fo.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by clear fnv fov; change fo.val < 4294967296; omega)
  refine ⟨fn, fo, hfn, hfo, by clear fnv fov; omega, by clear fnv fov; omega, ?_⟩
  rw [hcn, hco, fnv, fov, mod_fold_eq, Nat.mod_mod]

private theorem bind_rel_step {α β : Type} {R : β → β → Prop} (m : Result α)
    {k1 k2 : α → Result β}
    (h : ∀ x, m = Result.ok x →
      (∃ a b, k1 x = Result.ok a ∧ k2 x = Result.ok b ∧ R a b) ∨
      (∃ e k, k1 x = Result.vis e k ∧ k2 x = Result.vis e k) ∨
      (k1 x = Result.div ∧ k2 x = Result.div)) :
    (∃ a b, (m >>= k1) = Result.ok a ∧ (m >>= k2) = Result.ok b ∧ R a b) ∨
    (∃ e k, (m >>= k1) = Result.vis e k ∧ (m >>= k2) = Result.vis e k) ∨
    ((m >>= k1) = Result.div ∧ (m >>= k2) = Result.div) := by
  cases hm : m with
  | ret x => simp only [Bind.bind, Aeneas.Std.bind_ok]; exact h x hm
  | vis e k =>
    right; left; cases e with
    | fail err =>
      refine ⟨RustEffect.Input.fail err, fun r => PEmpty.elim r, ?_, ?_⟩ <;>
        (simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r)
  | div => right; right; exact ⟨by simp only [Bind.bind, Aeneas.Std.bind_div], by simp only [Bind.bind, Aeneas.Std.bind_div]⟩

/-- Component A/B: `lane_vals_f_loop0` coupling on canonical opening words. -/
theorem lane_vals_f_loop0_rel (STRIDE open_bytes : Usize) (openings : Slice U8) (at_off : Usize)
    (hopen : LaneOpeningsCanon STRIDE open_bytes openings at_off)
    (en : Usize) (hen : en.val ≤ 21) :
    ∀ (steps : ℕ) (st : Usize)
      (m0n m1n m2n m3n m0o m1o m2o m3o : Array Std.U32 21#usize),
      st.val ≤ en.val → en.val - st.val = steps →
      LaneMRel m0n m0o → LaneMRel m1n m1o → LaneMRel m2n m2o → LaneMRel m3n m3o →
      (∃ r0n r1n r2n r3n r0o r1o r2o r3o,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.ok (r0n, r1n, r2n, r3n) ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.ok (r0o, r1o, r2o, r3o) ∧
        LaneMRel r0n r0o ∧ LaneMRel r1n r1o ∧ LaneMRel r2n r2o ∧ LaneMRel r3n r3o) ∨
      (∃ e k,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.vis e k ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.vis e k) ∨
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.div ∧
       AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.div) := by
  let R4 : ((Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize)) →
      ((Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize)) → Prop :=
    fun a b => LaneMRel a.1 b.1 ∧ LaneMRel a.2.1 b.2.1 ∧ LaneMRel a.2.2.1 b.2.2.1 ∧ LaneMRel a.2.2.2 b.2.2.2
  have hmain : ∀ (steps : ℕ) (st : Usize)
      (m0n m1n m2n m3n m0o m1o m2o m3o : Array Std.U32 21#usize),
      st.val ≤ en.val → en.val - st.val = steps →
      LaneMRel m0n m0o → LaneMRel m1n m1o → LaneMRel m2n m2o → LaneMRel m3n m3o →
      (∃ rn ro,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.ok rn ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.ok ro ∧ R4 rn ro) ∨
      (∃ e k,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.vis e k ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.vis e k) ∨
      (AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0n m1n m2n m3n = Result.div ∧
       AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes
          { start := st, «end» := en } openings at_off m0o m1o m2o m3o = Result.div) := by
    intro steps
    induction steps with
    | zero =>
      intro st m0n m1n m2n m3n m0o m1o m2o m3o hle hst h0 h1 h2 h3
      left
      have hge : en.val ≤ st.val := by omega
      refine ⟨(m0n, m1n, m2n, m3n), (m0o, m1o, m2o, m3o), ?_, ?_, h0, h1, h2, h3⟩
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0; rw [loop]
        simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body,
          range_next_ge st en hge, Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0; rw [loop]
        simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body,
          range_next_ge st en hge, Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro st m0n m1n m2n m3n m0o m1o m2o m3o hle hst h0 h1 h2 h3
      have hlt : st.val < en.val := by omega
      have hlt21 : st.val < 21 := by omega
      have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 :=
        usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hfold9 : ∀ x : (core.ops.range.Range Usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize),
          loop (fun y => match y with
            | (iter1, m01, m11, m21, m31) =>
              AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body STRIDE open_bytes openings at_off iter1 m01 m11 m21 m31) x =
          AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes x.1 openings at_off x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := fun _ => rfl
      have hfold7 : ∀ x : (core.ops.range.Range Usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize) × (Array Std.U32 21#usize),
          loop (fun y => match y with
            | (iter1, m01, m11, m21, m31) =>
              AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body STRIDE open_bytes openings at_off iter1 m01 m11 m21 m31) x =
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE open_bytes x.1 openings at_off x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := fun _ => rfl
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0
      rw [loop, loop]; dsimp only
      simp only [hfold9, hfold7]
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0.body
      rw [range_next_lt st en hlt hen, p_u64_eq]
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
      apply bind_rel_step; intro chunk hch
      apply bind_rel_step; intro q hq
      apply bind_rel_step; intro b0 hb0
      apply bind_rel_step; intro b1 hb1
      apply bind_rel_step; intro b2 hb2
      apply bind_rel_step; intro b3 hb3
      apply bind_rel_step; intro b4 hb4
      apply bind_rel_step; intro b5 hb5
      apply bind_rel_step; intro b6 hb6
      apply bind_rel_step; intro b7 hb7
      apply bind_rel_step; intro b8 hb8
      apply bind_rel_step; intro b9 hb9
      apply bind_rel_step; intro b10 hb10
      apply bind_rel_step; intro b11 hb11
      apply bind_rel_step; intro b12 hb12
      apply bind_rel_step; intro b13 hb13
      apply bind_rel_step; intro b14 hb14
      apply bind_rel_step; intro b15 hb15
      have hz1 : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := by apply UScalar.val_eq_imp; rw [usize_add_val]; rfl; decide
      have hz2 : Std.Usize.wrapping_add 0#usize 2#usize = 2#usize := by apply UScalar.val_eq_imp; rw [usize_add_val]; rfl; decide
      have hz3 : Std.Usize.wrapping_add 0#usize 3#usize = 3#usize := by apply UScalar.val_eq_imp; rw [usize_add_val]; rfl; decide
      have cv0 : (UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))).val < 2147483647 := by
        rw [U32.cast_U64_val_eq]
        exact hopen st hlt21 chunk q hch hq 0#usize b0 b1 b2 b3 (Or.inl rfl) hb0 (hz1.symm ▸ hb1) (hz2.symm ▸ hb2) (hz3.symm ▸ hb3)
      have cv1 : (UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7]))).val < 2147483647 := by
        rw [U32.cast_U64_val_eq]
        exact hopen st hlt21 chunk q hch hq STRIDE b4 b5 b6 b7 (Or.inr (Or.inl rfl)) hb4 hb5 hb6 hb7
      have cv2 : (UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b8, b9, b10, b11]))).val < 2147483647 := by
        rw [U32.cast_U64_val_eq]
        exact hopen st hlt21 chunk q hch hq _ b8 b9 b10 b11 (Or.inr (Or.inr (Or.inl rfl))) hb8 hb9 hb10 hb11
      have cv3 : (UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b12, b13, b14, b15]))).val < 2147483647 := by
        rw [U32.cast_U64_val_eq]
        exact hopen st hlt21 chunk q hch hq _ b12 b13 b14 b15 (Or.inr (Or.inr (Or.inr rfl))) hb12 hb13 hb14 hb15
      set v0 := UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]))
      set v1 := UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7]))
      set v2 := UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b8, b9, b10, b11]))
      set v3 := UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [b12, b13, b14, b15]))
      set u := Std.U64.wrapping_add v0 v1
      set w := Std.U64.wrapping_add v2 v3
      set x := Std.U64.wrapping_sub (Std.U64.wrapping_add v0 AspisV2.aspis_core.field.quintic.P_U64) v1
      set y := Std.U64.wrapping_sub (Std.U64.wrapping_add v3 AspisV2.aspis_core.field.quintic.P_U64) v2
      have hu : u.val = v0.val + v1.val := u64_add_val_of_lt v0 v1 (by omega)
      have hw : w.val = v2.val + v3.val := u64_add_val_of_lt v2 v3 (by omega)
      have hx : x.val = v0.val + 2147483647 - v1.val := by
        have h1 : (Std.U64.wrapping_add v0 AspisV2.aspis_core.field.quintic.P_U64).val = v0.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        rw [u64_sub_val_of_le _ v1 (by omega), h1]
      have hy : y.val = v3.val + 2147483647 - v2.val := by
        have h1 : (Std.U64.wrapping_add v3 AspisV2.aspis_core.field.quintic.P_U64).val = v3.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        rw [u64_sub_val_of_le _ v2 (by omega), h1]
      have h2p : (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64).val = 2 * 2147483647 := by
        rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
      have ha0 : (Std.U64.wrapping_add u w).val ≤ 4 * 2147483647 - 2 := by
        rw [u64_add_val_of_lt] <;> omega
      have ha1 : (Std.U64.wrapping_add x y).val ≤ 4 * 2147483647 - 2 := by
        rw [u64_add_val_of_lt] <;> omega
      have ha2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add u (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)) w).val ≤ 4 * 2147483647 - 2 := by
        have h1 : (Std.U64.wrapping_add u (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = u.val + 2 * 2147483647 := by
          rw [u64_add_val_of_lt, h2p]; rw [h2p]; omega
        rw [u64_sub_val_of_le _ w (by omega), h1]; omega
      have ha3 : (Std.U64.wrapping_sub (Std.U64.wrapping_add x (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)) y).val ≤ 4 * 2147483647 - 2 := by
        have h1 : (Std.U64.wrapping_add x (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = x.val + 2 * 2147483647 := by
          rw [u64_add_val_of_lt, h2p]; rw [h2p]; omega
        rw [u64_sub_val_of_le _ y (by omega), h1]; omega
      obtain ⟨f0n, f0o, hf0n, hf0o, c0n, c0o, m0eq⟩ := fold_m31_small_rel _ ha0
      obtain ⟨f1n, f1o, hf1n, hf1o, c1n, c1o, m1eq⟩ := fold_m31_small_rel _ ha1
      obtain ⟨f2n, f2o, hf2n, hf2o, c2n, c2o, m2eq⟩ := fold_m31_small_rel _ ha2
      obtain ⟨f3n, f3o, hf3n, hf3o, c3n, c3o, m3eq⟩ := fold_m31_small_rel _ ha3
      obtain ⟨m0n', hm0n', g0ns, g0nn⟩ := arr_update_ok m0n st (UScalar.cast .U32 f0n) hlt21
      obtain ⟨m1n', hm1n', g1ns, g1nn⟩ := arr_update_ok m1n st (UScalar.cast .U32 f1n) hlt21
      obtain ⟨m2n', hm2n', g2ns, g2nn⟩ := arr_update_ok m2n st (UScalar.cast .U32 f2n) hlt21
      obtain ⟨m3n', hm3n', g3ns, g3nn⟩ := arr_update_ok m3n st (UScalar.cast .U32 f3n) hlt21
      obtain ⟨m0o', hm0o', g0os, g0on⟩ := arr_update_ok m0o st (UScalar.cast .U32 f0o) hlt21
      obtain ⟨m1o', hm1o', g1os, g1on⟩ := arr_update_ok m1o st (UScalar.cast .U32 f1o) hlt21
      obtain ⟨m2o', hm2o', g2os, g2on⟩ := arr_update_ok m2o st (UScalar.cast .U32 f2o) hlt21
      obtain ⟨m3o', hm3o', g3os, g3on⟩ := arr_update_ok m3o st (UScalar.cast .U32 f3o) hlt21
      dsimp only [u, w, x, y, v0, v1, v2, v3] at hf0n hf0o hf1n hf1o hf2n hf2o hf3n hf3o
      rw [hf0n, hf0o]; simp only [Aeneas.Std.bind_ok]
      rw [hm0n', hm0o']; simp only [Aeneas.Std.bind_ok]
      rw [hf1n, hf1o]; simp only [Aeneas.Std.bind_ok]
      rw [hm1n', hm1o']; simp only [Aeneas.Std.bind_ok]
      rw [hf2n, hf2o]; simp only [Aeneas.Std.bind_ok]
      rw [hm2n', hm2o']; simp only [Aeneas.Std.bind_ok]
      rw [hf3n, hf3o]; simp only [Aeneas.Std.bind_ok]
      rw [hm3n', hm3o']; simp only [Aeneas.Std.bind_ok]
      have hupd_rel : ∀ (an ao an' ao' : Array Std.U32 21#usize) (vn vo : Std.U32),
          LaneMRel an ao →
          an'.val[st.val]? = some vn → (∀ j, j ≠ st.val → an'.val[j]? = an.val[j]?) →
          ao'.val[st.val]? = some vo → (∀ j, j ≠ st.val → ao'.val[j]? = ao.val[j]?) →
          vn.val < 2147483647 → vo.val ≤ 2147483649 → vn.val % 2147483647 = vo.val % 2147483647 →
          LaneMRel an' ao' := by
        intro an ao an' ao' vn vo hrel gns gnn gos gon hvn hvo hvm idx hidx xn xo hxn hxo
        by_cases hst_eq : idx = st.val
        · subst hst_eq; rw [gns] at hxn; rw [gos] at hxo; cases hxn; cases hxo; exact ⟨hvn, hvo, hvm⟩
        · rw [gnn idx hst_eq] at hxn; rw [gon idx hst_eq] at hxo; exact hrel idx hidx xn xo hxn hxo
      have h0' := hupd_rel m0n m0o m0n' m0o' _ _ h0 g0ns g0nn g0os g0on c0n c0o m0eq
      have h1' := hupd_rel m1n m1o m1n' m1o' _ _ h1 g1ns g1nn g1os g1on c1n c1o m1eq
      have h2' := hupd_rel m2n m2o m2n' m2o' _ _ h2 g2ns g2nn g2os g2on c2n c2o m2eq
      have h3' := hupd_rel m3n m3o m3n' m3o' _ _ h3 g3ns g3nn g3os g3on c3n c3o m3eq
      have hst1_le : (Std.Usize.wrapping_add st 1#usize).val ≤ en.val := by
        clear m0eq m1eq m2eq m3eq; omega
      have hst1_st : en.val - (Std.Usize.wrapping_add st 1#usize).val = steps := by
        clear m0eq m1eq m2eq m3eq; omega
      exact ih (Std.Usize.wrapping_add st 1#usize) m0n' m1n' m2n' m3n' m0o' m1o' m2o' m3o'
        hst1_le hst1_st h0' h1' h2' h3'
  intro steps st m0n m1n m2n m3n m0o m1o m2o m3o hle hst h0 h1 h2 h3
  rcases hmain steps st m0n m1n m2n m3n m0o m1o m2o m3o hle hst h0 h1 h2 h3 with
    ⟨⟨r0n, r1n, r2n, r3n⟩, ⟨r0o, r1o, r2o, r3o⟩, hn, ho, hr⟩ | hv | hd
  · left; exact ⟨r0n, r1n, r2n, r3n, r0o, r1o, r2o, r3o, hn, ho, hr⟩
  · right; left; exact hv
  · right; right; exact hd

/-! ### Component B: explicit no-overflow and exact 21-term dot product in `lane_vals_f_loop1` -/

/-- Mathematical 21-term dot product limb `l` over prefix `[0, n)`. -/
def laneDotPrefix (ck : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (mk : Array Std.U32 21#usize) (l n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 =>
    laneDotPrefix ck mk l k +
      ((ck.val[k]?.getD AspisV2.aspis_core.field.quintic.Quintic.ZERO).val[l]?.getD 0#u32).val *
      (mk.val[k]?.getD 0#u32).val

private theorem laneDotPrefix_mod_congr
    (ck : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (mn mo : Array Std.U32 21#usize) (hm : LaneMRel mn mo) (l : ℕ) :
    ∀ n ≤ 21, laneDotPrefix ck mn l n % 2147483647 = laneDotPrefix ck mo l n % 2147483647 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold laneDotPrefix
    have hk21 : k < 21 := by omega
    have hlt_n : k < mn.val.length := by rw [mn.property]; exact hk21
    have hlt_o : k < mo.val.length := by rw [mo.property]; exact hk21
    have hm' := hm k hk21 mn.val[k] mo.val[k] (List.getElem?_eq_getElem hlt_n) (List.getElem?_eq_getElem hlt_o)
    rw [List.getElem?_eq_getElem hlt_n, List.getElem?_eq_getElem hlt_o, Option.getD_some, Option.getD_some]
    exact add_mod_congr (ih (by omega)) (mul_mod_congr rfl hm'.2.2)

/-- Component B explicit no-overflow lemma: 4 canonical products added to a `< P` accumulator
never exceed `2^64 - 1` (`2147483646 + 4 * 2147483646^2 = 18446744041497296910 < 2^64`). -/
theorem lane_vals_f_group4_no_overflow (s p0 p1 p2 p3 : ℕ)
    (hs : s < 2147483647)
    (hp0 : p0 ≤ 4611686009837453316) (hp1 : p1 ≤ 4611686009837453316)
    (hp2 : p2 ≤ 4611686009837453316) (hp3 : p3 ≤ 4611686009837453316) :
    s + p0 + p1 + p2 + p3 ≤ 18446744041497296910 ∧
    18446744041497296910 < 18446744073709551616 := by
  omega

/-- Inner 4-element loop of FOLDPIN `lane_vals_f_loop1`: explicit no-overflow (`≤ 18446744041497296910 < 2^64`)
and exact accumulation of 4 terms into `(s0, s1, s2, s3, s4)`. -/
theorem lane_vals_f_loop1_inner4_spec
    (ck : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (mk : Array Std.U32 21#usize)
    (hck : ∀ idx < 21, ∀ q, ck.val[idx]? = some q → CanonF q)
    (hmk : ∀ idx < 21, ∀ m, mk.val[idx]? = some m → m.val < 2147483647)
    (group : Usize) (hg : group.val < 5) :
    ∀ (steps : ℕ) (j : Usize) (s0 s1 s2 s3 s4 : Std.U64),
      j.val ≤ 4 → 4 - j.val = steps →
      s0.val ≤ 2147483646 + j.val * 4611686009837453316 →
      s1.val ≤ 2147483646 + j.val * 4611686009837453316 →
      s2.val ≤ 2147483646 + j.val * 4611686009837453316 →
      s3.val ≤ 2147483646 + j.val * 4611686009837453316 →
      s4.val ≤ 2147483646 + j.val * 4611686009837453316 →
      s0.val % 2147483647 = laneDotPrefix ck mk 0 (4 * group.val + j.val) % 2147483647 →
      s1.val % 2147483647 = laneDotPrefix ck mk 1 (4 * group.val + j.val) % 2147483647 →
      s2.val % 2147483647 = laneDotPrefix ck mk 2 (4 * group.val + j.val) % 2147483647 →
      s3.val % 2147483647 = laneDotPrefix ck mk 3 (4 * group.val + j.val) % 2147483647 →
      s4.val % 2147483647 = laneDotPrefix ck mk 4 (4 * group.val + j.val) % 2147483647 →
      ∃ r0 r1 r2 r3 r4 : Std.U64,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0 ck mk s0 s1 s2 s3 s4 group j =
          Result.ok (r0, r1, r2, r3, r4) ∧
        r0.val ≤ 18446744041497296910 ∧ r1.val ≤ 18446744041497296910 ∧
        r2.val ≤ 18446744041497296910 ∧ r3.val ≤ 18446744041497296910 ∧
        r4.val ≤ 18446744041497296910 ∧
        r0.val % 2147483647 = laneDotPrefix ck mk 0 (4 * group.val + 4) % 2147483647 ∧
        r1.val % 2147483647 = laneDotPrefix ck mk 1 (4 * group.val + 4) % 2147483647 ∧
        r2.val % 2147483647 = laneDotPrefix ck mk 2 (4 * group.val + 4) % 2147483647 ∧
        r3.val % 2147483647 = laneDotPrefix ck mk 3 (4 * group.val + 4) % 2147483647 ∧
        r4.val % 2147483647 = laneDotPrefix ck mk 4 (4 * group.val + 4) % 2147483647 := by
  intro steps
  induction steps with
  | zero =>
    intro j s0 s1 s2 s3 s4 hj_le hj b0 b1 b2 b3 b4 m0 m1 m2 m3 m4
    have hj4 : j.val = 4 := by clear m0 m1 m2 m3 m4; omega
    have hge : ¬ j < 4#usize := Nat.not_lt.mpr (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨s0, s1, s2, s3, s4, ?_,
      by clear m0 m1 m2 m3 m4; omega, by clear m0 m1 m2 m3 m4; omega,
      by clear m0 m1 m2 m3 m4; omega, by clear m0 m1 m2 m3 m4; omega,
      by clear m0 m1 m2 m3 m4; omega,
      hj4 ▸ m0, hj4 ▸ m1, hj4 ▸ m2, hj4 ▸ m3, hj4 ▸ m4⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0; rw [loop]
    simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0.body,
      hge, ↓reduceIte, Aeneas.Std.bind_ok]
  | succ steps ih =>
    intro j s0 s1 s2 s3 s4 hj_le hj b0 b1 b2 b3 b4 m0 m1 m2 m3 m4
    have hj4 : j.val < 4 := by clear m0 m1 m2 m3 m4; omega
    have hlt : j < 4#usize := hj4
    have hidx_v : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul group 4#usize) j).val = 4 * group.val + j.val := by
      clear m0 m1 m2 m3 m4
      have hm : (Std.Usize.wrapping_mul group 4#usize).val = group.val * 4 :=
        usize_mul_val group 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      rw [usize_add_val _ j (by rw [hm]; omega), hm]; omega
    have hj1_v : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
      usize_add_val j 1#usize (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
    set idx := Std.Usize.wrapping_add (Std.Usize.wrapping_mul group 4#usize) j
    have hidx21 : idx.val < 21 := by clear m0 m1 m2 m3 m4; rw [hidx_v]; omega
    obtain ⟨q, hq, gq⟩ := arr_idx_ok ck idx hidx21
    obtain ⟨m, hm, gm⟩ := arr_idx_ok mk idx hidx21
    obtain ⟨q0, hq0, gq0⟩ := arr5_idx_ok q 0#usize (by decide)
    obtain ⟨q1, hq1, gq1⟩ := arr5_idx_ok q 1#usize (by decide)
    obtain ⟨q2, hq2, gq2⟩ := arr5_idx_ok q 2#usize (by decide)
    obtain ⟨q3, hq3, gq3⟩ := arr5_idx_ok q 3#usize (by decide)
    obtain ⟨q4, hq4, gq4⟩ := arr5_idx_ok q 4#usize (by decide)
    simp only [UScalar.ofNatCore_val_eq] at gq0 gq1 gq2 gq3 gq4
    have cq := hck idx.val hidx21 q gq
    have cm := hmk idx.val hidx21 m gm
    have cq0 : q0.val < 2147483647 := by have := cq 0 (by decide); rw [gq0] at this; exact this
    have cq1 : q1.val < 2147483647 := by have := cq 1 (by decide); rw [gq1] at this; exact this
    have cq2 : q2.val < 2147483647 := by have := cq 2 (by decide); rw [gq2] at this; exact this
    have cq3 : q3.val < 2147483647 := by have := cq 3 (by decide); rw [gq3] at this; exact this
    have cq4 : q4.val < 2147483647 := by have := cq 4 (by decide); rw [gq4] at this; exact this
    have hmul_step : ∀ (sl : Std.U64) (ql : Std.U32) (l : ℕ),
        sl.val ≤ 2147483646 + j.val * 4611686009837453316 →
        ql.val < 2147483647 → q.val[l]? = some ql →
        sl.val % 2147483647 = laneDotPrefix ck mk l (4 * group.val + j.val) % 2147483647 →
        (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 ql) (UScalar.cast .U64 m))).val ≤
          2147483646 + (Std.Usize.wrapping_add j 1#usize).val * 4611686009837453316 ∧
        (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 ql) (UScalar.cast .U64 m))).val % 2147483647 =
          laneDotPrefix ck mk l (4 * group.val + (Std.Usize.wrapping_add j 1#usize).val) % 2147483647 := by
      clear m0 m1 m2 m3 m4
      intro sl ql l bsl cql gql' msl
      have hp : (Std.U64.wrapping_mul (UScalar.cast .U64 ql) (UScalar.cast .U64 m)).val = ql.val * m.val ∧
          ql.val * m.val ≤ 4611686009837453316 := by
        clear msl
        have h1 : ql.val * m.val ≤ 2147483646 * 2147483646 := Nat.mul_le_mul (by omega) (by omega)
        refine ⟨?_, h1⟩
        rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
        rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
      have hadd : (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 ql) (UScalar.cast .U64 m))).val =
          sl.val + ql.val * m.val := by
        clear msl; rw [u64_add_val_of_lt, hp.1]; rw [hp.1]; omega
      rw [hadd, hj1_v]
      refine ⟨by clear msl; omega, ?_⟩
      have heq_n : 4 * group.val + (j.val + 1) = (4 * group.val + j.val) + 1 := by clear msl; omega
      rw [heq_n]; unfold laneDotPrefix
      rw [← hidx_v, gq, gm, Option.getD_some, Option.getD_some, gql', Option.getD_some]
      exact add_mod_congr (by rw [hidx_v]; exact msl) rfl
    have hs0' := hmul_step s0 q0 0 b0 cq0 gq0 m0
    have hs1' := hmul_step s1 q1 1 b1 cq1 gq1 m1
    have hs2' := hmul_step s2 q2 2 b2 cq2 gq2 m2
    have hs3' := hmul_step s3 q3 3 b3 cq3 gq3 m3
    have hs4' := hmul_step s4 q4 4 b4 cq4 gq4 m4
    have hj1_le : (Std.Usize.wrapping_add j 1#usize).val ≤ 4 := by clear m0 m1 m2 m3 m4 hs0' hs1' hs2' hs3' hs4'; omega
    have hj1_st : 4 - (Std.Usize.wrapping_add j 1#usize).val = steps := by clear m0 m1 m2 m3 m4 hs0' hs1' hs2' hs3' hs4'; omega
    obtain ⟨r0, r1, r2, r3, r4, hrec, rb0, rb1, rb2, rb3, rb4, rm0, rm1, rm2, rm3, rm4⟩ :=
      ih (Std.Usize.wrapping_add j 1#usize) _ _ _ _ _ hj1_le hj1_st
        hs0'.1 hs1'.1 hs2'.1 hs3'.1 hs4'.1 hs0'.2 hs1'.2 hs2'.2 hs3'.2 hs4'.2
    refine ⟨r0, r1, r2, r3, r4, ?_, rb0, rb1, rb2, rb3, rb4, rm0, rm1, rm2, rm3, rm4⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0; rw [loop]
    dsimp only
    have hbody : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0.body
        ck mk group s0 s1 s2 s3 s4 j =
        Result.ok (ControlFlow.cont (
          Std.U64.wrapping_add s0 (Std.U64.wrapping_mul (UScalar.cast .U64 q0) (UScalar.cast .U64 m)),
          Std.U64.wrapping_add s1 (Std.U64.wrapping_mul (UScalar.cast .U64 q1) (UScalar.cast .U64 m)),
          Std.U64.wrapping_add s2 (Std.U64.wrapping_mul (UScalar.cast .U64 q2) (UScalar.cast .U64 m)),
          Std.U64.wrapping_add s3 (Std.U64.wrapping_mul (UScalar.cast .U64 q3) (UScalar.cast .U64 m)),
          Std.U64.wrapping_add s4 (Std.U64.wrapping_mul (UScalar.cast .U64 q4) (UScalar.cast .U64 m)),
          Std.Usize.wrapping_add j 1#usize)) := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0.body
      simp only [hlt, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      dsimp only [idx] at hq hm
      rw [hq]; simp only [Aeneas.Std.bind_ok]
      rw [hm]; simp only [Aeneas.Std.bind_ok]
      simp only [hq0, hq1, hq2, hq3, hq4, Aeneas.Std.bind_ok]
    rw [hbody]; simp only [Aeneas.Std.bind_ok]
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0_loop0 at hrec
    exact hrec

/-- Outer 5-group loop of FOLDPIN `lane_vals_f_loop1`: computes the first 20 terms modulo `P`
with each limb reduced `< P`. -/
theorem lane_vals_f_loop1_foldpin_20
    (ck : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (mk : Array Std.U32 21#usize)
    (hck : ∀ idx < 21, ∀ q, ck.val[idx]? = some q → CanonF q)
    (hmk : ∀ idx < 21, ∀ m, mk.val[idx]? = some m → m.val < 2147483647) :
    ∃ r0 r1 r2 r3 r4 : Std.U64,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0
        { start := 0#usize, «end» := 5#usize } ck mk 0#u64 0#u64 0#u64 0#u64 0#u64 =
        Result.ok (r0, r1, r2, r3, r4) ∧
      r0.val < 2147483647 ∧ r1.val < 2147483647 ∧ r2.val < 2147483647 ∧
      r3.val < 2147483647 ∧ r4.val < 2147483647 ∧
      r0.val % 2147483647 = laneDotPrefix ck mk 0 20 % 2147483647 ∧
      r1.val % 2147483647 = laneDotPrefix ck mk 1 20 % 2147483647 ∧
      r2.val % 2147483647 = laneDotPrefix ck mk 2 20 % 2147483647 ∧
      r3.val % 2147483647 = laneDotPrefix ck mk 3 20 % 2147483647 ∧
      r4.val % 2147483647 = laneDotPrefix ck mk 4 20 % 2147483647 := by
  have hloop : ∀ (steps : ℕ) (g : Usize) (s0 s1 s2 s3 s4 : Std.U64),
      g.val ≤ 5 → 5 - g.val = steps →
      s0.val < 2147483647 → s1.val < 2147483647 → s2.val < 2147483647 →
      s3.val < 2147483647 → s4.val < 2147483647 →
      s0.val % 2147483647 = laneDotPrefix ck mk 0 (4 * g.val) % 2147483647 →
      s1.val % 2147483647 = laneDotPrefix ck mk 1 (4 * g.val) % 2147483647 →
      s2.val % 2147483647 = laneDotPrefix ck mk 2 (4 * g.val) % 2147483647 →
      s3.val % 2147483647 = laneDotPrefix ck mk 3 (4 * g.val) % 2147483647 →
      s4.val % 2147483647 = laneDotPrefix ck mk 4 (4 * g.val) % 2147483647 →
      ∃ r0 r1 r2 r3 r4 : Std.U64,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0
          { start := g, «end» := 5#usize } ck mk s0 s1 s2 s3 s4 =
          Result.ok (r0, r1, r2, r3, r4) ∧
        r0.val < 2147483647 ∧ r1.val < 2147483647 ∧ r2.val < 2147483647 ∧
        r3.val < 2147483647 ∧ r4.val < 2147483647 ∧
        r0.val % 2147483647 = laneDotPrefix ck mk 0 20 % 2147483647 ∧
        r1.val % 2147483647 = laneDotPrefix ck mk 1 20 % 2147483647 ∧
        r2.val % 2147483647 = laneDotPrefix ck mk 2 20 % 2147483647 ∧
        r3.val % 2147483647 = laneDotPrefix ck mk 3 20 % 2147483647 ∧
        r4.val % 2147483647 = laneDotPrefix ck mk 4 20 % 2147483647 := by
    intro steps
    induction steps with
    | zero =>
      intro g s0 s1 s2 s3 s4 hg_le hg c0 c1 c2 c3 c4 m0 m1 m2 m3 m4
      have hg5 : g.val = 5 := by clear m0 m1 m2 m3 m4; omega
      have hge : (5#usize).val ≤ g.val := by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega
      refine ⟨s0, s1, s2, s3, s4, ?_, c0, c1, c2, c3, c4, ?_, ?_, ?_, ?_, ?_⟩
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0; rw [loop]
        simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body,
          range_next_ge g 5#usize hge, Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
      · rw [hg5] at m0; exact m0
      · rw [hg5] at m1; exact m1
      · rw [hg5] at m2; exact m2
      · rw [hg5] at m3; exact m3
      · rw [hg5] at m4; exact m4
    | succ steps ih =>
      intro g s0 s1 s2 s3 s4 hg_le hg c0 c1 c2 c3 c4 m0 m1 m2 m3 m4
      have hg5 : g.val < 5 := by clear m0 m1 m2 m3 m4; omega
      have hg1 : (Std.Usize.wrapping_add g 1#usize).val = g.val + 1 :=
        usize_add_val g 1#usize (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨t0, t1, t2, t3, t4, ht, _, _, _, _, _, tm0, tm1, tm2, tm3, tm4⟩ :=
        lane_vals_f_loop1_inner4_spec ck mk hck hmk g hg5 4 0#usize s0 s1 s2 s3 s4
          (by decide) (by simp)
          (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
          (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
          (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
          (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
          (by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega)
          (by simpa using m0) (by simpa using m1) (by simpa using m2) (by simpa using m3) (by simpa using m4)
      obtain ⟨u0, hu0, vu0⟩ := rem_p_u64_ok t0
      obtain ⟨u1, hu1, vu1⟩ := rem_p_u64_ok t1
      obtain ⟨u2, hu2, vu2⟩ := rem_p_u64_ok t2
      obtain ⟨u3, hu3, vu3⟩ := rem_p_u64_ok t3
      obtain ⟨u4, hu4, vu4⟩ := rem_p_u64_ok t4
      have heq4 : 4 * (Std.Usize.wrapping_add g 1#usize).val = 4 * g.val + 4 := by
        clear m0 m1 m2 m3 m4 tm0 tm1 tm2 tm3 tm4 vu0 vu1 vu2 vu3 vu4; omega
      have hg1_le : (Std.Usize.wrapping_add g 1#usize).val ≤ 5 := by
        clear m0 m1 m2 m3 m4 tm0 tm1 tm2 tm3 tm4 vu0 vu1 vu2 vu3 vu4; omega
      have hg1_st : 5 - (Std.Usize.wrapping_add g 1#usize).val = steps := by
        clear m0 m1 m2 m3 m4 tm0 tm1 tm2 tm3 tm4 vu0 vu1 vu2 vu3 vu4; omega
      obtain ⟨r0, r1, r2, r3, r4, hrec, rc0, rc1, rc2, rc3, rc4, rm0, rm1, rm2, rm3, rm4⟩ :=
        ih (Std.Usize.wrapping_add g 1#usize) u0 u1 u2 u3 u4 hg1_le hg1_st
          (by rw [vu0]; exact Nat.mod_lt _ (by decide))
          (by rw [vu1]; exact Nat.mod_lt _ (by decide))
          (by rw [vu2]; exact Nat.mod_lt _ (by decide))
          (by rw [vu3]; exact Nat.mod_lt _ (by decide))
          (by rw [vu4]; exact Nat.mod_lt _ (by decide))
          (by rw [heq4, vu0, Nat.mod_mod]; exact tm0)
          (by rw [heq4, vu1, Nat.mod_mod]; exact tm1)
          (by rw [heq4, vu2, Nat.mod_mod]; exact tm2)
          (by rw [heq4, vu3, Nat.mod_mod]; exact tm3)
          (by rw [heq4, vu4, Nat.mod_mod]; exact tm4)
      refine ⟨r0, r1, r2, r3, r4, ?_, rc0, rc1, rc2, rc3, rc4, rm0, rm1, rm2, rm3, rm4⟩
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0; rw [loop]
      dsimp only
      have hbody : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body
          ck mk { start := g, «end» := 5#usize } s0 s1 s2 s3 s4 =
          Result.ok (ControlFlow.cont ({ start := Std.Usize.wrapping_add g 1#usize, «end» := 5#usize }, u0, u1, u2, u3, u4)) := by
        unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body
        rw [range_next_lt g 5#usize hg5 (by decide)]
        simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
        rw [ht]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
        rw [hu0, hu1, hu2, hu3, hu4]; simp only [Aeneas.Std.bind_ok]
      rw [hbody]; simp only [Aeneas.Std.bind_ok]
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0 at hrec
      exact hrec
  exact hloop 5 0#usize 0#u64 0#u64 0#u64 0#u64 0#u64 (by decide) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl

/-- PIN-7 7-group-of-3 loop of `lane_vals_f_loop1`: no overflow (`≤ 13835058059582068784 < 2^64`)
and exact 21-term dot product modulo `P`. -/
theorem lane_vals_f_loop1_old_21
    (ck : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (mk : Array Std.U32 21#usize)
    (hck : ∀ idx < 21, ∀ q, ck.val[idx]? = some q → CanonF q)
    (hmk : ∀ idx < 21, ∀ m, mk.val[idx]? = some m → m.val ≤ 2147483649) :
    ∃ r0 r1 r2 r3 r4 : Std.U64,
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0
        { start := 0#usize, «end» := 7#usize } ck mk 0#u64 0#u64 0#u64 0#u64 0#u64 =
        Result.ok (r0, r1, r2, r3, r4) ∧
      r0.val % 2147483647 = laneDotPrefix ck mk 0 21 % 2147483647 ∧
      r1.val % 2147483647 = laneDotPrefix ck mk 1 21 % 2147483647 ∧
      r2.val % 2147483647 = laneDotPrefix ck mk 2 21 % 2147483647 ∧
      r3.val % 2147483647 = laneDotPrefix ck mk 3 21 % 2147483647 ∧
      r4.val % 2147483647 = laneDotPrefix ck mk 4 21 % 2147483647 := by
  have hslice3 : ∀ {α : Type} (a : Array α 21#usize) (g : Usize), g.val < 7 →
      ∃ sl : Slice α,
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice α)) a
          { start := Std.Usize.wrapping_mul g 3#usize,
            «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul g 3#usize) 3#usize } = Result.ok sl ∧
        (∀ (j : Usize), j.val < 3 → ∀ x, a.val[3 * g.val + j.val]? = some x → Slice.index_usize sl j = Result.ok x) := by
    intro α a g hg
    have hm : (Std.Usize.wrapping_mul g 3#usize).val = g.val * 3 :=
      usize_mul_val g 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul g 3#usize) 3#usize).val = g.val * 3 + 3 := by
      rw [usize_add_val _ 3#usize (by rw [hm]; simp only [UScalar.ofNatCore_val_eq]; omega), hm]
      simp only [UScalar.ofNatCore_val_eq]
    have hlen : a.val.length = 21 := a.property
    have hcond : (Std.Usize.wrapping_mul g 3#usize).val ≤ (Std.Usize.wrapping_add (Std.Usize.wrapping_mul g 3#usize) 3#usize).val ∧
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul g 3#usize) 3#usize).val ≤ a.val.length := by omega
    let sl : Slice α := Slice.from (a.val.slice (Std.Usize.wrapping_mul g 3#usize).val (Std.Usize.wrapping_add (Std.Usize.wrapping_mul g 3#usize) 3#usize).val) (by
      simp only [List.slice, List.length_take, List.length_drop, hlen, hm, ha]
      have hmx : 21 ≤ Usize.max := by simpa [Array.to_slice, hlen] using (Array.to_slice a).property
      omega)
    refine ⟨sl, ?_, ?_⟩
    · simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
        Array.to_slice]
      split_ifs with hc
      · simp only [sl, Slice.from_val]
      · exfalso; apply hc; exact ⟨hcond.1, by simpa [Slice.length] using hcond.2⟩
    · intro j hj x hx
      have hget : sl.val[j.val]? = some x := by
        simp only [sl, Slice.from_val, List.slice, hm, ha,
          List.getElem?_take_of_lt (by omega : j.val < g.val * 3 + 3 - g.val * 3), List.getElem?_drop]
        convert hx using 2; omega
      have hlt : j.val < sl.val.length := by
        simp only [sl, Slice.from_val, List.slice, List.length_take, List.length_drop, hlen, hm, ha]; omega
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget; subst hget
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt]
  have hloop : ∀ (steps : ℕ) (g : Usize) (s0 s1 s2 s3 s4 : Std.U64),
      g.val ≤ 7 → 7 - g.val = steps →
      s0.val ≤ 10737418238 → s1.val ≤ 10737418238 → s2.val ≤ 10737418238 →
      s3.val ≤ 10737418238 → s4.val ≤ 10737418238 →
      s0.val % 2147483647 = laneDotPrefix ck mk 0 (3 * g.val) % 2147483647 →
      s1.val % 2147483647 = laneDotPrefix ck mk 1 (3 * g.val) % 2147483647 →
      s2.val % 2147483647 = laneDotPrefix ck mk 2 (3 * g.val) % 2147483647 →
      s3.val % 2147483647 = laneDotPrefix ck mk 3 (3 * g.val) % 2147483647 →
      s4.val % 2147483647 = laneDotPrefix ck mk 4 (3 * g.val) % 2147483647 →
      ∃ r0 r1 r2 r3 r4 : Std.U64,
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0
          { start := g, «end» := 7#usize } ck mk s0 s1 s2 s3 s4 =
          Result.ok (r0, r1, r2, r3, r4) ∧
        r0.val % 2147483647 = laneDotPrefix ck mk 0 21 % 2147483647 ∧
        r1.val % 2147483647 = laneDotPrefix ck mk 1 21 % 2147483647 ∧
        r2.val % 2147483647 = laneDotPrefix ck mk 2 21 % 2147483647 ∧
        r3.val % 2147483647 = laneDotPrefix ck mk 3 21 % 2147483647 ∧
        r4.val % 2147483647 = laneDotPrefix ck mk 4 21 % 2147483647 := by
    intro steps
    induction steps with
    | zero =>
      intro g s0 s1 s2 s3 s4 hg_le hg _ _ _ _ _ m0 m1 m2 m3 m4
      have hg7 : g.val = 7 := by clear m0 m1 m2 m3 m4; omega
      have hge : (7#usize).val ≤ g.val := by clear m0 m1 m2 m3 m4; simp only [UScalar.ofNatCore_val_eq]; omega
      refine ⟨s0, s1, s2, s3, s4, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0; rw [loop]
        simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body,
          range_next_ge g 7#usize hge, Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
      · rw [hg7] at m0; exact m0
      · rw [hg7] at m1; exact m1
      · rw [hg7] at m2; exact m2
      · rw [hg7] at m3; exact m3
      · rw [hg7] at m4; exact m4
    | succ steps ih =>
      intro g s0 s1 s2 s3 s4 hg_le hg b0 b1 b2 b3 b4 lm0 lm1 lm2 lm3 lm4
      have hg7 : g.val < 7 := by clear lm0 lm1 lm2 lm3 lm4; omega
      have hg1 : (Std.Usize.wrapping_add g 1#usize).val = g.val + 1 :=
        usize_add_val g 1#usize (by clear lm0 lm1 lm2 lm3 lm4; simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨cc, hcc, gcc⟩ := hslice3 ck g hg7
      obtain ⟨mm, hmm, gmm⟩ := hslice3 mk g hg7
      have hget_ck : ∀ j < 3, ∃ q, ck.val[3 * g.val + j]? = some q ∧ CanonF q := by
        clear lm0 lm1 lm2 lm3 lm4
        intro j hj; have hlt : 3 * g.val + j < ck.val.length := by rw [ck.property]; simp only [UScalar.ofNatCore_val_eq]; omega
        exact ⟨ck.val[3 * g.val + j], List.getElem?_eq_getElem hlt, hck _ (by omega) _ (List.getElem?_eq_getElem hlt)⟩
      have hget_mk : ∀ j < 3, ∃ m, mk.val[3 * g.val + j]? = some m ∧ m.val ≤ 2147483649 := by
        clear lm0 lm1 lm2 lm3 lm4
        intro j hj; have hlt : 3 * g.val + j < mk.val.length := by rw [mk.property]; simp only [UScalar.ofNatCore_val_eq]; omega
        exact ⟨mk.val[3 * g.val + j], List.getElem?_eq_getElem hlt, hmk _ (by omega) _ (List.getElem?_eq_getElem hlt)⟩
      obtain ⟨qa, gqa, cqa⟩ := hget_ck 0 (by decide)
      obtain ⟨qb, gqb, cqb⟩ := hget_ck 1 (by decide)
      obtain ⟨qc, gqc, cqc⟩ := hget_ck 2 (by decide)
      obtain ⟨ma, gma, cma⟩ := hget_mk 0 (by decide)
      obtain ⟨mb, gmb, cmb⟩ := hget_mk 1 (by decide)
      obtain ⟨mc, gmc, cmc⟩ := hget_mk 2 (by decide)
      have hqa : Slice.index_usize cc 0#usize = Result.ok qa := gcc 0#usize (by decide) qa gqa
      have hqb : Slice.index_usize cc 1#usize = Result.ok qb := gcc 1#usize (by decide) qb gqb
      have hqc : Slice.index_usize cc 2#usize = Result.ok qc := gcc 2#usize (by decide) qc gqc
      have hma : Slice.index_usize mm 0#usize = Result.ok ma := gmm 0#usize (by decide) ma gma
      have hmb : Slice.index_usize mm 1#usize = Result.ok mb := gmm 1#usize (by decide) mb gmb
      have hmc : Slice.index_usize mm 2#usize = Result.ok mc := gmm 2#usize (by decide) mc gmc
      obtain ⟨qa0, hqa0, gqa0⟩ := arr5_idx_ok qa 0#usize (by decide); obtain ⟨qa1, hqa1, gqa1⟩ := arr5_idx_ok qa 1#usize (by decide)
      obtain ⟨qa2, hqa2, gqa2⟩ := arr5_idx_ok qa 2#usize (by decide); obtain ⟨qa3, hqa3, gqa3⟩ := arr5_idx_ok qa 3#usize (by decide)
      obtain ⟨qa4, hqa4, gqa4⟩ := arr5_idx_ok qa 4#usize (by decide)
      obtain ⟨qb0, hqb0, gqb0⟩ := arr5_idx_ok qb 0#usize (by decide); obtain ⟨qb1, hqb1, gqb1⟩ := arr5_idx_ok qb 1#usize (by decide)
      obtain ⟨qb2, hqb2, gqb2⟩ := arr5_idx_ok qb 2#usize (by decide); obtain ⟨qb3, hqb3, gqb3⟩ := arr5_idx_ok qb 3#usize (by decide)
      obtain ⟨qb4, hqb4, gqb4⟩ := arr5_idx_ok qb 4#usize (by decide)
      obtain ⟨qc0, hqc0, gqc0⟩ := arr5_idx_ok qc 0#usize (by decide); obtain ⟨qc1, hqc1, gqc1⟩ := arr5_idx_ok qc 1#usize (by decide)
      obtain ⟨qc2, hqc2, gqc2⟩ := arr5_idx_ok qc 2#usize (by decide); obtain ⟨qc3, hqc3, gqc3⟩ := arr5_idx_ok qc 3#usize (by decide)
      obtain ⟨qc4, hqc4, gqc4⟩ := arr5_idx_ok qc 4#usize (by decide)
      simp only [UScalar.ofNatCore_val_eq] at gqa0 gqa1 gqa2 gqa3 gqa4 gqb0 gqb1 gqb2 gqb3 gqb4 gqc0 gqc1 gqc2 gqc3 gqc4
      have hlimb3 : ∀ (sl : Std.U64) (xa xb xc : Std.U32) (l : ℕ),
          sl.val ≤ 10737418238 →
          qa.val[l]? = some xa → qb.val[l]? = some xb → qc.val[l]? = some xc →
          l < 5 →
          sl.val % 2147483647 = laneDotPrefix ck mk l (3 * g.val) % 2147483647 →
          ∃ fl : Std.U64,
            AspisV2.aspis_core.field.quintic.fold_m31
              (Std.U64.wrapping_add
                (Std.U64.wrapping_add
                  (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 xa) (UScalar.cast .U64 ma)))
                  (Std.U64.wrapping_mul (UScalar.cast .U64 xb) (UScalar.cast .U64 mb)))
                (Std.U64.wrapping_mul (UScalar.cast .U64 xc) (UScalar.cast .U64 mc))) = Result.ok fl ∧
            fl.val ≤ 10737418238 ∧
            fl.val % 2147483647 = laneDotPrefix ck mk l (3 * (Std.Usize.wrapping_add g 1#usize).val) % 2147483647 := by
        clear lm0 lm1 lm2 lm3 lm4
        intro sl xa xb xc l bsl gxa gxb gxc hl msl
        have cxa : xa.val < 2147483647 := by have := cqa l hl; rw [gxa] at this; exact this
        have cxb : xb.val < 2147483647 := by have := cqb l hl; rw [gxb] at this; exact this
        have cxc : xc.val < 2147483647 := by have := cqc l hl; rw [gxc] at this; exact this
        have hpa : (Std.U64.wrapping_mul (UScalar.cast .U64 xa) (UScalar.cast .U64 ma)).val = xa.val * ma.val ∧
            xa.val * ma.val ≤ 4611686016279904254 := by
          clear msl
          have h1 : xa.val * ma.val ≤ 2147483646 * 2147483649 := Nat.mul_le_mul (by omega) cma
          refine ⟨?_, h1⟩
          rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
          rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
        have hpb : (Std.U64.wrapping_mul (UScalar.cast .U64 xb) (UScalar.cast .U64 mb)).val = xb.val * mb.val ∧
            xb.val * mb.val ≤ 4611686016279904254 := by
          clear msl
          have h1 : xb.val * mb.val ≤ 2147483646 * 2147483649 := Nat.mul_le_mul (by omega) cmb
          refine ⟨?_, h1⟩
          rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
          rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
        have hpc : (Std.U64.wrapping_mul (UScalar.cast .U64 xc) (UScalar.cast .U64 mc)).val = xc.val * mc.val ∧
            xc.val * mc.val ≤ 4611686016279904254 := by
          clear msl
          have h1 : xc.val * mc.val ≤ 2147483646 * 2147483649 := Nat.mul_le_mul (by omega) cmc
          refine ⟨?_, h1⟩
          rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
          rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
        have hs1 : (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 xa) (UScalar.cast .U64 ma))).val =
            sl.val + xa.val * ma.val := by clear msl; rw [u64_add_val_of_lt, hpa.1]; rw [hpa.1]; omega
        have hs2 : (Std.U64.wrapping_add (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 xa) (UScalar.cast .U64 ma)))
            (Std.U64.wrapping_mul (UScalar.cast .U64 xb) (UScalar.cast .U64 mb))).val = sl.val + xa.val * ma.val + xb.val * mb.val := by
          clear msl; rw [u64_add_val_of_lt, hs1, hpb.1]; rw [hs1, hpb.1]; omega
        have hs3 : (Std.U64.wrapping_add (Std.U64.wrapping_add (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 xa) (UScalar.cast .U64 ma)))
            (Std.U64.wrapping_mul (UScalar.cast .U64 xb) (UScalar.cast .U64 mb)))
            (Std.U64.wrapping_mul (UScalar.cast .U64 xc) (UScalar.cast .U64 mc))).val = sl.val + xa.val * ma.val + xb.val * mb.val + xc.val * mc.val := by
          clear msl; rw [u64_add_val_of_lt, hs2, hpc.1]; rw [hs2, hpc.1]; omega
        obtain ⟨fl, hfl, flv, flle⟩ := fold_m31_ok _
        refine ⟨fl, hfl, flle, ?_⟩
        rw [flv, mod_fold_eq, hs3]
        have heq3 : 3 * (Std.Usize.wrapping_add g 1#usize).val = ((3 * g.val + 1) + 1) + 1 := by clear msl; omega
        rw [heq3]
        unfold laneDotPrefix; unfold laneDotPrefix; unfold laneDotPrefix
        have gqa' : ck.val[3 * g.val]? = some qa := by simpa using gqa
        have gma' : mk.val[3 * g.val]? = some ma := by simpa using gma
        rw [gqc, gmc, gqb, gmb, gqa', gma', Option.getD_some, Option.getD_some, Option.getD_some,
            Option.getD_some, Option.getD_some, Option.getD_some, gxc, gxb, gxa,
            Option.getD_some, Option.getD_some, Option.getD_some]
        exact add_mod_congr (add_mod_congr (add_mod_congr msl rfl) rfl) rfl
      obtain ⟨f0, hf0, bf0, mf0⟩ := hlimb3 s0 qa0 qb0 qc0 0 b0 gqa0 gqb0 gqc0 (by decide) lm0
      obtain ⟨f1, hf1, bf1, mf1⟩ := hlimb3 s1 qa1 qb1 qc1 1 b1 gqa1 gqb1 gqc1 (by decide) lm1
      obtain ⟨f2, hf2, bf2, mf2⟩ := hlimb3 s2 qa2 qb2 qc2 2 b2 gqa2 gqb2 gqc2 (by decide) lm2
      obtain ⟨f3, hf3, bf3, mf3⟩ := hlimb3 s3 qa3 qb3 qc3 3 b3 gqa3 gqb3 gqc3 (by decide) lm3
      obtain ⟨f4, hf4, bf4, mf4⟩ := hlimb3 s4 qa4 qb4 qc4 4 b4 gqa4 gqb4 gqc4 (by decide) lm4
      have hg1_le : (Std.Usize.wrapping_add g 1#usize).val ≤ 7 := by clear lm0 lm1 lm2 lm3 lm4 mf0 mf1 mf2 mf3 mf4; omega
      have hg1_st : 7 - (Std.Usize.wrapping_add g 1#usize).val = steps := by clear lm0 lm1 lm2 lm3 lm4 mf0 mf1 mf2 mf3 mf4; omega
      obtain ⟨r0, r1, r2, r3, r4, hrec, rm0, rm1, rm2, rm3, rm4⟩ :=
        ih (Std.Usize.wrapping_add g 1#usize) f0 f1 f2 f3 f4 hg1_le hg1_st
          bf0 bf1 bf2 bf3 bf4 mf0 mf1 mf2 mf3 mf4
      refine ⟨r0, r1, r2, r3, r4, ?_, rm0, rm1, rm2, rm3, rm4⟩
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0; rw [loop]
      dsimp only
      have hbody : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body
          ck mk { start := g, «end» := 7#usize } s0 s1 s2 s3 s4 =
          Result.ok (ControlFlow.cont ({ start := Std.Usize.wrapping_add g 1#usize, «end» := 7#usize }, f0, f1, f2, f3, f4)) := by
        unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0.body
        rw [range_next_lt g 7#usize hg7 (by decide)]
        simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        rw [hcc, hmm]; simp only [Aeneas.Std.bind_ok]
        simp only [hqa, hma, hqa0, hqa1, hqa2, hqa3, hqa4,
          hqb, hmb, hqb0, hqb1, hqb2, hqb3, hqb4,
          hqc, hmc, hqc0, hqc1, hqc2, hqc3, hqc4,
          Aeneas.Std.lift, Aeneas.Std.bind_ok]
        rw [hf0, hf1, hf2, hf3, hf4]; simp only [Aeneas.Std.bind_ok]
      rw [hbody]; simp only [Aeneas.Std.bind_ok]
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1_loop0 at hrec
      exact hrec
  exact hloop 7 0#usize 0#u64 0#u64 0#u64 0#u64 0#u64 (by decide) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl

/-- Component B: `lane_vals_f_loop1` exact equality and canonical output on canonical `circle`
and coupled `m0..m3` arrays. -/
theorem lane_vals_f_loop1_eq_of_rel
    (circle : Array (Array AspisV2.aspis_core.field.quintic.Quintic 21#usize) 4#usize)
    (hcircle : CircleCanon circle)
    (m0n m1n m2n m3n m0o m1o m2o m3o : Array Std.U32 21#usize)
    (h0 : LaneMRel m0n m0o) (h1 : LaneMRel m1n m1o) (h2 : LaneMRel m2n m2o) (h3 : LaneMRel m3n m3o) :
    ∃ out,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle
        (Array.make 4#usize [m0n, m1n, m2n, m3n])
        (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize = Result.ok out ∧
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle
        (Array.make 4#usize [m0o, m1o, m2o, m3o])
        (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize = Result.ok out ∧
      (∀ k < 4, ∀ q, out.val[k]? = some q → CanonF q) := by
  set msn := Array.make 4#usize [m0n, m1n, m2n, m3n]
  set mso := Array.make 4#usize [m0o, m1o, m2o, m3o]
  have hms_rel : ∀ k < 4, ∀ mn mo, msn.val[k]? = some mn → mso.val[k]? = some mo → LaneMRel mn mo := by
    intro k hk mn mo hmn hmo
    match k, hk with
    | 0, _ => simp only [msn, mso, Array.make_val, List.getElem?_cons_zero, Option.some.injEq] at hmn hmo; subst hmn; subst hmo; exact h0
    | 1, _ => simp only [msn, mso, Array.make_val, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmn hmo; subst hmn; subst hmo; exact h1
    | 2, _ => simp only [msn, mso, Array.make_val, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmn hmo; subst hmn; subst hmo; exact h2
    | 3, _ => simp only [msn, mso, Array.make_val, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmn hmo; subst hmn; subst hmo; exact h3
  have hloop : ∀ (steps : ℕ) (k : Usize) (out : Array AspisV2.aspis_core.field.quintic.Quintic 4#usize),
      k.val ≤ 4 → 4 - k.val = steps →
      (∀ j < k.val, ∀ q, out.val[j]? = some q → CanonF q) →
      ∃ res,
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle msn out k = Result.ok res ∧
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle mso out k = Result.ok res ∧
        (∀ j < 4, ∀ q, res.val[j]? = some q → CanonF q) := by
    intro steps
    induction steps with
    | zero =>
      intro k out hk_le hk hinv
      have hge : ¬ k < 4#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      refine ⟨out, ?_, ?_, fun j hj => hinv j (by omega)⟩
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1; rw [loop]
        simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1; rw [loop]
        simp only [AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body, hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro k out hk_le hk hinv
      have hk4 : k.val < 4 := by omega
      have hlt : k < 4#usize := hk4
      have hk1 : (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 :=
        usize_add_val k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      obtain ⟨ck, hck, gck⟩ := arr_idx_ok circle k hk4
      obtain ⟨mkn, hmkn, gmkn⟩ := arr_idx_ok msn k hk4
      obtain ⟨mko, hmko, gmko⟩ := arr_idx_ok mso k hk4
      have hrel_k := hms_rel k.val hk4 mkn mko gmkn gmko
      have hck_c : ∀ idx < 21, ∀ q, ck.val[idx]? = some q → CanonF q :=
        fun idx hidx q gq => hcircle k.val hk4 idx hidx ck q gck gq
      have hmkn_c : ∀ idx < 21, ∀ m, mkn.val[idx]? = some m → m.val < 2147483647 := fun idx hidx m gm => by
        have hlt_o : idx < mko.val.length := by rw [mko.property]; exact hidx
        exact (hrel_k idx hidx m mko.val[idx] gm (List.getElem?_eq_getElem hlt_o)).1
      have hmko_c : ∀ idx < 21, ∀ m, mko.val[idx]? = some m → m.val ≤ 2147483649 := fun idx hidx m gm => by
        have hlt_n : idx < mkn.val.length := by rw [mkn.property]; exact hidx
        exact (hrel_k idx hidx mkn.val[idx] m (List.getElem?_eq_getElem hlt_n) gm).2.1
      obtain ⟨s0, s1, s2, s3, s4, hs20, cs0, cs1, cs2, cs3, cs4, ms0, ms1, ms2, ms3, ms4⟩ :=
        lane_vals_f_loop1_foldpin_20 ck mkn hck_c hmkn_c
      obtain ⟨o0, o1, o2, o3, o4, ho21, mo0, mo1, mo2, mo3, mo4⟩ :=
        lane_vals_f_loop1_old_21 ck mko hck_c hmko_c
      obtain ⟨q20, hq20, gq20⟩ := arr_idx_ok ck 20#usize (by decide)
      obtain ⟨m20, hm20, gm20⟩ := arr_idx_ok mkn 20#usize (by decide)
      obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok q20 0#usize (by decide)
      obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok q20 1#usize (by decide)
      obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok q20 2#usize (by decide)
      obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok q20 3#usize (by decide)
      obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok q20 4#usize (by decide)
      simp only [UScalar.ofNatCore_val_eq] at gq20 gm20 ga0 ga1 ga2 ga3 ga4
      have cq20 := hck_c 20 (by decide) q20 gq20
      have cm20 := hmkn_c 20 (by decide) m20 gm20
      have htail : ∀ (sl ol : Std.U64) (al : Std.U32) (l : ℕ),
          sl.val < 2147483647 → l < 5 → q20.val[l]? = some al →
          sl.val % 2147483647 = laneDotPrefix ck mkn l 20 % 2147483647 →
          ol.val % 2147483647 = laneDotPrefix ck mko l 21 % 2147483647 →
          ∃ z : Std.U32,
            AspisV2Pin8.aspis_core.field.quintic.red_u64
              (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 al) (UScalar.cast .U64 m20))) = Result.ok z ∧
            AspisV2.aspis_core.field.quintic.red_u64 ol = Result.ok z ∧
            z.val < 2147483647 := by
        clear ms0 ms1 ms2 ms3 ms4 mo0 mo1 mo2 mo3 mo4
        intro sl ol al l csl hl gal msl mol
        have cal : al.val < 2147483647 := by have := cq20 l hl; rw [gal] at this; exact this
        have hp : (Std.U64.wrapping_mul (UScalar.cast .U64 al) (UScalar.cast .U64 m20)).val = al.val * m20.val ∧
            al.val * m20.val ≤ 4611686009837453316 := by
          clear msl mol
          have h1 : al.val * m20.val ≤ 2147483646 * 2147483646 := Nat.mul_le_mul (by omega) (by omega)
          refine ⟨?_, h1⟩
          rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
          rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
        have hadd : (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 al) (UScalar.cast .U64 m20))).val =
            sl.val + al.val * m20.val := by clear msl mol; rw [u64_add_val_of_lt, hp.1]; rw [hp.1]; omega
        have hmod : (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 al) (UScalar.cast .U64 m20))).val % 2147483647 =
            ol.val % 2147483647 := by
          rw [hadd, mol, ← laneDotPrefix_mod_congr ck mkn mko hrel_k l 21 (by decide)]
          unfold laneDotPrefix; rw [gq20, gm20, Option.getD_some, Option.getD_some, gal, Option.getD_some]
          exact add_mod_congr msl rfl
        obtain ⟨z, hz, _, cz⟩ := red_u64_pin9_ok (Std.U64.wrapping_add sl (Std.U64.wrapping_mul (UScalar.cast .U64 al) (UScalar.cast .U64 m20)))
        refine ⟨z, hz, ?_, cz⟩
        rw [← red_u64_eq_of_mod _ ol hmod]; exact hz
      obtain ⟨z0, hz0n, hz0o, cz0⟩ := htail s0 o0 a0 0 cs0 (by decide) ga0 ms0 mo0
      obtain ⟨z1, hz1n, hz1o, cz1⟩ := htail s1 o1 a1 1 cs1 (by decide) ga1 ms1 mo1
      obtain ⟨z2, hz2n, hz2o, cz2⟩ := htail s2 o2 a2 2 cs2 (by decide) ga2 ms2 mo2
      obtain ⟨z3, hz3n, hz3o, cz3⟩ := htail s3 o3 a3 3 cs3 (by decide) ga3 ms3 mo3
      obtain ⟨z4, hz4n, hz4o, cz4⟩ := htail s4 o4 a4 4 cs4 (by decide) ga4 ms4 mo4
      set qres : AspisV2.aspis_core.field.quintic.Quintic := Array.make 5#usize [z0, z1, z2, z3, z4]
      have cqres : CanonF qres := fun l hl => by
        match l, hl with
        | 0, _ => exact cz0 | 1, _ => exact cz1 | 2, _ => exact cz2 | 3, _ => exact cz3 | 4, _ => exact cz4
      obtain ⟨out1, hout1, gout1s, gout1n⟩ := arr_update_ok out k qres hk4
      have hinv1 : ∀ j < (Std.Usize.wrapping_add k 1#usize).val, ∀ q, out1.val[j]? = some q → CanonF q := by
        clear ms0 ms1 ms2 ms3 ms4 mo0 mo1 mo2 mo3 mo4
        intro j hj q hqj
        by_cases hjk : j = k.val
        · subst hjk; rw [gout1s] at hqj; cases hqj; exact cqres
        · rw [gout1n j hjk] at hqj; exact hinv j (by omega) q hqj
      have hk1_le : (Std.Usize.wrapping_add k 1#usize).val ≤ 4 := by clear ms0 ms1 ms2 ms3 ms4 mo0 mo1 mo2 mo3 mo4; omega
      have hk1_st : 4 - (Std.Usize.wrapping_add k 1#usize).val = steps := by clear ms0 ms1 ms2 ms3 ms4 mo0 mo1 mo2 mo3 mo4; omega
      obtain ⟨res, hresn, hreso, cres⟩ := ih (Std.Usize.wrapping_add k 1#usize) out1 hk1_le hk1_st hinv1
      refine ⟨res, ?_, ?_, cres⟩
      · unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1; rw [loop]; dsimp only
        have hbn : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body circle msn out k =
            Result.ok (ControlFlow.cont (out1, Std.Usize.wrapping_add k 1#usize)) := by
          unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body
          simp only [hlt, ↓reduceIte, hck, hmkn, Aeneas.Std.bind_ok]
          rw [hs20]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
          simp only [hq20, hm20, ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
          rw [hz0n, hz1n, hz2n, hz3n, hz4n]; simp only [Aeneas.Std.bind_ok]
          dsimp only [qres] at hout1; rw [hout1]; simp only [Aeneas.Std.bind_ok]
        rw [hbn]; simp only [Aeneas.Std.bind_ok]
        unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 at hresn; exact hresn
      · unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1; rw [loop]; dsimp only
        have hbo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body circle mso out k =
            Result.ok (ControlFlow.cont (out1, Std.Usize.wrapping_add k 1#usize)) := by
          unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1.body
          simp only [hlt, ↓reduceIte, hck, hmko, Aeneas.Std.bind_ok]
          rw [ho21]; simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
          rw [hz0o, hz1o, hz2o, hz3o, hz4o]; simp only [Aeneas.Std.bind_ok]
          dsimp only [qres] at hout1; rw [hout1]; simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        rw [hbo]; simp only [Aeneas.Std.bind_ok]
        unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 at hreso; exact hreso
  exact hloop 4 0#usize _ (by decide) (by simp) (fun j hj => by simp at hj)

private theorem bind_eq_and_spec {α β : Type} {P : β → Prop} (m : Result α)
    {k1 k2 : α → Result β}
    (h : ∀ x, m = Result.ok x → k1 x = k2 x ∧ ∀ y, k2 x = Result.ok y → P y) :
    (m >>= k1) = (m >>= k2) ∧ ∀ y, (m >>= k2) = Result.ok y → P y := by
  cases hm : m with
  | ret x => simp only [Bind.bind, Aeneas.Std.bind_ok]; exact h x hm
  | vis e k =>
    cases e; refine ⟨?_, fun _ hy => by simp only [Bind.bind, Aeneas.Std.bind_vis] at hy; exact absurd hy (Ne.symm Aeneas.Std.ok_not_vis)⟩
    simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r
  | div =>
    exact ⟨by simp only [Bind.bind, Aeneas.Std.bind_div],
      fun _ hy => by simp only [Bind.bind, Aeneas.Std.bind_div] at hy; exact absurd hy (Ne.symm Aeneas.Std.ok_not_div)⟩

/-- Component B headline: exact equality and canonical output for `lane_vals_f` on canonical
C1/C2 openings and canonical `circle` weights. -/
theorem lane_vals_f_eq_of_canon (STRIDE : Usize) (openings : Slice U8) (at_off : Usize)
    (circle : Array (Array AspisV2.aspis_core.field.quintic.Quintic 21#usize) 4#usize)
    (hopen : ∀ ob, AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok ob →
      LaneOpeningsCanon STRIDE ob openings at_off)
    (hcircle : CircleCanon circle) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f STRIDE openings at_off circle =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f STRIDE openings at_off circle ∧
    (∀ out, AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f STRIDE openings at_off circle = Result.ok out →
      ∀ k < 4, ∀ q, out.val[k]? = some q → CanonF q) := by
  have hbc : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS = AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS; rfl
  have hfb : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES; rfl
  have hgb : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES; rfl
  have hc1p : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES; rw [hbc, hfb]
  have hc2p : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES; rw [hfb]
  have hc1l : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES; rw [hc1p]
  have hc2l : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES; rw [hc2p]
  have hfl : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES; rw [hgb]
  have hob_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES =
      AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
    rw [hc1l, hc2l, hfl]
  have hq_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hz_eq : AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2.aspis_core.field.quintic.Quintic.ZERO := by
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO; rfl
  have hq21 : AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f
  dsimp only
  rw [hob_eq, hq_eq, hz_eq, hq21]
  apply bind_eq_and_spec; intro ob hob
  apply bind_eq_and_spec; intro cnt _
  have hinit : LaneMRel (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32) := by
    intro idx hidx xn xo hxn hxo
    have hrep : (Array.repeat 21#usize 0#u32).val[idx]? = some 0#u32 := by
      rw [Array.repeat, Array.from_val, List.getElem?_replicate]
      simp only [UScalar.ofNatCore_val_eq, hidx, ↓reduceIte]
    rw [hrep] at hxn hxo; cases hxn; cases hxo
    exact ⟨by decide, by decide, rfl⟩
  have hbranch : ∀ (en : Usize), en.val ≤ 21 →
      (do
        let (m01, m11, m21, m31) ← AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE ob
          { start := 0#usize, «end» := en } openings at_off
          (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
          (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle
          (Array.make 4#usize [m01, m11, m21, m31])
          (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize) =
      (do
        let (m01, m11, m21, m31) ← AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE ob
          { start := 0#usize, «end» := en } openings at_off
          (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
          (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle
          (Array.make 4#usize [m01, m11, m21, m31])
          (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize) ∧
      (∀ out,
        (do
          let (m01, m11, m21, m31) ← AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop0 STRIDE ob
            { start := 0#usize, «end» := en } openings at_off
            (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
            (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32)
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.lane_vals_f_loop1 circle
            (Array.make 4#usize [m01, m11, m21, m31])
            (Array.repeat 4#usize AspisV2.aspis_core.field.quintic.Quintic.ZERO) 0#usize) = Result.ok out →
        ∀ k < 4, ∀ q, out.val[k]? = some q → CanonF q) := by
    intro en hen
    rcases lane_vals_f_loop0_rel STRIDE ob openings at_off (hopen ob hob) en hen en.val 0#usize
        _ _ _ _ _ _ _ _ (by simp) (by simp) hinit hinit hinit hinit with
      ⟨r0n, r1n, r2n, r3n, r0o, r1o, r2o, r3o, hn, ho, hr0, hr1, hr2, hr3⟩ | ⟨e, k, hn, ho⟩ | ⟨hn, ho⟩
    · rw [hn, ho]; simp only [Bind.bind, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      obtain ⟨out, houtn, houto, cout⟩ := lane_vals_f_loop1_eq_of_rel circle hcircle r0n r1n r2n r3n r0o r1o r2o r3o hr0 hr1 hr2 hr3
      rw [houtn, houto]
      exact ⟨rfl, fun out' h => by rw [Result.ok.injEq] at h; subst h; exact cout⟩
    · rw [hn, ho]; cases e
      refine ⟨by simp only [Bind.bind, Aeneas.Std.bind_vis]; congr 1; funext r; exact PEmpty.elim r,
        fun _ h => by simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)⟩
    · rw [hn, ho]
      exact ⟨by simp only [Bind.bind, Aeneas.Std.bind_div],
        fun _ h => by simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)⟩
  by_cases hlt : cnt < 21#usize
  · simp only [hlt, ↓reduceIte, Aeneas.Std.bind_ok]
    exact hbranch cnt (by have : cnt.val < (21#usize).val := hlt; simp only [UScalar.ofNatCore_val_eq] at this; omega)
  · simp only [hlt, ↓reduceIte, Aeneas.Std.bind_ok]
    exact hbranch 21#usize (by decide)

#print axioms lane_vals_f_group4_no_overflow
#print axioms lane_vals_f_loop0_rel
#print axioms lane_vals_f_loop1_inner4_spec
#print axioms lane_vals_f_loop1_foldpin_20
#print axioms lane_vals_f_loop1_old_21
#print axioms lane_vals_f_eq_of_canon

end V2.NKRefine.FoldpinLaneVals
