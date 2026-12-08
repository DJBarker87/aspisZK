import R2LGlueEmittedExistence
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std ProverAspis Classical
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PVSim.Causal PVSim.Prelude PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits
attribute [local instance] Classical.propDecidable

/-!
# Discharging Pure Helpers in Stages 1–4 and `hbal`

Proves the deterministic, oracle-free Rust helper calls in Stages 1–4 and `hbal` directly from
their Aeneas definitions, without any Aspis-code assumptions:
- `StateOnlyTraceFoundation.clone` (`hclone`)
- `core.array.from_fn 1024#usize` for `closure_3` and `closure_4` (`hg_fn`, `hh1_fn`)
- `QM31.eq QM31.ZERO QM31.ZERO = ok true` (`hq_zero_eq`)
- `alloc.vec.from_elem` for `29#usize` copies of `Array.repeat 1024#usize WideExact.ZERO` (`hmsgs`)
- `Array.index_usize built.columns 26#usize` (`hbal` part 1)
- `state_only_copy_helper_sum` totality (`hbal` part 2)
- `prover.is_some_zero` exact characterization (`hbal` part 3, via `is_some_zero_eq_decide`)
-/

/-- Helper: extract existential `ok` witness from an Aeneas WP `spec` statement. -/
theorem exists_of_wp_spec {A : Type _} {m : Aeneas.Std.Result A} {p : A → Prop}
    (h : Aeneas.Std.WP.spec m p) : ∃ value, m = Aeneas.Std.Result.ok value ∧ p value := by
  cases m with
  | ret value => exact ⟨value, rfl, (Aeneas.Std.WP.spec_ok value).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis effect k => exact (Aeneas.Std.WP.spec_vis effect k |>.mp h).elim

/-- `hclone`: `StateOnlyTraceFoundation.clone` always returns `ok self`. -/
theorem state_only_trace_foundation_clone_eq
    (self : aspis_statement.state_only_trace.StateOnlyTraceFoundation) :
    aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone self =
      Aeneas.Std.Result.ok self := by
  unfold aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
  have hvec : ∀ v ∈ self.c1.val,
      (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone).clone v =
        Aeneas.Std.Result.ok v := by
    intro v _
    change alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v = _
    unfold alloc.vec.CloneVec.clone
    have hsp : Slice.clone aspis_core.field.M31.Insts.CoreCloneClone.clone v.slice
        ⦃ s' => v.slice = s' ⦄ := Slice.clone_spec (fun _ _ => rfl)
    obtain ⟨s', hs', heq⟩ := exists_of_wp_spec hsp
    simp [hs', ← heq]
  have hsp := core.array.CloneArray.clone_spec
    (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone) self.c1 hvec
  obtain ⟨a, ha, heq⟩ := exists_of_wp_spec hsp
  simp [ha, ← heq]

/-- `hd_fn`: whenever `Vec.len v = 1024#usize`, `core.array.from_fn 1024#usize` with
`prove_masked_with_attempt.closure_2` returns `ok (Array.from v.val hv)` for every
`AttemptCheck` instance `C`. -/
theorem from_fn_closure2_eq
    (st : StateOnlyMaskNonceStore Store)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) v =
      Aeneas.Std.Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Aeneas.Std.Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq, Slice.from_val]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_tc_eq, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

/-- `hg_fn`: whenever `Vec.len v = 1024#usize`, `core.array.from_fn 1024#usize` with
`prove_masked_with_attempt.closure_3` returns `ok (Array.from v.val hv)` for every
`AttemptCheck` instance `C`. -/
theorem from_fn_closure3_eq
    (st : StateOnlyMaskNonceStore Store)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) v =
      Aeneas.Std.Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Aeneas.Std.Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq, Slice.from_val]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_tc_eq, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

/-- `hh1_fn`: whenever `Vec.len v = 1024#usize`, `core.array.from_fn 1024#usize` with
`prove_masked_with_attempt.closure_4` returns `ok (Array.from v.val hv)` for every
`AttemptCheck` instance `C`. -/
theorem from_fn_closure4_eq
    (st : StateOnlyMaskNonceStore Store)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst st) v =
      Aeneas.Std.Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Aeneas.Std.Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq, Slice.from_val]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_tc_eq, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

/-- `hq_zero_eq`: `QM31.eq QM31.ZERO QM31.ZERO = ok true`. -/
theorem qm31_zero_eq_zero :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
      aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = Aeneas.Std.Result.ok true := by
  rw [qm31_eq_decide]
  simp

/-- `hmsgs`: `alloc.vec.from_elem` of 29 copies of `Array.repeat 1024#usize WideExact.ZERO`
always succeeds. -/
theorem vec_from_elem_29_wide_exact_ok :
    ∃ messages0,
      alloc.vec.from_elem
        (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize =
        Aeneas.Std.Result.ok messages0 := by
  have hcl :
      (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone).clone
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) =
        Aeneas.Std.Result.ok (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
    have hsp := core.array.CloneArray.clone_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone
      (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO)
      (fun _ _ => rfl)
    obtain ⟨a, ha, heq⟩ := exists_of_wp_spec hsp
    simpa [heq] using ha
  have hsp := alloc.vec.from_elem_spec
    (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
    (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize hcl
  obtain ⟨v, hv, _⟩ := exists_of_wp_spec hsp
  exact ⟨v, hv⟩

/-- `hbal` part 1: indexing column 26 of `built.columns : Array (Vec QM31) 29#usize` always succeeds. -/
theorem built_columns_index_26_ok {H : Type} (built : host_semantic.BuiltSemantics H) :
    ∃ v1, Array.index_usize built.columns 26#usize = Aeneas.Std.Result.ok v1 := by
  have hlt : (26#usize).val < built.columns.val.length := by
    rw [built.columns.property]; decide
  refine ⟨built.columns.val[(26#usize).val]'hlt, ?_⟩
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]

private theorem trace_rows_eq_1024 (_platform : I1.PlatformWord64) :
    aspis_statement.trace_v4.TRACE_ROWS = Aeneas.Std.Result.ok 1024#usize := by
  unfold aspis_statement.trace_v4.TRACE_ROWS
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 10#i32
    (by decide) (by decide) (by decide) 1024#usize (by decide)

private theorem m31_add_total (a b : aspis_core.field.M31) :
    ∃ c, aspis_core.field.M31.add a b = Aeneas.Std.Result.ok c := by
  simp only [aspis_core.field.M31.add, lift, bind_tc_eq, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

private theorem cm31_add_total (a b : aspis_core.field.CM31) :
    ∃ c, aspis_core.field.CM31.add a b = Aeneas.Std.Result.ok c := by
  unfold aspis_core.field.CM31.add
  obtain ⟨m, hm⟩ := m31_add_total a.a b.a
  obtain ⟨m1, hm1⟩ := m31_add_total a.b b.b
  exact ⟨{ a := m, b := m1 }, by simp [hm, hm1]⟩

private theorem qm31_add_total (a b : aspis_core.field.QM31) :
    ∃ c, aspis_core.field.QM31.add a b = Aeneas.Std.Result.ok c := by
  unfold aspis_core.field.QM31.add
  obtain ⟨c0, hc0⟩ := cm31_add_total a.c0 b.c0
  obtain ⟨c1, hc1⟩ := cm31_add_total a.c1 b.c1
  exact ⟨{ c0 := c0, c1 := c1 }, by simp [hc0, hc1]⟩

private theorem state_only_copy_helper_sum_loop_total (platform : I1.PlatformWord64)
    (h1 : Slice aspis_core.field.QM31) (hlen : h1.val.length = 1024) :
    ∀ n (sum : aspis_core.field.QM31) (row : Usize), row.val + n = 1024 →
      ∃ out, aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
        1024#usize h1 sum row = Aeneas.Std.Result.ok out := by
  intro n
  induction n with
  | zero =>
    intro sum row hrow
    have hnotlt : ¬ (row < 1024#usize) := by
      change ¬ row.val < (1024#usize).val
      have : (1024#usize).val = 1024 := by decide
      omega
    refine ⟨sum, ?_⟩
    unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
    rw [loop]
    simp [aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body, hnotlt]
  | succ m ih =>
    intro sum row hrow
    have h1024 : (1024#usize).val = 1024 := by decide
    have hlt : row < 1024#usize := by
      change row.val < (1024#usize).val; omega
    have hidx : Slice.index_usize h1 row = Aeneas.Std.Result.ok (h1.val[row.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    obtain ⟨sum1, hsum1⟩ := qm31_add_total sum (h1.val[row.val]'(by omega))
    have hstep : (Std.Usize.wrapping_add row 1#usize).val = row.val + 1 :=
      usize_add_one_eq platform row (by omega)
    obtain ⟨out, hout⟩ := ih sum1 (Std.Usize.wrapping_add row 1#usize) (by omega)
    have hbody : aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body
        1024#usize h1 sum row =
        Aeneas.Std.Result.ok (ControlFlow.cont (sum1, Std.Usize.wrapping_add row 1#usize)) := by
      unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body
      simp only [hlt, ↓reduceIte, hidx, hsum1, lift, bind_tc_eq, bind_ok]
    refine ⟨out, ?_⟩
    unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
    rw [loop]
    simp only [uncurry_apply_pair, hbody, bind_tc_eq, bind_ok]
    exact hout

/-- `hbal` part 2: `state_only_copy_helper_sum` is unconditionally total on every `Slice QM31`
under `PlatformWord64`. -/
theorem state_only_copy_helper_sum_total (platform : I1.PlatformWord64)
    (h1 : Slice aspis_core.field.QM31) :
    ∃ o, aspis_statement.state_only_semantic.state_only_copy_helper_sum h1 = Aeneas.Std.Result.ok o := by
  unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum
  simp only [trace_rows_eq_1024 platform, bind_tc_eq, bind_ok]
  by_cases hne : Slice.len h1 != 1024#usize
  · exact ⟨none, by simp [hne]⟩
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hlen : h1.val.length = 1024 := by simpa [bne_iff_ne] using hne
    obtain ⟨out, hout⟩ := state_only_copy_helper_sum_loop_total platform h1 hlen
      1024 aspis_core.field.QM31.ZERO 0#usize (by decide)
    exact ⟨some out, by simp [hout]⟩

#print axioms state_only_trace_foundation_clone_eq
#print axioms from_fn_closure3_eq
#print axioms from_fn_closure4_eq
#print axioms qm31_zero_eq_zero
#print axioms vec_from_elem_29_wide_exact_ok
#print axioms built_columns_index_26_ok
#print axioms state_only_copy_helper_sum_total

end PTOP.R2L.Glue
