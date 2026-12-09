import Pin3ConFieldTotal

set_option maxRecDepth 16384

noncomputable section

namespace Pin3Con

open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Small Usize / Range / Array helpers -/

private theorem usize_two_pow_ge_p : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by omega) System.Platform.le_numBits

private theorem usize_add_one_val_p (v : Usize) (h : v.val + 1 < 2 ^ 32) :
    (Std.Usize.wrapping_add v 1#usize).val = v.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have h1 : (1#usize).val = 1 := rfl
  have h2 := usize_two_pow_ge_p
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem usize_add_val_p (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have h2 := usize_two_pow_ge_p
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem usize_mul_val_p (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h2 := usize_two_pow_ge_p
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem usize_sub_val_p (a b : Usize) (hle : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hlt : a.val < 2 ^ System.Platform.numBits := a.bv.isLt
  have hltb : b.val < 2 ^ System.Platform.numBits := b.bv.isLt
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq]
  have heq : a.val + (2 ^ System.Platform.numBits - b.val) =
      (a.val - b.val) + 2 ^ System.Platform.numBits := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem range_next_lt_p (it : core.ops.range.Range Usize)
    (hlt : it.start.val < it.«end».val) (hsmall : it.start.val < 2 ^ 31) :
    ∃ it1 : core.ops.range.Range Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, it1) ∧
      it1.start.val = it.start.val + 1 ∧ it1.«end» = it.«end» := by
  have hmax : it.start.val < UScalar.max .Usize := by
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := usize_two_pow_ge_p
    omega
  have hlt_size : it.start.val + 1 < 2 ^ System.Platform.numBits := by
    have hp := usize_two_pow_ge_p; omega
  refine ⟨{ start := UScalar.ofNatCore (it.start.val + 1) hlt_size, «end» := it.«end» }, ?_, ?_, rfl⟩
  · simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
      core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
      core.cmp.impls.PartialOrdUsize.lt, hmax, hlt]
  · simp

private theorem range_next_done_p (it : core.ops.range.Range Usize)
    (hge : ¬ (it.start.val < it.«end».val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, hge]

theorem array_index_mut_total' {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    ∃ x back, Array.index_mut_usize a i = ok (x, back) := by
  obtain ⟨x, hx⟩ := array_index_total' a i hi
  exact ⟨x, a.set i, by simp [Array.index_mut_usize, hx, bind_tc_eq, bind_ok]⟩

theorem from_fn_total_usize {α F : Type} (n : Usize)
    (inst : core.ops.function.FnMut F Usize α) (state : F)
    (hstep : ∀ i : Usize, i.val < n.val → ∃ y, inst.call_mut state i = ok (y, state)) :
    ∃ arr : Array α n, core.array.from_fn n inst state = ok arr :=
  from_fn_total n inst state (fun i => hstep (UScalar.ofNatCore i.val (by have := n.hBounds; omega)) (by simp))

theorem array_from_fn_copy_total {T F : Type} (N : Usize) (hN : N.val < 2 ^ 31)
    (copyInst : core.marker.Copy T)
    (fnInst : core.ops.function.FnMut F Usize T)
    (init : T) (state : F)
    (hstep : ∀ i : Usize, i.val < N.val → ∃ t, fnInst.call_mut state i = ok (t, state)) :
    ∃ out, aspis_statement.array_from_fn_copy N copyInst fnInst init state = ok out := by
  have hloop : ∀ (k : Nat) (i : Usize) (out : Array T N),
      i.val + k = N.val →
      ∃ res, aspis_statement.array_from_fn_copy_loop fnInst state out i = ok res := by
    intro k
    induction k with
    | zero =>
      intro i out hsum
      unfold aspis_statement.array_from_fn_copy_loop
      have hlt : ¬ (i < N) := by change ¬ (i.val < N.val); omega
      refine ⟨out, Pin3Fold.loop_done_step _ _ out ?_⟩
      dsimp only
      unfold aspis_statement.array_from_fn_copy_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro i out hsum
      unfold aspis_statement.array_from_fn_copy_loop
      have hlt : i < N := by change i.val < N.val; omega
      obtain ⟨t, ht⟩ := hstep i (by omega)
      obtain ⟨a, ha⟩ := array_update_total' out i t (by omega)
      set i1 : Usize := Std.Usize.wrapping_add i 1#usize
      have hi1 : i1.val = i.val + 1 := usize_add_one_val_p i (by omega)
      obtain ⟨res, hres⟩ := ih i1 a (by omega)
      refine ⟨res, Pin3Fold.loop_cont_step _ _ (state, a, i1) _ ?_ hres⟩
      dsimp only
      unfold aspis_statement.array_from_fn_copy_loop.body
      simp [hlt, ht, ha, lift, bind_tc_eq, bind_ok, i1]
  unfold aspis_statement.array_from_fn_copy
  exact hloop N.val 0#usize (Array.repeat N init) (by simp)

/-! ## Field helpers: `qm31_from_karatsuba_channel_sums`, `qm31_sum_products3_prepared`, `qm31_pack_base4`, `qm31_m31_dot` -/

theorem qm31_from_karatsuba_channel_sums_total
    (sums : Array (Array U64 3#usize) 3#usize) :
    ∃ q, aspis_core.field.qm31_from_karatsuba_channel_sums sums = ok q := by
  have hcl : ∀ a : Array U64 3#usize,
      ∃ c, aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call () a = ok c := by
    intro a
    unfold aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call
    obtain ⟨i0, hi0⟩ := array_index_total' a 0#usize (by decide)
    obtain ⟨m0, hm0⟩ := m31_reduce_u64_total i0
    obtain ⟨i1, hi1⟩ := array_index_total' a 1#usize (by decide)
    obtain ⟨m1, hm1⟩ := m31_reduce_u64_total i1
    obtain ⟨i2, hi2⟩ := array_index_total' a 2#usize (by decide)
    obtain ⟨m2, hm2⟩ := m31_reduce_u64_total i2
    obtain ⟨m, hm⟩ := m31_sub_total m0 m1
    obtain ⟨m3, hm3⟩ := m31_sub_total m2 m0
    obtain ⟨m4, hm4⟩ := m31_sub_total m3 m1
    exact ⟨{ a := m, b := m4 },
      by simp only [hi0, hm0, hi1, hm1, hi2, hm2, hm, hm3, hm4, bind_tc_eq, bind_ok]⟩
  unfold aspis_core.field.qm31_from_karatsuba_channel_sums
  obtain ⟨a0, ha0⟩ := array_index_total' sums 0#usize (by decide)
  obtain ⟨m0, hm0⟩ := hcl a0
  obtain ⟨a1, ha1⟩ := array_index_total' sums 1#usize (by decide)
  obtain ⟨m1, hm1⟩ := hcl a1
  obtain ⟨a2, ha2⟩ := array_index_total' sums 2#usize (by decide)
  obtain ⟨m2, hm2⟩ := hcl a2
  obtain ⟨c, hc⟩ := mul_by_r_total m1
  obtain ⟨c1, hc1⟩ := cm31_add_total m0 c
  obtain ⟨c2, hc2⟩ := cm31_sub_total m2 m0
  obtain ⟨c3, hc3⟩ := cm31_sub_total c2 m1
  exact ⟨{ c0 := c1, c1 := c3 },
    by simp only [ha0, hm0, ha1, hm1, ha2, hm2, hc, hc1, hc2, hc3, bind_tc_eq, bind_ok]⟩

theorem qm31_sum_products3_prepared_total
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize)
    (right : Array aspis_core.field.QM31 3#usize) :
    ∃ q, aspis_core.field.qm31_sum_products3_prepared left right = ok q := by
  have hloop2 : ∀ (idx comp : Usize) (hidx : idx.val < 3) (hcomp : comp.val < 3)
      (rc : Array (Array aspis_core.field.M31 3#usize) 3#usize)
      (k : Nat) (it : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize),
      it.«end».val = 3 → it.start.val + k = 3 →
      ∃ out, aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0 it left sums idx rc comp = ok out := by
    intro idx comp hidx hcomp rc k
    induction k with
    | zero =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
      refine ⟨sums, Pin3Fold.loop_done_step _ _ sums ?_⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨pqm, hpqm⟩ := array_index_total' left idx (by change idx.val < 3; omega)
      obtain ⟨a, ha⟩ := array_index_total' pqm.components comp (by change comp.val < 3; omega)
      obtain ⟨m, hm⟩ := array_index_total' a it.start (by change it.start.val < 3; omega)
      obtain ⟨a1, ha1⟩ := array_index_total' rc comp (by change comp.val < 3; omega)
      obtain ⟨m1, hm1⟩ := array_index_total' a1 it.start (by change it.start.val < 3; omega)
      obtain ⟨a2, ha2⟩ := array_index_total' sums comp (by change comp.val < 3; omega)
      obtain ⟨i3, hi3⟩ := array_index_total' a2 it.start (by change it.start.val < 3; omega)
      obtain ⟨a3, back, hmut⟩ := array_index_mut_total' sums comp (by change comp.val < 3; omega)
      set i4 : U64 := Std.U64.wrapping_add i3 (Std.U64.wrapping_mul (UScalar.cast .U64 m) (UScalar.cast .U64 m1))
      obtain ⟨a4, ha4⟩ := array_update_total' a3 it.start i4 (by change it.start.val < 3; omega)
      obtain ⟨out, hout⟩ := ih it1 (back a4) (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, back a4) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body
      simp [hnext, hpqm, ha, hm, ha1, hm1, ha2, hi3, hmut, ha4, lift, bind_tc_eq, bind_ok, i4]
  have hloop1 : ∀ (idx : Usize) (hidx : idx.val < 3)
      (rc : Array (Array aspis_core.field.M31 3#usize) 3#usize)
      (k : Nat) (it : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize),
      it.«end».val = 3 → it.start.val + k = 3 →
      ∃ out, aspis_core.field.qm31_sum_products3_prepared_loop0_loop0 it left sums idx rc = ok out := by
    intro idx hidx rc k
    induction k with
    | zero =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
      refine ⟨sums, Pin3Fold.loop_done_step _ _ sums ?_⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨sums1, hsums1⟩ := hloop2 idx it.start hidx (by omega) rc 3
        { start := 0#usize, «end» := 3#usize } sums (by decide) (by decide)
      obtain ⟨out, hout⟩ := ih it1 sums1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, sums1) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body
      simp [hnext, hsums1, bind_tc_eq, bind_ok]
  have hloop0 : ∀ (k : Nat) (it : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize),
      it.«end».val = 3 → it.start.val + k = 3 →
      ∃ out, aspis_core.field.qm31_sum_products3_prepared_loop0 it left right sums = ok out := by
    intro k
    induction k with
    | zero =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0
      refine ⟨sums, Pin3Fold.loop_done_step _ _ sums ?_⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' right it.start (by change it.start.val < 3; omega)
      obtain ⟨rs, hrs⟩ := cm31_add_total q.c0 q.c1
      obtain ⟨m, hm⟩ := m31_add_total q.c0.a q.c0.b
      obtain ⟨m1, hm1⟩ := m31_add_total q.c1.a q.c1.b
      obtain ⟨m2, hm2⟩ := m31_add_total rs.a rs.b
      obtain ⟨sums1, hsums1⟩ := hloop1 it.start (by omega)
        (Array.make 3#usize [
          Array.make 3#usize [q.c0.a, q.c0.b, m],
          Array.make 3#usize [q.c1.a, q.c1.b, m1],
          Array.make 3#usize [rs.a, rs.b, m2]])
        3 { start := 0#usize, «end» := 3#usize } sums (by decide) (by decide)
      obtain ⟨out, hout⟩ := ih it1 sums1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, sums1) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.field.qm31_sum_products3_prepared_loop0.body
      simp [hnext, hq, hrs, hm, hm1, hm2, hsums1, bind_tc_eq, bind_ok]
  unfold aspis_core.field.qm31_sum_products3_prepared
  obtain ⟨sums1, hsums1⟩ := hloop0 3 { start := 0#usize, «end» := 3#usize }
    (Array.repeat 3#usize (Array.repeat 3#usize 0#u64)) (by decide) (by decide)
  obtain ⟨out, hout⟩ := qm31_from_karatsuba_channel_sums_total sums1
  exact ⟨out, by simp only [hsums1, hout, bind_tc_eq, bind_ok]⟩

theorem qm31_pack_base4_total (values : Slice aspis_core.field.QM31)
    (hlen : values.val.length ≤ 4) :
    ∃ q, aspis_core.field.qm31_pack_base4 values = ok q := by
  unfold aspis_core.field.qm31_pack_base4
  have hle : Slice.len values ≤ 4#usize := by
    change values.val.length ≤ 4; exact hlen
  have hm : massert (Slice.len values <= 4#usize) = ok () := by
    simp [massert, hle]
  set padded := Array.repeat 4#usize aspis_core.field.QM31.ZERO
  have himut : ∃ s back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31))
        padded { «end» := Slice.len values } = ok (s, back) ∧
      s.val.length = values.val.length := by
    simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
    have hcond : (Slice.len values).val ≤ padded.to_slice.length := by
      simp [Array.to_slice, padded, Slice.len]; exact hlen
    split
    · simp only [bind_tc_eq, bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      simp [Slice.from_val, Array.to_slice, List.slice, Slice.len, padded.property]
      omega
    · exfalso; rename_i hneg; exact hneg hcond
  obtain ⟨s, back, himut_eq, hslen⟩ := himut
  have hcopy : ∃ s1,
      core.slice.Slice.copy_from_slice aspis_core.field.QM31.Insts.CoreMarkerCopy s values = ok s1 := by
    unfold core.slice.Slice.copy_from_slice
    have hlen_eq : s.length = values.length := by simp [Slice.length, hslen]
    exact ⟨values, by simp [hlen_eq]⟩
  obtain ⟨s1, hcopy_eq⟩ := hcopy
  set padded1 := back s1
  obtain ⟨v0, hv0⟩ := array_index_total' padded1 0#usize (by decide)
  obtain ⟨v1, hv1⟩ := array_index_total' padded1 1#usize (by decide)
  obtain ⟨v2, hv2⟩ := array_index_total' padded1 2#usize (by decide)
  obtain ⟨v3, hv3⟩ := array_index_total' padded1 3#usize (by decide)
  simp only [hm, show Array.repeat 4#usize aspis_core.field.QM31.ZERO = padded from rfl,
    himut_eq, bind_tc_eq, bind_ok]
  simp [hcopy_eq, show back s1 = padded1 from rfl, hv0, hv1, hv2, hv3,
    aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call,
    lift, bind_tc_eq, bind_ok]
  have hrb : ∀ {α β : Type} {m : Result α} {f : α → Result β},
      (∃ a, m = ok a) → (∀ a, ∃ b, f a = ok b) → ∃ b, (do let a ← m; f a) = ok b := by
    intro α β m f ⟨a, ha⟩ hf
    obtain ⟨b, hb⟩ := hf a
    exact ⟨b, by simp [ha, hb, bind_tc_eq, bind_ok]⟩
  refine hrb (m31_reduce_u64_total _) (fun m =>
    hrb (m31_reduce_u64_total _) (fun m1 =>
    hrb (cm31_new_total m m1) (fun c =>
    hrb (m31_reduce_u64_total _) (fun m2 =>
    hrb (m31_reduce_u64_total _) (fun m3 =>
    hrb (cm31_new_total m2 m3) (fun c1 => ⟨{ c0 := c, c1 }, rfl⟩))))))

theorem qm31_m31_dot_7_total
    (weights : Slice aspis_core.field.QM31) (values : Slice aspis_core.field.M31)
    (hw : weights.val.length = 7) (hv : values.val.length = 7) :
    ∃ q, aspis_core.field.qm31_m31_dot weights values = ok q := by
  have hinner0 : ∀ (k : Nat) (it : core.ops.range.Range Usize) (raw : Array U64 4#usize),
      it.«end».val ≤ 7 → it.start.val + k = it.«end».val →
      ∃ out, aspis_core.field.qm31_m31_dot_loop1_loop0 it weights values raw = ok out := by
    intro k
    induction k with
    | zero =>
      intro it raw hend hsum
      unfold aspis_core.field.qm31_m31_dot_loop1_loop0
      refine ⟨raw, Pin3Fold.loop_done_step _ _ raw ?_⟩
      dsimp only
      unfold aspis_core.field.qm31_m31_dot_loop1_loop0.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it raw hend hsum
      unfold aspis_core.field.qm31_m31_dot_loop1_loop0
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨w, hw0⟩ := slice_index_total' weights it.start (by omega)
      obtain ⟨m, hm0⟩ := slice_index_total' values it.start (by omega)
      obtain ⟨i4, hi4⟩ := array_index_total' raw 0#usize (by decide)
      obtain ⟨r1, hr1⟩ := array_update_total' raw 0#usize
        (i4.wrapping_add (U64.wrapping_mul (UScalar.cast .U64 w.c0.a) (UScalar.cast .U64 m))) (by decide)
      obtain ⟨i9, hi9⟩ := array_index_total' r1 1#usize (by decide)
      obtain ⟨r2, hr2⟩ := array_update_total' r1 1#usize
        (i9.wrapping_add (U64.wrapping_mul (UScalar.cast .U64 w.c0.b) (UScalar.cast .U64 m))) (by decide)
      obtain ⟨i14, hi14⟩ := array_index_total' r2 2#usize (by decide)
      obtain ⟨r3, hr3⟩ := array_update_total' r2 2#usize
        (i14.wrapping_add (U64.wrapping_mul (UScalar.cast .U64 w.c1.a) (UScalar.cast .U64 m))) (by decide)
      obtain ⟨i19, hi19⟩ := array_index_total' r3 3#usize (by decide)
      obtain ⟨r4, hr4⟩ := array_update_total' r3 3#usize
        (i19.wrapping_add (U64.wrapping_mul (UScalar.cast .U64 w.c1.b) (UScalar.cast .U64 m))) (by decide)
      obtain ⟨out, hout⟩ := ih it1 r4 (by rw [hend1]; exact hend) (by rw [hend1]; omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, r4) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.field.qm31_m31_dot_loop1_loop0.body
      simp [hnext, hw0, hm0, hi4, hr1, hi9, hr2, hi14, hr3, hi19, hr4, lift, bind_tc_eq, bind_ok]
  have hinner1 : ∀ (raw : Array U64 4#usize) (k : Nat) (it : core.ops.range.Range Usize) (sums : Array U64 4#usize),
      it.«end».val = 4 → it.start.val + k = 4 →
      ∃ out, aspis_core.field.qm31_m31_dot_loop1_loop1 it sums raw = ok out := by
    intro raw k
    induction k with
    | zero =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_m31_dot_loop1_loop1
      refine ⟨sums, Pin3Fold.loop_done_step _ _ sums ?_⟩
      dsimp only
      unfold aspis_core.field.qm31_m31_dot_loop1_loop1.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sums hend hsum
      unfold aspis_core.field.qm31_m31_dot_loop1_loop1
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨i, hi⟩ := array_index_total' raw it.start (by change it.start.val < 4; omega)
      obtain ⟨m, hm⟩ := m31_reduce_u64_total i
      obtain ⟨i2, hi2⟩ := array_index_total' sums it.start (by change it.start.val < 4; omega)
      obtain ⟨a, ha⟩ := array_update_total' sums it.start (i2.wrapping_add (UScalar.cast .U64 m))
        (by change it.start.val < 4; omega)
      obtain ⟨out, hout⟩ := ih it1 a (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, a) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.field.qm31_m31_dot_loop1_loop1.body
      simp [hnext, hi, hm, hi2, ha, lift, bind_tc_eq, bind_ok]
  have hmax7 : ∀ x : Nat, x ≤ 7 → x < UScalar.max .Usize := by
    intro x hx
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := usize_two_pow_ge_p
    omega
  have hstep0 : core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { iter := { start := 0#usize, «end» := 7#usize }, step_by := 4#usize } =
      ok (some 0#usize, { iter := { start := 4#usize, «end» := 7#usize }, step_by := 4#usize }) := by
    have h0 := hmax7 0 (by omega); have h1 := hmax7 1 (by omega)
    have h2 := hmax7 2 (by omega); have h3 := hmax7 3 (by omega)
    simp [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.adapters.step_by.skipN,
      core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.forward_checked, core.cmp.impls.PartialOrdUsize.lt, h0, h1, h2, h3]
  have hstep4 : core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { iter := { start := 4#usize, «end» := 7#usize }, step_by := 4#usize } =
      ok (some 4#usize, { iter := { start := 7#usize, «end» := 7#usize }, step_by := 4#usize }) := by
    have h4 := hmax7 4 (by omega); have h5 := hmax7 5 (by omega); have h6 := hmax7 6 (by omega)
    simp [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.adapters.step_by.skipN,
      core.iter.range.IteratorRange.next, core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.forward_checked, core.cmp.impls.PartialOrdUsize.lt, h4, h5, h6]
  have hstep7 : core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { iter := { start := 7#usize, «end» := 7#usize }, step_by := 4#usize } =
      ok (none, { iter := { start := 7#usize, «end» := 7#usize }, step_by := 4#usize }) := by
    simp [core.iter.adapters.step_by.IteratorStepBy.next, core.iter.range.IteratorRange.next,
      core.iter.range.StepUsize, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt]
  have hlen_w : Slice.len weights = 7#usize := UScalar.eq_of_val_eq hw
  have hlen_v : Slice.len values = 7#usize := UScalar.eq_of_val_eq hv
  have hsums_loop : ∀ sums0 : Array U64 4#usize,
      ∃ sums1, aspis_core.field.qm31_m31_dot_loop1
        { iter := { start := 0#usize, «end» := 7#usize }, step_by := 4#usize } weights values sums0 = ok sums1 := by
    intro sums0
    obtain ⟨raw1, hraw1⟩ := hinner0 4 { start := 0#usize, «end» := 4#usize } (Array.repeat 4#usize 0#u64) (by decide) (by decide)
    obtain ⟨sums1, hsums1⟩ := hinner1 raw1 4 { start := 0#usize, «end» := 4#usize } sums0 (by decide) (by decide)
    obtain ⟨raw2, hraw2⟩ := hinner0 3 { start := 4#usize, «end» := 7#usize } (Array.repeat 4#usize 0#u64) (by decide) (by decide)
    obtain ⟨sums2, hsums2⟩ := hinner1 raw2 4 { start := 0#usize, «end» := 4#usize } sums1 (by decide) (by decide)
    refine ⟨sums2, ?_⟩
    unfold aspis_core.field.qm31_m31_dot_loop1
    refine Pin3Fold.loop_cont_step _ _ ({ iter := { start := 4#usize, «end» := 7#usize }, step_by := 4#usize }, sums1) _ ?_ ?_
    · dsimp only
      unfold aspis_core.field.qm31_m31_dot_loop1.body
      have hmin0 : core.cmp.impls.OrdUsize.min (Std.Usize.wrapping_add 0#usize 4#usize) 7#usize = 4#usize := by
        have ha : Std.Usize.wrapping_add 0#usize 4#usize = 4#usize :=
          UScalar.eq_of_val_eq (usize_add_val_p 0#usize 4#usize (by decide))
        rw [ha]; simp [core.cmp.impls.OrdUsize.min]
      simp [hstep0, hlen_w, hmin0, hraw1, hsums1, lift, bind_tc_eq, bind_ok]
    · refine Pin3Fold.loop_cont_step _ _ ({ iter := { start := 7#usize, «end» := 7#usize }, step_by := 4#usize }, sums2) _ ?_ ?_
      · dsimp only
        unfold aspis_core.field.qm31_m31_dot_loop1.body
        have hmin4 : core.cmp.impls.OrdUsize.min (Std.Usize.wrapping_add 4#usize 4#usize) 7#usize = 7#usize := by
          have ha : Std.Usize.wrapping_add 4#usize 4#usize = 8#usize :=
            UScalar.eq_of_val_eq (usize_add_val_p 4#usize 4#usize (by decide))
          rw [ha]; simp [core.cmp.impls.OrdUsize.min]
        simp [hstep4, hlen_w, hmin4, hraw2, hsums2, lift, bind_tc_eq, bind_ok]
      · refine Pin3Fold.loop_done_step _ _ sums2 ?_
        dsimp only
        unfold aspis_core.field.qm31_m31_dot_loop1.body
        simp [hstep7, bind_tc_eq, bind_ok]
  unfold aspis_core.field.qm31_m31_dot
  rw [hlen_w, hlen_v]
  have hm : massert (7#usize = 7#usize) = ok () := by simp [massert]
  have hgt : ¬ (7#usize <= 4#usize) := by decide
  obtain ⟨sums1, hsums1⟩ := hsums_loop (Array.repeat 4#usize 0#u64)
  obtain ⟨i2, hi2⟩ := array_index_total' sums1 0#usize (by decide)
  obtain ⟨m, hm0⟩ := m31_reduce_u64_total i2
  obtain ⟨i3, hi3⟩ := array_index_total' sums1 1#usize (by decide)
  obtain ⟨m1, hm1⟩ := m31_reduce_u64_total i3
  obtain ⟨c, hc⟩ := cm31_new_total m m1
  obtain ⟨i4, hi4⟩ := array_index_total' sums1 2#usize (by decide)
  obtain ⟨m2, hm2⟩ := m31_reduce_u64_total i4
  obtain ⟨i5, hi5⟩ := array_index_total' sums1 3#usize (by decide)
  obtain ⟨m3, hm3⟩ := m31_reduce_u64_total i5
  obtain ⟨c1, hc1⟩ := cm31_new_total m2 m3
  have hinit : core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := 7#usize } 4#usize =
      ok { iter := { start := 0#usize, «end» := 7#usize }, step_by := 4#usize } := rfl
  exact ⟨{ c0 := c, c1 },
    by simp [hm, hgt, hinit, hsums1, hi2, hm0, hi3, hm1, hc, hi4, hm2, hi5, hm3, hc1,
      bind_tc_eq, bind_ok]⟩

/-! ## `state_only_poseidon` building blocks -/

theorem extension_limbs_total (v : aspis_core.field.QM31) :
    ∃ a, aspis_statement.state_only_poseidon.extension_limbs v = ok a :=
  ⟨_, rfl⟩

theorem extension_from_raw_limbs_total (limbs : Array U64 4#usize) :
    ∃ q, aspis_statement.state_only_poseidon.extension_from_raw_limbs limbs = ok q := by
  unfold aspis_statement.state_only_poseidon.extension_from_raw_limbs
  obtain ⟨i0, hi0⟩ := array_index_total' limbs 0#usize (by decide)
  obtain ⟨m0, hm0⟩ := m31_reduce_u62_total i0
  obtain ⟨i1, hi1⟩ := array_index_total' limbs 1#usize (by decide)
  obtain ⟨m1, hm1⟩ := m31_reduce_u62_total i1
  obtain ⟨c0, hc0⟩ := cm31_new_total m0 m1
  obtain ⟨i2, hi2⟩ := array_index_total' limbs 2#usize (by decide)
  obtain ⟨m2, hm2⟩ := m31_reduce_u62_total i2
  obtain ⟨i3, hi3⟩ := array_index_total' limbs 3#usize (by decide)
  obtain ⟨m3, hm3⟩ := m31_reduce_u62_total i3
  obtain ⟨c1, hc1⟩ := cm31_new_total m2 m3
  exact ⟨{ c0, c1 }, by simp only [hi0, hm0, hi1, hm1, hc0, hi2, hm2, hi3, hm3, hc1, bind_tc_eq, bind_ok]⟩

theorem pow5_total (v : aspis_core.field.QM31) :
    ∃ q, aspis_statement.state_only_poseidon.pow5 v = ok q := by
  unfold aspis_statement.state_only_poseidon.pow5
  obtain ⟨s, hs⟩ := qm31_square_total v
  obtain ⟨q, hq⟩ := qm31_square_total s
  obtain ⟨out, hout⟩ := qm31_mul_total q v
  exact ⟨out, by simp only [hs, hq, hout, bind_tc_eq, bind_ok]⟩

theorem internal_linear_lazy_total (state : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.internal_linear_lazy state = ok out := by
  have hloop00 : ∀ (limbs : Array U32 4#usize) (k : Nat) (limb : Usize) (ps : Array U64 4#usize),
      limb.val + k = 4 →
      ∃ out, aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0 ps limbs limb = ok out := by
    intro limbs k
    induction k with
    | zero =>
      intro limb ps hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0
      have hlt : ¬ (limb < 4#usize) := by change ¬ (limb.val < 4); omega
      refine ⟨ps, Pin3Fold.loop_done_step _ _ ps ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro limb ps hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0
      have hlt : limb < 4#usize := by change limb.val < 4; omega
      obtain ⟨i, hi⟩ := array_index_total' limbs limb (by change limb.val < 4; omega)
      obtain ⟨i2, hi2⟩ := array_index_total' ps limb (by change limb.val < 4; omega)
      obtain ⟨a, ha⟩ := array_update_total' ps limb (i2.wrapping_add (core.convert.num.FromU64U32.from i))
        (by change limb.val < 4; omega)
      set limb1 : Usize := Std.Usize.wrapping_add limb 1#usize
      have hlimb1 : limb1.val = limb.val + 1 := usize_add_one_val_p limb (by omega)
      obtain ⟨out, hout⟩ := ih limb1 a (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (a, limb1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0_loop0.body
      simp [hlt, hi, hi2, ha, lift, bind_tc_eq, bind_ok, limb1]
  have hloop0 : ∀ (k : Nat) (lane : Usize) (ps : Array U64 4#usize),
      lane.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.internal_linear_lazy_loop0 state ps lane = ok out := by
    intro k
    induction k with
    | zero =>
      intro lane ps hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
      have hlt : ¬ (lane < aspis_statement.poseidon2.POSEIDON2_WIDTH) := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change ¬ (lane.val < 16); omega
      refine ⟨ps, Pin3Fold.loop_done_step _ _ ps ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro lane ps hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
      have hlt : lane < aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change lane.val < 16; omega
      obtain ⟨q, hq⟩ := array_index_total' state lane (by change lane.val < 16; omega)
      obtain ⟨limbs, hlimbs⟩ := extension_limbs_total q
      obtain ⟨ps1, hps1⟩ := hloop00 limbs 4 0#usize ps (by decide)
      set lane1 : Usize := Std.Usize.wrapping_add lane 1#usize
      have hlane1 : lane1.val = lane.val + 1 := usize_add_one_val_p lane (by omega)
      obtain ⟨out, hout⟩ := ih lane1 ps1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (ps1, lane1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body
      simp [hlt, hq, hlimbs, hps1, lift, bind_tc_eq, bind_ok, lane1]
  have hloop1 : ∀ (fs : Array U64 4#usize) (k : Nat) (it : core.ops.range.Range Usize)
      (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 16 → 1 ≤ it.start.val → it.start.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.internal_linear_lazy_loop1 it st fs = ok out := by
    intro fs k
    induction k with
    | zero =>
      intro it st hend hge1 hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hge1 hsum
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨limbs, hlimbs⟩ := extension_limbs_total q
      obtain ⟨raw, hraw⟩ := from_fn_total_usize 4#usize
        aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (fs, limbs, it.start) (fun i => by
          intro hi
          unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
            aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          obtain ⟨i1, hi1⟩ := array_index_total' fs i hi
          obtain ⟨i2, hi2⟩ := array_index_total' limbs i hi
          set idx : Usize := Std.Usize.wrapping_sub it.start 1#usize
          have hidx : idx.val = it.start.val - 1 := usize_sub_val_p it.start 1#usize (by change 1 ≤ it.start.val; omega)
          obtain ⟨i5, hi5⟩ := array_index_total' aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS idx
            (by change idx.val < 15; omega)
          exact ⟨_, by simp [hi1, hi2, hi5, lift, bind_tc_eq, bind_ok, idx]; rfl⟩)
      obtain ⟨q1, hq1⟩ := extension_from_raw_limbs_total raw
      obtain ⟨st1, hst1'⟩ := array_update_total' st it.start q1 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st1 (by rw [hend1]; exact hend) (by omega) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body
      simp [hnext, hq, hlimbs, hraw, hq1, hst1', bind_tc_eq, bind_ok]
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy
  obtain ⟨q, hq⟩ := array_index_total' state 0#usize (by decide)
  obtain ⟨oz, hoz⟩ := extension_limbs_total q
  obtain ⟨ps1, hps1⟩ := hloop0 15 1#usize (Array.repeat 4#usize 0#u64) (by decide)
  obtain ⟨fs, hfs⟩ := from_fn_total_usize 4#usize
    aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (ps1, oz) (fun i hi => by
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      obtain ⟨a0, ha0⟩ := array_index_total' ps1 i hi
      obtain ⟨a1, ha1⟩ := array_index_total' oz i hi
      exact ⟨_, by simp [ha0, ha1, lift, bind_tc_eq, bind_ok]; rfl⟩)
  obtain ⟨raw0, hraw0⟩ := from_fn_total_usize 4#usize
    aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (ps1, oz) (fun i hi => by
      unfold aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      obtain ⟨a0, ha0⟩ := array_index_total' ps1 i hi
      obtain ⟨a1, ha1⟩ := array_index_total' oz i hi
      exact ⟨_, by simp [ha0, ha1, lift, bind_tc_eq, bind_ok]; rfl⟩)
  obtain ⟨q1, hq1⟩ := extension_from_raw_limbs_total raw0
  obtain ⟨a1, ha1⟩ := array_update_total' state 0#usize q1 (by decide)
  obtain ⟨out, hout⟩ := hloop1 fs 15
    { start := 1#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } a1
    (by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; decide) (by decide) (by decide)
  exact ⟨out, by simp only [hq, hoz, hps1, hfs, hraw0, hq1, ha1, hout, bind_tc_eq, bind_ok]⟩

theorem internal_round_total (state : Array aspis_core.field.QM31 16#usize)
    (constant : aspis_core.field.QM31) :
    ∃ out, aspis_statement.state_only_poseidon.internal_round state constant = ok out := by
  unfold aspis_statement.state_only_poseidon.internal_round
  obtain ⟨q, hq⟩ := array_index_total' state 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_add_total q constant
  obtain ⟨q2, hq2⟩ := pow5_total q1
  obtain ⟨st1, hst1⟩ := array_update_total' state 0#usize q2 (by decide)
  obtain ⟨out, hout⟩ := internal_linear_lazy_total st1
  exact ⟨out, by simp only [hq, hq1, hq2, hst1, hout, bind_tc_eq, bind_ok]⟩

private theorem internal_rows_bounds :
    ∀ i : Fin 7,
      let r := aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS[i.val]!
      2 ≤ r.val ∧ r.val < 9 := by
  have h : (List.range 7).all (fun i =>
      let r := aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS[i]!
      decide (2 ≤ r.val ∧ r.val < 9)) = true := by
    unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS
    decide
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

theorem interpolated_internal_pair_total
    (state loc : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.interpolated_internal_pair state loc = ok out := by
  unfold aspis_statement.state_only_poseidon.interpolated_internal_pair
  have hrow_eq : ∀ (i : Usize) (hi : i.val < (7#usize).val) (r : Usize),
      Array.index_usize aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i = ok r →
      r = aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS[i.val]! := by
    intro i hi r hr
    have hl : i.val < aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS.val.length := by
      rw [Array.property]; exact hi
    simp [Array.index_usize, List.getElem?_eq_getElem hl] at hr
    rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact hr.symm
  obtain ⟨weights, hweights⟩ := from_fn_total_usize 7#usize
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    loc (fun i hi => by
      unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨r, hr⟩ := array_index_total' aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i hi
      have er := hrow_eq i hi r hr
      have ⟨_, hlt⟩ := internal_rows_bounds ⟨i.val, hi⟩
      have hrb : r.val < 16 := by rw [er]; exact Nat.lt_trans hlt (by decide)
      obtain ⟨q, hq⟩ := array_index_total' loc r hrb
      exact ⟨q, by simp [hr, hq, bind_tc_eq, bind_ok]⟩)
  obtain ⟨even_c, heven_c⟩ := from_fn_total_usize 7#usize
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
    () (fun i hi => by
      unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
        aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
      obtain ⟨r, hr⟩ := array_index_total' aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i hi
      have er := hrow_eq i hi r hr
      have ⟨hge, hlt⟩ := internal_rows_bounds ⟨i.val, hi⟩
      rw [← er] at hge hlt
      set d := Std.Usize.wrapping_sub r 2#usize
      have hd : d.val = r.val - 2 := usize_sub_val_p r 2#usize (by change 2 ≤ r.val; omega)
      set idx := Std.Usize.wrapping_mul 2#usize d
      have hidx : idx.val = 2 * d.val := usize_mul_val_p 2#usize d (by change 2 * d.val < 2 ^ 32; omega)
      obtain ⟨m, hm⟩ := array_index_total' aspis_statement.poseidon2.INTERNAL idx (by change idx.val < 14; omega)
      exact ⟨m, by simp [hr, lift, bind_tc_eq, bind_ok, hm, d, idx]⟩)
  obtain ⟨odd_c, hodd_c⟩ := from_fn_total_usize 7#usize
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
    () (fun i hi => by
      unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
        aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
      obtain ⟨r, hr⟩ := array_index_total' aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i hi
      have er := hrow_eq i hi r hr
      have ⟨hge, hlt⟩ := internal_rows_bounds ⟨i.val, hi⟩
      rw [← er] at hge hlt
      set d := Std.Usize.wrapping_sub r 2#usize
      have hd : d.val = r.val - 2 := usize_sub_val_p r 2#usize (by change 2 ≤ r.val; omega)
      set idx0 := Std.Usize.wrapping_mul 2#usize d
      have hidx0 : idx0.val = 2 * d.val := usize_mul_val_p 2#usize d (by change 2 * d.val < 2 ^ 32; omega)
      set idx := Std.Usize.wrapping_add idx0 1#usize
      have hidx : idx.val = idx0.val + 1 := usize_add_one_val_p idx0 (by omega)
      obtain ⟨m, hm⟩ := array_index_total' aspis_statement.poseidon2.INTERNAL idx (by change idx.val < 14; omega)
      exact ⟨m, by simp [hr, lift, bind_tc_eq, bind_ok, hm, d, idx0, idx]⟩)
  obtain ⟨ev, hev⟩ := qm31_m31_dot_7_total (Array.to_slice weights) (Array.to_slice even_c)
    (by simp [Array.to_slice, weights.property]) (by simp [Array.to_slice, even_c.property])
  obtain ⟨od, hod⟩ := qm31_m31_dot_7_total (Array.to_slice weights) (Array.to_slice odd_c)
    (by simp [Array.to_slice, weights.property]) (by simp [Array.to_slice, odd_c.property])
  obtain ⟨a, ha⟩ := internal_round_total state ev
  obtain ⟨out, hout⟩ := internal_round_total a od
  exact ⟨out, by simp only [hweights, heven_c, hodd_c, lift, hev, hod, ha, hout, bind_tc_eq, bind_ok]⟩

theorem interpolate_three_constant_limb_total (w0 w1 w2 c0 c1 c2 : U32) :
    ∃ m, aspis_statement.state_only_poseidon.interpolate_three_constant_limb w0 w1 w2 c0 c1 c2 = ok m := by
  unfold aspis_statement.state_only_poseidon.interpolate_three_constant_limb
  simp only [lift, bind_tc_eq, bind_ok]
  exact m31_reduce_u64_total _

theorem interpolate_three_constant_columns_total
    (weights : Array aspis_core.field.QM31 3#usize) (col0 col1 col2 : Array U32 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.interpolate_three_constant_columns weights col0 col1 col2 = ok out := by
  have hloop : ∀ (k : Nat) (lane : Usize) (out : Array aspis_core.field.QM31 16#usize),
      lane.val + k = 16 →
      ∃ res, aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop
        weights col0 col1 col2 out lane = ok res := by
    intro k
    induction k with
    | zero =>
      intro lane out hsum
      unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop
      have hlt : ¬ (lane < aspis_statement.poseidon2.POSEIDON2_WIDTH) := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change ¬ (lane.val < 16); omega
      refine ⟨out, Pin3Fold.loop_done_step _ _ out ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro lane out hsum
      unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop
      have hlt : lane < aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change lane.val < 16; omega
      obtain ⟨q, hq⟩ := array_index_total' weights 0#usize (by decide)
      obtain ⟨q1, hq1⟩ := array_index_total' weights 1#usize (by decide)
      obtain ⟨q2, hq2⟩ := array_index_total' weights 2#usize (by decide)
      obtain ⟨i3, hi3⟩ := array_index_total' col0 lane (by change lane.val < 16; omega)
      obtain ⟨i4, hi4⟩ := array_index_total' col1 lane (by change lane.val < 16; omega)
      obtain ⟨i5, hi5⟩ := array_index_total' col2 lane (by change lane.val < 16; omega)
      obtain ⟨m, hm⟩ := interpolate_three_constant_limb_total q.c0.a q1.c0.a q2.c0.a i3 i4 i5
      obtain ⟨m1, hm1⟩ := interpolate_three_constant_limb_total q.c0.b q1.c0.b q2.c0.b i3 i4 i5
      obtain ⟨c, hc⟩ := cm31_new_total m m1
      obtain ⟨m2, hm2⟩ := interpolate_three_constant_limb_total q.c1.a q1.c1.a q2.c1.a i3 i4 i5
      obtain ⟨m3, hm3⟩ := interpolate_three_constant_limb_total q.c1.b q1.c1.b q2.c1.b i3 i4 i5
      obtain ⟨c1, hc1⟩ := cm31_new_total m2 m3
      obtain ⟨a, ha⟩ := array_update_total' out lane { c0 := c, c1 } (by change lane.val < 16; omega)
      set lane1 : Usize := Std.Usize.wrapping_add lane 1#usize
      have hlane1 : lane1.val = lane.val + 1 := usize_add_one_val_p lane (by omega)
      obtain ⟨res, hres⟩ := ih lane1 a (by omega)
      refine ⟨res, Pin3Fold.loop_cont_step _ _ (a, lane1) _ ?_ hres⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body
      simp [hlt, hq, hq1, hq2, hi3, hi4, hi5, hm, hm1, hc, hm2, hm3, hc1, ha, lift, bind_tc_eq, bind_ok, lane1]
  unfold aspis_statement.state_only_poseidon.interpolate_three_constant_columns
  exact hloop 16 0#usize (Array.repeat 16#usize aspis_core.field.QM31.ZERO) (by decide)

theorem external_local_packed_raw_total
    (input : Array aspis_core.field.QM31 4#usize) :
    ∃ out, aspis_statement.state_only_poseidon.external_local_packed_raw input = ok out := by
  have hbound : ∃ b, aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND = ok b := by
    unfold aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND aspis_core.field.P
    exact ⟨15032385529#u64, by simp [lift, bind_tc_eq, bind_ok, HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt]; rfl⟩
  have hloop00 : ∀ (loc : Array (Array U64 4#usize) 4#usize) (output : Usize) (ho : output.val < 4)
      (k : Nat) (limb : Usize) (b : Bool),
      limb.val + k = 4 →
      ∃ res, aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0 loc b output limb = ok res := by
    intro loc output ho k
    induction k with
    | zero =>
      intro limb b hsum
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0
      have hlt : ¬ (limb < 4#usize) := by change ¬ (limb.val < 4); omega
      refine ⟨b, Pin3Fold.loop_done_step _ _ b ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro limb b hsum
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0
      have hlt : limb < 4#usize := by change limb.val < 4; omega
      obtain ⟨a, ha⟩ := array_index_total' loc output (by change output.val < 4; omega)
      obtain ⟨i, hi⟩ := array_index_total' a limb (by change limb.val < 4; omega)
      obtain ⟨i1, hi1⟩ := hbound
      set limb1 : Usize := Std.Usize.wrapping_add limb 1#usize
      have hlimb1 : limb1.val = limb.val + 1 := usize_add_one_val_p limb (by omega)
      obtain ⟨res, hres⟩ := ih limb1 (b && decide (i < i1)) (by omega)
      refine ⟨res, Pin3Fold.loop_cont_step _ _ (b && decide (i < i1), limb1) _ ?_ hres⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body
      simp [hlt, ha, hi, hi1, lift, bind_tc_eq, bind_ok, limb1]
  have hloop0 : ∀ (loc : Array (Array U64 4#usize) 4#usize) (k : Nat) (output : Usize) (b : Bool),
      output.val + k = 4 →
      ∃ res, aspis_statement.state_only_poseidon.external_local_packed_raw_loop0 loc b output = ok res := by
    intro loc k
    induction k with
    | zero =>
      intro output b hsum
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0
      have hlt : ¬ (output < 4#usize) := by change ¬ (output.val < 4); omega
      refine ⟨(), Pin3Fold.loop_done_step _ _ () ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro output b hsum
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0
      have hlt : output < 4#usize := by change output.val < 4; omega
      obtain ⟨b1, hb1⟩ := hloop00 loc output (by omega) 4 0#usize b (by decide)
      set output1 : Usize := Std.Usize.wrapping_add output 1#usize
      have houtput1 : output1.val = output.val + 1 := usize_add_one_val_p output (by omega)
      obtain ⟨res, hres⟩ := ih output1 b1 (by omega)
      refine ⟨res, Pin3Fold.loop_cont_step _ _ (b1, output1) _ ?_ hres⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body
      simp [hlt, hb1, lift, bind_tc_eq, bind_ok, output1]
  unfold aspis_statement.state_only_poseidon.external_local_packed_raw
  obtain ⟨qi0, hqi0⟩ := array_index_total' input 0#usize (by decide)
  obtain ⟨li0, hli0⟩ := extension_limbs_total qi0
  obtain ⟨qi1, hqi1⟩ := array_index_total' input 1#usize (by decide)
  obtain ⟨li1, hli1⟩ := extension_limbs_total qi1
  obtain ⟨qi2, hqi2⟩ := array_index_total' input 2#usize (by decide)
  obtain ⟨li2, hli2⟩ := extension_limbs_total qi2
  obtain ⟨qi3, hqi3⟩ := array_index_total' input 3#usize (by decide)
  obtain ⟨li3, hli3⟩ := extension_limbs_total qi3
  set input1 := Array.make 4#usize [li0, li1, li2, li3]
  obtain ⟨loc, hloc⟩ := from_fn_total_usize 4#usize
    aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
    input1 (fun out_i hout_i => by
      unfold aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
      obtain ⟨row, hrow⟩ := from_fn_total_usize 4#usize
        aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (input1, out_i) (fun li hli => by
          unfold aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
            aspis_statement.state_only_poseidon.external_local_packed_raw.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          obtain ⟨a0, ha0⟩ := array_index_total' input1 0#usize (by decide)
          obtain ⟨i1, hi1⟩ := array_index_total' a0 li hli
          obtain ⟨a3, ha3⟩ := array_index_total' input1 1#usize (by decide)
          obtain ⟨i2, hi2⟩ := array_index_total' a3 li hli
          obtain ⟨a4, ha4⟩ := array_index_total' input1 2#usize (by decide)
          obtain ⟨i3, hi3⟩ := array_index_total' a4 li hli
          obtain ⟨a5, ha5⟩ := array_index_total' input1 3#usize (by decide)
          obtain ⟨i4, hi4⟩ := array_index_total' a5 li hli
          have hcases : out_i.val = 0 ∨ out_i.val = 1 ∨ out_i.val = 2 ∨ out_i.val = 3 := by
            change out_i.val < 4 at hout_i; omega
          rcases hcases with h | h | h | h <;>
            exact ⟨_, by simp [ha0, hi1, ha3, hi2, ha4, hi3, ha5, hi4, lift, bind_tc_eq, bind_ok, h]; rfl⟩)
      exact ⟨row, by simp [hrow, bind_tc_eq, bind_ok]⟩)
  obtain ⟨⟨⟩, hcheck⟩ := hloop0 loc 4 0#usize true (by decide)
  obtain ⟨b, hb⟩ := hbound
  obtain ⟨a0, ha0⟩ := array_index_total' loc 0#usize (by decide)
  obtain ⟨a1, ha1⟩ := array_index_total' loc 1#usize (by decide)
  obtain ⟨a2, ha2⟩ := array_index_total' loc 2#usize (by decide)
  obtain ⟨a3, ha3⟩ := array_index_total' loc 3#usize (by decide)
  obtain ⟨x00, hx00⟩ := array_index_total' a0 0#usize (by decide)
  obtain ⟨x01, hx01⟩ := array_index_total' a0 1#usize (by decide)
  obtain ⟨x02, hx02⟩ := array_index_total' a0 2#usize (by decide)
  obtain ⟨x03, hx03⟩ := array_index_total' a0 3#usize (by decide)
  obtain ⟨x10, hx10⟩ := array_index_total' a1 0#usize (by decide)
  obtain ⟨x11, hx11⟩ := array_index_total' a1 1#usize (by decide)
  obtain ⟨x12, hx12⟩ := array_index_total' a1 2#usize (by decide)
  obtain ⟨x13, hx13⟩ := array_index_total' a1 3#usize (by decide)
  obtain ⟨x20, hx20⟩ := array_index_total' a2 0#usize (by decide)
  obtain ⟨x21, hx21⟩ := array_index_total' a2 1#usize (by decide)
  obtain ⟨x22, hx22⟩ := array_index_total' a2 2#usize (by decide)
  obtain ⟨x23, hx23⟩ := array_index_total' a2 3#usize (by decide)
  obtain ⟨x30, hx30⟩ := array_index_total' a3 0#usize (by decide)
  obtain ⟨x31, hx31⟩ := array_index_total' a3 1#usize (by decide)
  obtain ⟨x32, hx32⟩ := array_index_total' a3 2#usize (by decide)
  obtain ⟨x33, hx33⟩ := array_index_total' a3 3#usize (by decide)
  exact ⟨_, by simp only [hqi0, hli0, hqi1, hli1, hqi2, hli2, hqi3, hli3, hloc, hcheck, hb, ha0, ha1, ha2, ha3,
    hx00, hx01, hx02, hx03, hx10, hx11, hx12, hx13,
    hx20, hx21, hx22, hx23, hx30, hx31, hx32, hx33,
    lift, bind_tc_eq, bind_ok, input1]; rfl⟩

theorem external_local_packed_total
    (input : Array aspis_core.field.QM31 4#usize) :
    ∃ q, aspis_statement.state_only_poseidon.external_local_packed input = ok q := by
  unfold aspis_statement.state_only_poseidon.external_local_packed
  obtain ⟨a, ha⟩ := external_local_packed_raw_total input
  obtain ⟨q, hq⟩ := extension_from_raw_limbs_total a
  exact ⟨q, by simp only [ha, hq, bind_tc_eq, bind_ok]⟩

theorem external_linear_packed_total
    (state : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.external_linear_packed state = ok out := by
  have hloop : ∀ (k : Nat) (grp : Usize) (lp : Array aspis_core.field.QM31 4#usize),
      grp.val + k = 4 →
      ∃ out, aspis_statement.state_only_poseidon.external_linear_packed_loop state lp grp = ok out := by
    intro k
    induction k with
    | zero =>
      intro grp lp hsum
      unfold aspis_statement.state_only_poseidon.external_linear_packed_loop
      have hlt : ¬ (grp < 4#usize) := by change ¬ (grp.val < 4); omega
      refine ⟨lp, Pin3Fold.loop_done_step _ _ lp ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_packed_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro grp lp hsum
      unfold aspis_statement.state_only_poseidon.external_linear_packed_loop
      have hlt : grp < 4#usize := by change grp.val < 4; omega
      set st : Usize := Std.Usize.wrapping_mul 4#usize grp
      have hst : st.val = 4 * grp.val := usize_mul_val_p 4#usize grp (by change 4 * grp.val < 2 ^ 32; omega)
      set i0 : Usize := Std.Usize.wrapping_add st 1#usize
      have hi0 : i0.val = st.val + 1 := usize_add_one_val_p st (by omega)
      set i1 : Usize := Std.Usize.wrapping_add st 2#usize
      have hi1 : i1.val = st.val + 2 := usize_add_val_p st 2#usize (by change st.val + 2 < 2 ^ 32; omega)
      set i2 : Usize := Std.Usize.wrapping_add st 3#usize
      have hi2 : i2.val = st.val + 3 := usize_add_val_p st 3#usize (by change st.val + 3 < 2 ^ 32; omega)
      obtain ⟨q, hq⟩ := array_index_total' state st (by change st.val < 16; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' state i0 (by change i0.val < 16; omega)
      obtain ⟨q2, hq2⟩ := array_index_total' state i1 (by change i1.val < 16; omega)
      obtain ⟨q3, hq3⟩ := array_index_total' state i2 (by change i2.val < 16; omega)
      obtain ⟨q4, hq4⟩ := external_local_packed_total (Array.make 4#usize [q, q1, q2, q3])
      obtain ⟨lp1, hlp1⟩ := array_update_total' lp grp q4 (by change grp.val < 4; omega)
      set grp1 : Usize := Std.Usize.wrapping_add grp 1#usize
      have hgrp1 : grp1.val = grp.val + 1 := usize_add_one_val_p grp (by omega)
      obtain ⟨out, hout⟩ := ih grp1 lp1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (lp1, grp1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_packed_loop.body
      simp [hlt, hq, hq1, hq2, hq3, hq4, hlp1, lift, bind_tc_eq, bind_ok, st, i0, i1, i2, grp1]
  unfold aspis_statement.state_only_poseidon.external_linear_packed
  obtain ⟨lp1, hlp1⟩ := hloop 4 0#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO) (by decide)
  obtain ⟨q0, hq0⟩ := array_index_total' lp1 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_add_total aspis_core.field.QM31.ZERO q0
  obtain ⟨q2, hq2⟩ := array_index_total' lp1 1#usize (by decide)
  obtain ⟨q3, hq3⟩ := qm31_add_total q1 q2
  obtain ⟨q4, hq4⟩ := array_index_total' lp1 2#usize (by decide)
  obtain ⟨q5, hq5⟩ := qm31_add_total q3 q4
  obtain ⟨q6, hq6⟩ := array_index_total' lp1 3#usize (by decide)
  obtain ⟨tot, htot⟩ := qm31_add_total q5 q6
  obtain ⟨q7, hq7⟩ := qm31_add_total q0 tot
  obtain ⟨q8, hq8⟩ := qm31_add_total q2 tot
  obtain ⟨q9, hq9⟩ := qm31_add_total q4 tot
  obtain ⟨q10, hq10⟩ := qm31_add_total q6 tot
  exact ⟨Array.make 4#usize [q7, q8, q9, q10],
    by simp only [hlp1, hq0, hq1, hq2, hq3, hq4, hq5, hq6, htot, hq7, hq8, hq9, hq10, bind_tc_eq, bind_ok]⟩

theorem full_round_packed_total
    (state constants : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.full_round_packed state constants = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 16 → it.start.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.full_round_packed_loop it st constants = ok out := by
    intro k
    induction k with
    | zero =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_packed_loop
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_packed_loop.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_packed_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' constants it.start (by change it.start.val < 16; omega)
      obtain ⟨q2, hq2⟩ := qm31_add_total q q1
      obtain ⟨q3, hq3⟩ := pow5_total q2
      obtain ⟨st1, hst1'⟩ := array_update_total' st it.start q3 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_packed_loop.body
      simp [hnext, hq, hq1, hq2, hq3, hst1', bind_tc_eq, bind_ok]
  unfold aspis_statement.state_only_poseidon.full_round_packed
  obtain ⟨st1, hst1⟩ := hloop 16
    { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state
    (by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; decide) (by decide)
  obtain ⟨out, hout⟩ := external_linear_packed_total st1
  exact ⟨out, by simp only [hst1, hout, bind_tc_eq, bind_ok]⟩

theorem external_linear_lazy_row_total
    (input : Array (Array U32 4#usize) 4#usize) (output : Usize) (ho : output.val < 4) :
    ∃ q, aspis_statement.state_only_poseidon.external_linear_lazy_row input output = ok q := by
  unfold aspis_statement.state_only_poseidon.external_linear_lazy_row
  obtain ⟨raw, hraw⟩ := array_from_fn_copy_total 4#usize (by decide) core.marker.CopyU64
    aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    0#u64 (input, output) (fun li hli => by
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      obtain ⟨a0, ha0⟩ := array_index_total' input 0#usize (by decide)
      obtain ⟨i1, hi1⟩ := array_index_total' a0 li hli
      obtain ⟨a3, ha3⟩ := array_index_total' input 1#usize (by decide)
      obtain ⟨i2, hi2⟩ := array_index_total' a3 li hli
      obtain ⟨a4, ha4⟩ := array_index_total' input 2#usize (by decide)
      obtain ⟨i3, hi3⟩ := array_index_total' a4 li hli
      obtain ⟨a5, ha5⟩ := array_index_total' input 3#usize (by decide)
      obtain ⟨i4, hi4⟩ := array_index_total' a5 li hli
      have hcases : output.val = 0 ∨ output.val = 1 ∨ output.val = 2 ∨ output.val = 3 := by omega
      rcases hcases with h | h | h | h <;>
        exact ⟨_, by simp [ha0, hi1, ha3, hi2, ha4, hi3, ha5, hi4, lift, bind_tc_eq, bind_ok, h]; rfl⟩)
  obtain ⟨q, hq⟩ := extension_from_raw_limbs_total raw
  exact ⟨q, by simp only [hraw, hq, bind_tc_eq, bind_ok]⟩

theorem external_linear_lazy_total
    (state : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.external_linear_lazy state = ok out := by
  have hloop0 : ∀ (k : Nat) (grp : Usize) (st : Array aspis_core.field.QM31 16#usize),
      grp.val + k = 4 →
      ∃ out, aspis_statement.state_only_poseidon.external_linear_lazy_loop0 st grp = ok out := by
    intro k
    induction k with
    | zero =>
      intro grp st hsum
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0
      have hlt : ¬ (grp < 4#usize) := by change ¬ (grp.val < 4); omega
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro grp st hsum
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0
      have hlt : grp < 4#usize := by change grp.val < 4; omega
      set s0 : Usize := Std.Usize.wrapping_mul 4#usize grp
      have hs0 : s0.val = 4 * grp.val := usize_mul_val_p 4#usize grp (by change 4 * grp.val < 2 ^ 32; omega)
      set i0 : Usize := Std.Usize.wrapping_add s0 1#usize
      have hi0 : i0.val = s0.val + 1 := usize_add_one_val_p s0 (by omega)
      set i1 : Usize := Std.Usize.wrapping_add s0 2#usize
      have hi1 : i1.val = s0.val + 2 := usize_add_val_p s0 2#usize (by change s0.val + 2 < 2 ^ 32; omega)
      set i2 : Usize := Std.Usize.wrapping_add s0 3#usize
      have hi2 : i2.val = s0.val + 3 := usize_add_val_p s0 3#usize (by change s0.val + 3 < 2 ^ 32; omega)
      obtain ⟨q, hq⟩ := array_index_total' st s0 (by change s0.val < 16; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' st i0 (by change i0.val < 16; omega)
      obtain ⟨q2, hq2⟩ := array_index_total' st i1 (by change i1.val < 16; omega)
      obtain ⟨q3, hq3⟩ := array_index_total' st i2 (by change i2.val < 16; omega)
      obtain ⟨qa0, hqa0⟩ := array_index_total' (Array.make 4#usize [q, q1, q2, q3]) 0#usize (by decide)
      obtain ⟨la0, hla0⟩ := extension_limbs_total qa0
      obtain ⟨qa1, hqa1⟩ := array_index_total' (Array.make 4#usize [q, q1, q2, q3]) 1#usize (by decide)
      obtain ⟨la1, hla1⟩ := extension_limbs_total qa1
      obtain ⟨qa2, hqa2⟩ := array_index_total' (Array.make 4#usize [q, q1, q2, q3]) 2#usize (by decide)
      obtain ⟨la2, hla2⟩ := extension_limbs_total qa2
      obtain ⟨qa3, hqa3⟩ := array_index_total' (Array.make 4#usize [q, q1, q2, q3]) 3#usize (by decide)
      obtain ⟨la3, hla3⟩ := extension_limbs_total qa3
      set inp := Array.make 4#usize [la0, la1, la2, la3]
      obtain ⟨q4, hq4⟩ := external_linear_lazy_row_total inp 0#usize (by decide)
      obtain ⟨st1, hst1⟩ := array_update_total' st s0 q4 (by change s0.val < 16; omega)
      obtain ⟨q5, hq5⟩ := external_linear_lazy_row_total inp 1#usize (by decide)
      obtain ⟨st2, hst2⟩ := array_update_total' st1 i0 q5 (by change i0.val < 16; omega)
      obtain ⟨q6, hq6⟩ := external_linear_lazy_row_total inp 2#usize (by decide)
      obtain ⟨st3, hst3⟩ := array_update_total' st2 i1 q6 (by change i1.val < 16; omega)
      obtain ⟨q7, hq7⟩ := external_linear_lazy_row_total inp 3#usize (by decide)
      obtain ⟨st4, hst4⟩ := array_update_total' st3 i2 q7 (by change i2.val < 16; omega)
      set grp1 : Usize := Std.Usize.wrapping_add grp 1#usize
      have hgrp1 : grp1.val = grp.val + 1 := usize_add_one_val_p grp (by omega)
      obtain ⟨out, hout⟩ := ih grp1 st4 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (st4, grp1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body
      simp [hlt, hq, hq1, hq2, hq3, hqa0, hla0, hqa1, hla1, hqa2, hla2, hqa3, hla3,
        hq4, hst1, hq5, hst2, hq6, hst3, hq7, hst4,
        lift, bind_tc_eq, bind_ok, s0, i0, i1, i2, grp1, inp]
  have hloop1 : ∀ (sums : Array (Array U64 4#usize) 4#usize) (k : Nat) (idx : Usize)
      (st : Array aspis_core.field.QM31 16#usize),
      idx.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.external_linear_lazy_loop1 st sums idx = ok out := by
    intro sums k
    induction k with
    | zero =>
      intro idx st hsum
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop1
      have hlt : ¬ (idx < aspis_statement.poseidon2.POSEIDON2_WIDTH) := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change ¬ (idx.val < 16); omega
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro idx st hsum
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop1
      have hlt : idx < aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change idx.val < 16; omega
      obtain ⟨q, hq⟩ := array_index_total' st idx (by change idx.val < 16; omega)
      obtain ⟨limbs, hlimbs⟩ := extension_limbs_total q
      obtain ⟨a, ha⟩ := array_from_fn_copy_total 4#usize (by decide) core.marker.CopyU64
        aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        0#u64 (limbs, sums, idx) (fun li hli => by
          unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
            aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          obtain ⟨i1, hi1⟩ := array_index_total' limbs li hli
          have h3 : (idx &&& 3#usize).val < 4 := by
            rw [UScalar.val_and]
            have : (3#usize).val = 3 := rfl
            rw [this]; have := @Nat.and_le_right idx.val 3; omega
          obtain ⟨a2, ha2⟩ := array_index_total' sums (idx &&& 3#usize) (by change _ < 4; exact h3)
          obtain ⟨i4, hi4⟩ := array_index_total' a2 li hli
          exact ⟨_, by simp [hi1, ha2, hi4, lift, bind_tc_eq, bind_ok]; rfl⟩)
      obtain ⟨q1, hq1⟩ := extension_from_raw_limbs_total a
      obtain ⟨st1, hst1⟩ := array_update_total' st idx q1 (by change idx.val < 16; omega)
      set idx1 : Usize := Std.Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := usize_add_one_val_p idx (by omega)
      obtain ⟨out, hout⟩ := ih idx1 st1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (st1, idx1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body
      simp [hlt, hq, hlimbs, ha, hq1, hst1, lift, bind_tc_eq, bind_ok, idx1]
  unfold aspis_statement.state_only_poseidon.external_linear_lazy
  obtain ⟨st1, hst1⟩ := hloop0 4 0#usize state (by decide)
  obtain ⟨sums, hsums⟩ := array_from_fn_copy_total 4#usize (by decide)
    (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
    aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
    (Array.repeat 4#usize 0#u64) st1 (fun col hcol => by
      unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
      obtain ⟨row, hrow⟩ := array_from_fn_copy_total 4#usize (by decide) core.marker.CopyU64
        aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        0#u64 (st1, col) (fun li hli => by
          unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
            aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          change col.val < 4 at hcol
          set c4 : Usize := Std.Usize.wrapping_add 4#usize col
          have hc4 : c4.val = 4 + col.val := usize_add_val_p 4#usize col (by change 4 + col.val < 2 ^ 32; omega)
          set c8 : Usize := Std.Usize.wrapping_add 8#usize col
          have hc8 : c8.val = 8 + col.val := usize_add_val_p 8#usize col (by change 8 + col.val < 2 ^ 32; omega)
          set c12 : Usize := Std.Usize.wrapping_add 12#usize col
          have hc12 : c12.val = 12 + col.val := usize_add_val_p 12#usize col (by change 12 + col.val < 2 ^ 32; omega)
          obtain ⟨q0, hq0⟩ := array_index_total' st1 col (by change col.val < 16; omega)
          obtain ⟨a1, ha1⟩ := extension_limbs_total q0
          obtain ⟨i1, hi1⟩ := array_index_total' a1 li hli
          obtain ⟨q1, hq1⟩ := array_index_total' st1 c4 (by change c4.val < 16; omega)
          obtain ⟨a2, ha2⟩ := extension_limbs_total q1
          obtain ⟨i4, hi4⟩ := array_index_total' a2 li hli
          obtain ⟨q2, hq2⟩ := array_index_total' st1 c8 (by change c8.val < 16; omega)
          obtain ⟨a3, ha3⟩ := extension_limbs_total q2
          obtain ⟨i8, hi8⟩ := array_index_total' a3 li hli
          obtain ⟨q3, hq3⟩ := array_index_total' st1 c12 (by change c12.val < 16; omega)
          obtain ⟨a4, ha4⟩ := extension_limbs_total q3
          obtain ⟨i12, hi12⟩ := array_index_total' a4 li hli
          exact ⟨_, by simp [hq0, ha1, hi1, hq1, ha2, hi4, hq2, ha3, hi8, hq3, ha4, hi12,
            lift, bind_tc_eq, bind_ok, c4, c8, c12]; rfl⟩)
      exact ⟨row, by simp [hrow, bind_tc_eq, bind_ok]⟩)
  obtain ⟨out, hout⟩ := hloop1 sums 16 0#usize st1 (by decide)
  exact ⟨out, by simp only [hst1, hsums, hout, bind_tc_eq, bind_ok]⟩

theorem full_round_total
    (state constants : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.full_round state constants = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 16 → it.start.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.full_round_loop it st constants = ok out := by
    intro k
    induction k with
    | zero =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_loop
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_loop.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' constants it.start (by change it.start.val < 16; omega)
      obtain ⟨q2, hq2⟩ := qm31_add_total q q1
      obtain ⟨q3, hq3⟩ := pow5_total q2
      obtain ⟨st1, hst1'⟩ := array_update_total' st it.start q3 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_loop.body
      simp [hnext, hq, hq1, hq2, hq3, hst1', bind_tc_eq, bind_ok]
  unfold aspis_statement.state_only_poseidon.full_round
  obtain ⟨st1, hst1⟩ := hloop 16
    { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state
    (by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; decide) (by decide)
  obtain ⟨out, hout⟩ := external_linear_lazy_total st1
  exact ⟨out, by simp only [hst1, hout, bind_tc_eq, bind_ok]⟩

theorem interpolated_full_pair_packed_total
    (state loc : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.interpolated_full_pair_packed state loc = ok out := by
  unfold aspis_statement.state_only_poseidon.interpolated_full_pair_packed
  obtain ⟨q, hq⟩ := array_index_total' loc 1#usize (by decide)
  obtain ⟨q1, hq1⟩ := array_index_total' loc 9#usize (by decide)
  obtain ⟨q2, hq2⟩ := array_index_total' loc 10#usize (by decide)
  obtain ⟨a, ha⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_INITIAL 2#usize (by decide)
  obtain ⟨a1, ha1⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_FINAL 0#usize (by decide)
  obtain ⟨a2, ha2⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_FINAL 2#usize (by decide)
  obtain ⟨ev, hev⟩ := interpolate_three_constant_columns_total (Array.make 3#usize [q, q1, q2]) a a1 a2
  obtain ⟨a3, ha3⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_INITIAL 3#usize (by decide)
  obtain ⟨a4, ha4⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_FINAL 1#usize (by decide)
  obtain ⟨a5, ha5⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_FINAL 3#usize (by decide)
  obtain ⟨od, hod⟩ := interpolate_three_constant_columns_total (Array.make 3#usize [q, q1, q2]) a3 a4 a5
  obtain ⟨a6, ha6⟩ := full_round_total state ev
  obtain ⟨out, hout⟩ := full_round_packed_total a6 od
  exact ⟨out, by simp only [hq, hq1, hq2, ha, ha1, ha2, hev, ha3, ha4, ha5, hod, ha6, hout, bind_tc_eq, bind_ok]⟩

theorem full_round_m31_constants_total
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.full_round_m31_constants state constants = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 16 → it.start.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.full_round_m31_constants_loop it st constants = ok out := by
    intro k
    induction k with
    | zero =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨i, hi⟩ := array_index_total' constants it.start (by change it.start.val < 16; omega)
      obtain ⟨m, hm⟩ := m31_add_total q.c0.a i
      obtain ⟨q1, back, hmut⟩ := array_index_mut_total' st it.start (by change it.start.val < 16; omega)
      set st1 := back { q1 with c0 := { q1.c0 with a := m } }
      obtain ⟨q2, hq2⟩ := array_index_total' st1 it.start (by change it.start.val < 16; omega)
      obtain ⟨q3, hq3⟩ := pow5_total q2
      obtain ⟨st2, hst2⟩ := array_update_total' st1 it.start q3 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st2 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st2) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
      simp [hnext, hq, hi, hm, hmut, hq2, hq3, hst2, bind_tc_eq, bind_ok, st1]
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants
  obtain ⟨st1, hst1⟩ := hloop 16
    { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state
    (by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; decide) (by decide)
  obtain ⟨out, hout⟩ := external_linear_lazy_total st1
  exact ⟨out, by simp only [hst1, hout, bind_tc_eq, bind_ok]⟩

theorem full_round_m31_constants_packed_total
    (state : Array aspis_core.field.QM31 16#usize) (constants : Array U32 16#usize) :
    ∃ out, aspis_statement.state_only_poseidon.full_round_m31_constants_packed state constants = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 16 → it.start.val + k = 16 →
      ∃ out, aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop it st constants = ok out := by
    intro k
    induction k with
    | zero =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨i, hi⟩ := array_index_total' constants it.start (by change it.start.val < 16; omega)
      obtain ⟨m, hm⟩ := m31_add_total q.c0.a i
      obtain ⟨q1, back, hmut⟩ := array_index_mut_total' st it.start (by change it.start.val < 16; omega)
      set st1 := back { q1 with c0 := { q1.c0 with a := m } }
      obtain ⟨q2, hq2⟩ := array_index_total' st1 it.start (by change it.start.val < 16; omega)
      obtain ⟨q3, hq3⟩ := pow5_total q2
      obtain ⟨st2, hst2⟩ := array_update_total' st1 it.start q3 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st2 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st2) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
      simp [hnext, hq, hi, hm, hmut, hq2, hq3, hst2, bind_tc_eq, bind_ok, st1]
  unfold aspis_statement.state_only_poseidon.full_round_m31_constants_packed
  obtain ⟨st1, hst1⟩ := hloop 16
    { start := 0#usize, «end» := aspis_statement.poseidon2.POSEIDON2_WIDTH } state
    (by unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; decide) (by decide)
  obtain ⟨out, hout⟩ := external_linear_packed_total st1
  exact ⟨out, by simp only [hst1, hout, bind_tc_eq, bind_ok]⟩

theorem leading_pair_packed_total
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    ∃ out, aspis_statement.state_only_poseidon.leading_pair_packed openings = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (st : Array aspis_core.field.QM31 16#usize),
      it.«end».val = 8 → it.start.val + k = 8 →
      ∃ out, aspis_statement.state_only_poseidon.leading_pair_packed_loop it openings.xor12_z st = ok out := by
    intro k
    induction k with
    | zero =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop
      refine ⟨st, Pin3Fold.loop_done_step _ _ st ?_⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop.body
      rw [range_next_done_p it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it st hend hsum
      unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_p it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' st it.start (by change it.start.val < 16; omega)
      obtain ⟨q1, hq1⟩ := array_index_total' openings.xor12_z it.start (by change it.start.val < 16; omega)
      obtain ⟨q2, hq2⟩ := qm31_add_total q q1
      obtain ⟨st1, hst1'⟩ := array_update_total' st it.start q2 (by change it.start.val < 16; omega)
      obtain ⟨out, hout⟩ := ih it1 st1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, st1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.state_only_poseidon.leading_pair_packed_loop.body
      simp [hnext, hq, hq1, hq2, hst1', bind_tc_eq, bind_ok]
  unfold aspis_statement.state_only_poseidon.leading_pair_packed
  obtain ⟨st, hst⟩ := hloop 8 { start := 0#usize, «end» := aspis_statement.poseidon2.RATE } openings.z
    (by unfold aspis_statement.poseidon2.RATE; decide) (by decide)
  obtain ⟨st1, hst1⟩ := external_linear_lazy_total st
  obtain ⟨a, ha⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_INITIAL 0#usize (by decide)
  obtain ⟨a1, ha1⟩ := full_round_m31_constants_total st1 a
  obtain ⟨a2, ha2⟩ := array_index_total' aspis_statement.poseidon2.EXTERNAL_INITIAL 1#usize (by decide)
  obtain ⟨out, hout⟩ := full_round_m31_constants_packed_total a1 a2
  exact ⟨out, by simp only [hst, hst1, ha, ha1, ha2, hout, bind_tc_eq, bind_ok]⟩

/-! ## Top-level `evaluate_state_only_poseidon_oracle_projected` totality -/

private theorem array_slice_range_total {α : Type} {n : Usize} (a : Array α n) (s e : Usize)
    (hse : s.val ≤ e.val) (hen : e.val ≤ n.val) :
    ∃ sl : Slice α,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := s, «end» := e } = ok sl ∧
      sl.val.length = e.val - s.val := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hcond : s.val ≤ e.val ∧ e.val ≤ a.to_slice.length := by
    simp [Array.to_slice, a.property]; exact ⟨hse, hen⟩
  split
  · exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice, a.property]; omega⟩
  · exfalso; rename_i hneg; exact hneg hcond

theorem evaluate_state_only_poseidon_oracle_projected_total
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors) :
    ∃ out, aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected
      openings selectors = ok out := by
  unfold aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected
  obtain ⟨ll, hll⟩ := array_index_total' selectors.local 0#usize (by decide)
  obtain ⟨q, hq⟩ := array_index_total' selectors.local 1#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_add_total aspis_core.field.QM31.ZERO q
  obtain ⟨q2, hq2⟩ := array_index_total' selectors.local 9#usize (by decide)
  obtain ⟨q3, hq3⟩ := qm31_add_total q1 q2
  obtain ⟨q4, hq4⟩ := array_index_total' selectors.local 10#usize (by decide)
  obtain ⟨fl, hfl⟩ := qm31_add_total q3 q4
  obtain ⟨q5, hq5⟩ := array_index_total' selectors.local 2#usize (by decide)
  obtain ⟨q6, hq6⟩ := qm31_add_total aspis_core.field.QM31.ZERO q5
  obtain ⟨q7, hq7⟩ := array_index_total' selectors.local 3#usize (by decide)
  obtain ⟨q8, hq8⟩ := qm31_add_total q6 q7
  obtain ⟨q9, hq9⟩ := array_index_total' selectors.local 4#usize (by decide)
  obtain ⟨q10, hq10⟩ := qm31_add_total q8 q9
  obtain ⟨q11, hq11⟩ := array_index_total' selectors.local 5#usize (by decide)
  obtain ⟨q12, hq12⟩ := qm31_add_total q10 q11
  obtain ⟨q13, hq13⟩ := array_index_total' selectors.local 6#usize (by decide)
  obtain ⟨q14, hq14⟩ := qm31_add_total q12 q13
  obtain ⟨q15, hq15⟩ := array_index_total' selectors.local 7#usize (by decide)
  obtain ⟨q16, hq16⟩ := qm31_add_total q14 q15
  obtain ⟨q17, hq17⟩ := array_index_total' selectors.local 8#usize (by decide)
  obtain ⟨il, hil⟩ := qm31_add_total q16 q17
  obtain ⟨leading, hleading⟩ := leading_pair_packed_total openings
  obtain ⟨full, hfull⟩ := interpolated_full_pair_packed_total openings.z selectors.local
  obtain ⟨internal, hinternal⟩ := interpolated_internal_pair_total openings.z selectors.local
  obtain ⟨pw0, hpw0⟩ := prepared_qm31_new_total ll
  obtain ⟨pw1, hpw1⟩ := prepared_qm31_new_total fl
  obtain ⟨pw2, hpw2⟩ := prepared_qm31_new_total il
  set pw := Array.make 3#usize [pw0, pw1, pw2]
  obtain ⟨pb, hpb⟩ := prepared_qm31_new_total selectors.block
  obtain ⟨out, hout⟩ := from_fn_total_usize 4#usize
    aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (openings, internal, pb, pw, leading, full) (fun g hg => by
      unfold aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      change g.val < 4 at hg
      set st : Usize := Std.Usize.wrapping_mul 4#usize g
      have hst : st.val = 4 * g.val := usize_mul_val_p 4#usize g (by change 4 * g.val < 2 ^ 32; omega)
      set en : Usize := Std.Usize.wrapping_add st 4#usize
      have hen : en.val = st.val + 4 := usize_add_val_p st 4#usize (by change st.val + 4 < 2 ^ 32; omega)
      obtain ⟨s, hs, hslen⟩ := array_slice_range_total openings.succ_z st en (by omega) (by change en.val ≤ 16; omega)
      obtain ⟨tgt, htgt⟩ := qm31_pack_base4_total s (by omega)
      obtain ⟨s1, hs1, hs1len⟩ := array_slice_range_total internal st en (by omega) (by change en.val ≤ 16; omega)
      obtain ⟨intg, hintg⟩ := qm31_pack_base4_total s1 (by omega)
      obtain ⟨lq, hlq⟩ := array_index_total' leading g (by change g.val < 4; omega)
      obtain ⟨d1, hd1⟩ := qm31_sub_total tgt lq
      obtain ⟨fq, hfq⟩ := array_index_total' full g (by change g.val < 4; omega)
      obtain ⟨d2, hd2⟩ := qm31_sub_total tgt fq
      obtain ⟨d3, hd3⟩ := qm31_sub_total tgt intg
      obtain ⟨sp, hsp⟩ := qm31_sum_products3_prepared_total pw (Array.make 3#usize [d1, d2, d3])
      obtain ⟨res, hres⟩ := prepared_qm31_mul_total pb sp
      refine ⟨res, ?_⟩
      dsimp only
      simp only [lift, bind_tc_eq, bind_ok]
      change (do
        let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31))
          openings.succ_z { start := st, «end» := en }
        let target ← aspis_core.field.qm31_pack_base4 s
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31))
          internal { start := st, «end» := en }
        let internal_1 ← aspis_core.field.qm31_pack_base4 s1
        let q ← Array.index_usize leading g
        let q1 ← aspis_core.field.QM31.sub target q
        let q2 ← Array.index_usize full g
        let q3 ← aspis_core.field.QM31.sub target q2
        let q4 ← aspis_core.field.QM31.sub target internal_1
        let q5 ← aspis_core.field.qm31_sum_products3_prepared pw (Array.make 3#usize [q1, q3, q4])
        let q6 ← aspis_core.field.PreparedQm31Multiplier.mul pb q5
        ok (q6, (openings, internal, pb, pw, leading, full))) = _
      simp only [hs, htgt, hs1, hintg, hlq, hd1, hfq, hd2, hd3, hsp, hres, bind_tc_eq, bind_ok])
  exact ⟨out, by simp only [hll, hq, hq1, hq2, hq3, hq4, hfl, hq5, hq6, hq7, hq8, hq9, hq10,
    hq11, hq12, hq13, hq14, hq15, hq16, hq17, hil, hleading, hfull, hinternal, hpw0, hpw1, hpw2, hpb, hout,
    bind_tc_eq, bind_ok, pw]⟩

#print axioms array_from_fn_copy_total
#print axioms qm31_pack_base4_total
#print axioms qm31_sum_products3_prepared_total
#print axioms qm31_m31_dot_7_total
#print axioms evaluate_state_only_poseidon_oracle_projected_total

end Pin3Con
