import Pin3ConMaskCopyTotal
import Pin3ConPoseidonTotal

set_option maxRecDepth 16384

noncomputable section

namespace Pin3Con

open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Local Usize / Range / RangeInclusive helpers -/

private theorem usize_two_pow_ge_s : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by omega) System.Platform.le_numBits

private theorem usize_add_one_val_s (v : Usize) (h : v.val + 1 < 2 ^ 32) :
    (Std.Usize.wrapping_add v 1#usize).val = v.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have h1 : (1#usize).val = 1 := rfl
  have h2 := usize_two_pow_ge_s
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem usize_add_val_s (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have h2 := usize_two_pow_ge_s
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem usize_mul_val_s (a b : Usize) (h : a.val * b.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h2 := usize_two_pow_ge_s
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem usize_sub_val_s (a b : Usize) (hle : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hlt : a.val < 2 ^ System.Platform.numBits := a.bv.isLt
  have hltb : b.val < 2 ^ System.Platform.numBits := b.bv.isLt
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq]
  have heq : a.val + (2 ^ System.Platform.numBits - b.val) =
      (a.val - b.val) + 2 ^ System.Platform.numBits := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem range_next_lt_s (it : core.ops.range.Range Usize)
    (hlt : it.start.val < it.«end».val) (hsmall : it.start.val < 2 ^ 31) :
    ∃ it1 : core.ops.range.Range Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, it1) ∧
      it1.start.val = it.start.val + 1 ∧ it1.«end» = it.«end» :=
  range_next_lt it hlt hsmall

private theorem range_next_done_s (it : core.ops.range.Range Usize)
    (hge : ¬ (it.start.val < it.«end».val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) :=
  range_next_done it hge

private theorem range_incl_next_exhausted (it : core.ops.range.RangeInclusive Usize)
    (he : it.exhausted = true) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize it = ok (none, it) := by
  simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.is_empty, he]

private theorem range_incl_next_lt (it : core.ops.range.RangeInclusive Usize)
    (he : it.exhausted = false) (hlt : it.start.val < it.«end».val) (hsmall : it.start.val < 2 ^ 31) :
    ∃ it1 : core.ops.range.RangeInclusive Usize,
      core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
        core.iter.range.StepUsize it = ok (some it.start, it1) ∧
      it1.start.val = it.start.val + 1 ∧ it1.«end» = it.«end» ∧ it1.exhausted = false := by
  have hmax : it.start.val < UScalar.max .Usize := by
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := usize_two_pow_ge_s
    omega
  have hlt_size : it.start.val + 1 < 2 ^ System.Platform.numBits := by
    have hp := usize_two_pow_ge_s; omega
  have hle : it.start.val ≤ it.«end».val := by omega
  have hne : it.start ≠ it.«end» := fun h => by rw [h] at hlt; omega
  refine ⟨{ start := UScalar.ofNatCore (it.start.val + 1) hlt_size, «end» := it.«end», exhausted := false }, ?_, ?_, rfl, rfl⟩
  · simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
      core.ops.range.RangeInclusive.is_empty, core.iter.range.StepUsize,
      core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
      core.cmp.impls.PartialOrdUsize.le, core.cmp.impls.PartialOrdUsize.lt,
      pure, bind_tc_eq, bind_ok, he, hle, hlt, hne, hmax]
  · simp

private theorem range_incl_next_eq (it : core.ops.range.RangeInclusive Usize)
    (he : it.exhausted = false) (heq : it.start = it.«end») :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
      core.iter.range.StepUsize it = ok (some it.start, { it with exhausted := true }) := by
  simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.is_empty, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.le,
    core.cmp.impls.PartialOrdUsize.lt, pure, bind_tc_eq, bind_ok, he, heq]

private theorem usize_div_4_total (x : Usize) :
    ∃ q : Usize, x / 4#usize = ok q ∧ q.val = x.val / 4 := by
  have hlt : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
  have hp := usize_two_pow_ge_s
  have h4v : (4#usize).bv.toNat = 4 := by
    change (4#usize).val = 4
    rfl
  have h4ne : (4#System.Platform.numBits) ≠ 0#System.Platform.numBits := by
    intro h
    have hv := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (by omega : 4 < 2 ^ System.Platform.numBits)] at hv
  refine ⟨⟨Div.div x.bv (4#usize).bv⟩, ?_, ?_⟩
  · simp [HDiv.hDiv, UScalar.div]
    exact h4ne
  · exact (@BitVec.toNat_udiv _ x.bv (4#usize).bv).trans (by rw [h4v]; rfl)

/-! ## Basic semantic terminal helpers -/

theorem sem_lift_m31_total (v : aspis_core.field.M31) :
    ∃ q, aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 v = ok q := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31
    aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
  exact ⟨_, by simp [bind_tc_eq, bind_ok]; rfl⟩

theorem bounded_append_carry_total (index : U64) :
    ∃ c, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry index = ok c ∧
      c.val ≤ 20 := by
  have hloop : ∀ (k : Nat) (carry : Usize) (idx : U64),
      carry.val + k = 20 →
      ∃ c, aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop idx carry = ok c ∧
        c.val ≤ 20 := by
    intro k
    induction k with
    | zero =>
      intro carry idx hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
      have hlt : ¬ (carry < 20#usize) := by change ¬ (carry.val < 20); omega
      refine ⟨carry, Pin3Fold.loop_done_step _ _ carry ?_, by omega⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro carry idx hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop
      have hlt : carry < 20#usize := by change carry.val < 20; omega
      by_cases h0 : (idx &&& 1#u64) = 0#u64
      · refine ⟨carry, Pin3Fold.loop_done_step _ _ carry ?_, by omega⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
        simp [hlt, h0, lift, bind_tc_eq, bind_ok]
      · set carry1 : Usize := Std.Usize.wrapping_add carry 1#usize
        have hcarry1 : carry1.val = carry.val + 1 := usize_add_one_val_s carry (by omega)
        set idx1 : U64 := Std.U64.wrapping_shr idx 1#u32
        obtain ⟨c, hc, hcle⟩ := ih carry1 idx1 (by omega)
        refine ⟨c, Pin3Fold.loop_cont_step _ _ (idx1, carry1) _ ?_ hc, hcle⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry_loop.body
        simp [hlt, h0, lift, bind_tc_eq, bind_ok, idx1, carry1]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
  exact hloop 20 0#usize index (by decide)

theorem add_preweighted_total {N : Usize}
    (packed : Array aspis_core.field.QM31 24#usize)
    (start : Usize) (values : Array aspis_core.field.QM31 N)
    (hpos : 0 < N.val) (hle : start.val + N.val ≤ 96) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted packed start values = ok out := by
  have hcl : ∀ (group : Usize) (hg : group.val < 24) (j : Usize) (hj : j.val < 4),
      ∃ q, (aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N).call_mut
        (group, start, values) j = ok (q, (group, start, values)) := by
    intro group hg j hj
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
    set g4 : Usize := Std.Usize.wrapping_mul 4#usize group
    have hg4 : g4.val = 4 * group.val := usize_mul_val_s 4#usize group (by change 4 * group.val < 2 ^ 32; omega)
    set src : Usize := Std.Usize.wrapping_add g4 j
    have hsrc : src.val = 4 * group.val + j.val := by
      have h := usize_add_val_s g4 j (by omega); change src.val = g4.val + j.val at h; omega
    by_cases hge : src >= start
    · set en : Usize := Std.Usize.wrapping_add start N
      have hen : en.val = start.val + N.val := usize_add_val_s start N (by omega)
      by_cases hlt : src < en
      · change start.val ≤ src.val at hge
        change src.val < en.val at hlt
        set idx : Usize := Std.Usize.wrapping_sub src start
        have hidx : idx.val = src.val - start.val := usize_sub_val_s src start hge
        obtain ⟨q, hq⟩ := array_index_total' values idx (by omega)
        refine ⟨q, ?_⟩
        dsimp only
        simp only [lift, bind_tc_eq, bind_ok]
        change (if src >= start then if src < en then do let q ← values.index_usize idx; ok (q, (group, start, values)) else ok (aspis_core.field.QM31.ZERO, (group, start, values)) else ok (aspis_core.field.QM31.ZERO, (group, start, values))) = _
        simp only [show src >= start from hge, show src < en from hlt, ↓reduceIte, hq, bind_tc_eq, bind_ok]
      · refine ⟨aspis_core.field.QM31.ZERO, ?_⟩
        dsimp only
        simp only [lift, bind_tc_eq, bind_ok]
        change (if src >= start then if src < en then do let q ← values.index_usize (Std.Usize.wrapping_sub src start); ok (q, (group, start, values)) else ok (aspis_core.field.QM31.ZERO, (group, start, values)) else ok (aspis_core.field.QM31.ZERO, (group, start, values))) = _
        simp only [hge, hlt, ↓reduceIte]
    · refine ⟨aspis_core.field.QM31.ZERO, ?_⟩
      dsimp only
      simp only [lift, bind_tc_eq, bind_ok]
      change (if src >= start then _ else ok (aspis_core.field.QM31.ZERO, (group, start, values))) = _
      simp only [hge, ↓reduceIte]
  have hloop : ∀ (k : Nat) (it : core.ops.range.RangeInclusive Usize)
      (pk : Array aspis_core.field.QM31 24#usize),
      it.«end».val < 24 →
      (it.exhausted = false → it.start.val ≤ it.«end».val ∧ it.«end».val - it.start.val + 1 = k) →
      (it.exhausted = true → k = 0) →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop it pk start values = ok out := by
    intro k
    induction k with
    | zero =>
      intro it pk hend hfalse htrue
      have hex : it.exhausted = true := by
        cases h : it.exhausted
        · exfalso; have ⟨_, h0⟩ := hfalse h; omega
        · rfl
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop
      refine ⟨pk, Pin3Fold.loop_done_step _ _ pk ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
      rw [range_incl_next_exhausted it hex]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it pk hend hfalse htrue
      have hex : it.exhausted = false := by
        cases h : it.exhausted
        · rfl
        · exfalso; have := htrue h; omega
      have ⟨hstle, hdiff⟩ := hfalse hex
      obtain ⟨lanes, hlanes⟩ := from_fn_total_usize 4#usize
        (aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 N)
        (it.start, start, values) (fun j hj => hcl it.start (by omega) j hj)
      obtain ⟨q, hq⟩ := array_index_total' pk it.start (by change it.start.val < 24; omega)
      obtain ⟨q1, hq1⟩ := qm31_pack_base4_total (Array.to_slice lanes) (by simp [Array.to_slice, lanes.property])
      obtain ⟨q2, hq2⟩ := qm31_add_total q q1
      obtain ⟨pk1, hpk1⟩ := array_update_total' pk it.start q2 (by change it.start.val < 24; omega)
      by_cases heq : it.start = it.«end»
      · have hk0 : k = 0 := by rw [heq] at hdiff; omega
        set it1 : core.ops.range.RangeInclusive Usize := { it with exhausted := true }
        obtain ⟨out, hout⟩ := ih it1 pk1 (by simp [it1]; exact hend)
          (by intro hf; simp [it1] at hf) (fun _ => hk0)
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, pk1) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
        rw [range_incl_next_eq it hex heq]
        simp [hlanes, hq, hq1, hq2, hpk1, lift, bind_tc_eq, bind_ok, it1]
      · have hlt : it.start.val < it.«end».val := by
          have : it.start.val ≠ it.«end».val := fun h => heq (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨it1, hnext, hst1, hend1, hex1⟩ := range_incl_next_lt it hex hlt (by omega)
        obtain ⟨out, hout⟩ := ih it1 pk1 (by rw [hend1]; exact hend)
          (fun _ => ⟨by rw [hend1]; omega, by rw [hend1]; omega⟩)
          (fun ht => by rw [hex1] at ht; cases ht)
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, pk1) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body
        rw [hnext]
        simp [hlanes, hq, hq1, hq2, hpk1, lift, bind_tc_eq, bind_ok]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted
  obtain ⟨first, hfirst, hfirst_val⟩ := usize_div_4_total start
  set i0 : Usize := Std.Usize.wrapping_add start N
  have hi0 : i0.val = start.val + N.val := usize_add_val_s start N (by omega)
  set i1 : Usize := Std.Usize.wrapping_sub i0 1#usize
  have hi1 : i1.val = i0.val - 1 := usize_sub_val_s i0 1#usize (by change 1 ≤ i0.val; omega)
  obtain ⟨last, hlast, hlast_val⟩ := usize_div_4_total i1
  have hfl : first.val ≤ last.val := by omega
  have hlast_lt : last.val < 24 := by omega
  have hnew : core.ops.range.RangeInclusive.new first last = ok { start := first, «end» := last, exhausted := false } := rfl
  obtain ⟨out, hout⟩ := hloop (last.val - first.val + 1)
    { start := first, «end» := last, exhausted := false } packed hlast_lt
    (fun _ => ⟨hfl, rfl⟩) (fun h => by cases h)
  exact ⟨out, by simp [hfirst, hlast, hnew, hout, lift, bind_tc_eq, bind_ok, i0, i1]⟩

theorem sum_high_total (hclone : StdRangeCloneUsizeTotal)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ranges : Slice (core.ops.range.Range Usize))
    (hvalid : ∀ r ∈ ranges.val, r.start.val ≤ r.«end».val ∧ r.«end».val ≤ 64) :
    ∃ q, aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high selectors ranges = ok q := by
  have hinner : ∀ (sels : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
      (k : Nat) (it : core.ops.range.Range Usize) (sum : aspis_core.field.QM31),
      it.«end».val ≤ 64 → it.start.val + k = it.«end».val →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0 it sels sum = ok out := by
    intro sels k
    induction k with
    | zero =>
      intro it sum hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0
      refine ⟨(sels, sum), Pin3Fold.loop_done_step _ _ (sels, sum) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sum hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      obtain ⟨q, hq⟩ := array_index_total' sels.high it.start (by change it.start.val < 64; omega)
      obtain ⟨sum1, hsum1⟩ := qm31_add_total sum q
      obtain ⟨out, hout⟩ := ih it1 sum1 (by rw [hend1]; exact hend) (by rw [hend1]; omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, sum1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0_loop0.body
      simp [hnext, hq, hsum1, bind_tc_eq, bind_ok]
  have houter : ∀ (k : Nat) (it : core.slice.iter.Iter (core.ops.range.Range Usize))
      (sels : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
      (sum : aspis_core.field.QM31),
      it.slice = ranges → it.i + k = it.slice.length →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0 it sels sum = ok out := by
    intro k
    induction k with
    | zero =>
      intro it sels sum hsl hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      have hlt : ¬ (it.i < it.slice.length) := by omega
      refine ⟨sum, Pin3Fold.loop_done_step _ _ sum ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body
      unfold core.slice.iter.IteratorSliceIter.next
      simp [hlt, bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it sels sum hsl hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      have hlt : it.i < it.slice.length := by omega
      set r := it.slice.val[it.i]'(by simpa using hlt)
      have hr_mem : r ∈ ranges.val := by rw [← hsl]; exact List.getElem_mem _
      have ⟨hrs, hre⟩ := hvalid r hr_mem
      set it1 : core.slice.iter.Iter (core.ops.range.Range Usize) := { it with i := it.i + 1 }
      have hnext : core.slice.iter.IteratorSliceIter.next it = ok (some r, it1) := by
        unfold core.slice.iter.IteratorSliceIter.next
        simp [hlt, r, it1]
      have hcl_eq := hclone r
      obtain ⟨⟨sels1, sum1⟩, hmid⟩ := hinner sels (r.«end».val - r.start.val) r sum hre (by omega)
      obtain ⟨out, hout⟩ := ih it1 sels1 sum1 (by dsimp only [it1]; exact hsl) (by dsimp only [it1]; omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, sels1, sum1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body
      simp [hnext, hcl_eq, hmid, bind_tc_eq, bind_ok]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high
  have hiter : ∃ it : core.slice.iter.Iter (core.ops.range.Range Usize),
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter ranges = ok it ∧
      it.slice = ranges ∧ it.i = 0 := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨it, hit, hitsl, hiti⟩ := hiter
  obtain ⟨out, hout⟩ := houter it.slice.length it selectors aspis_core.field.QM31.ZERO hitsl (by omega)
  exact ⟨out, by simp only [hit, hout, bind_tc_eq, bind_ok]⟩

theorem reconstruct_10_total (view : Array aspis_core.field.QM31 16#usize) :
    ∃ q, aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 view = ok q := by
  have hloop : ∀ (k : Nat) (i : Usize) (acc : aspis_core.field.QM31),
      i.val = k → k ≤ 9 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop view acc i = ok out := by
    intro k
    induction k with
    | zero =>
      intro i acc hi _
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop
      have hgt : ¬ (i > 0#usize) := by change ¬ (i.val > 0); omega
      refine ⟨acc, Pin3Fold.loop_done_step _ _ acc ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
      simp only [hgt, ↓reduceIte]
    | succ k ih =>
      intro i acc hi hle
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop
      have hgt : i > 0#usize := by change i.val > 0; omega
      set i1 : Usize := Std.Usize.wrapping_sub i 1#usize
      have hi1 : i1.val = k := by
        have h := usize_sub_val_s i 1#usize (by change 1 ≤ i.val; omega); change i1.val = i.val - 1 at h; omega
      obtain ⟨q, hq⟩ := qm31_add_total acc acc
      obtain ⟨q1, hq1⟩ := array_index_total' view i1 (by change i1.val < 16; omega)
      obtain ⟨acc1, hacc1⟩ := qm31_add_total q q1
      obtain ⟨out, hout⟩ := ih i1 acc1 hi1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (acc1, i1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
      simp [hgt, hq, hq1, hacc1, lift, bind_tc_eq, bind_ok, i1]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10
  obtain ⟨acc, hacc⟩ := array_index_total' view 9#usize (by decide)
  obtain ⟨out, hout⟩ := hloop 9 9#usize acc (by decide) (by omega)
  exact ⟨out, by simp only [hacc, hout, bind_tc_eq, bind_ok]⟩

theorem empty_root_total (hmap : StdArrayMapTotal) (level : Usize) (hl : level.val < 20) :
    ∃ a, aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root level = ok a := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root
  obtain ⟨a, ha⟩ := array_index_total'
    aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
    level (by change level.val < 21; omega)
  obtain ⟨out, hout, _⟩ := hmap
    P.Insts.CoreOpsFunctionFnMutTupleU32M31 a
    aspis_core.field.M31.constructor
    aspis_core.field.M31.constructor
    (fun x => by simp [P.Insts.CoreOpsFunctionFnMutTupleU32M31, P.Insts.CoreOpsFunctionFnMutTupleU32M31.call_mut])
    (fun _ => ⟨_, by unfold aspis_core.field.M31.constructor; rfl⟩)
  exact ⟨out, by simp only [ha, hout, bind_tc_eq, bind_ok]⟩

/-! ## Schedule, digest, path, value, occupancy, scalar lanes -/

theorem initial_variant_selectors_total
    (variant : aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant)
    (h27 h28 h29 : aspis_core.field.QM31) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors variant h27 h28 h29 = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.initial_variant_selectors
  cases variant
  · obtain ⟨q, hq⟩ := qm31_add_total h27 h28
    exact ⟨(h27, aspis_core.field.QM31.ZERO, q, h29), by simp [hq, bind_tc_eq, bind_ok]⟩
  · obtain ⟨q, hq⟩ := qm31_add_total h27 h28
    obtain ⟨q1, hq1⟩ := qm31_add_total q h29
    exact ⟨(aspis_core.field.QM31.ZERO, q1, aspis_core.field.QM31.ZERO, aspis_core.field.QM31.ZERO),
      by simp [hq, hq1, bind_tc_eq, bind_ok]⟩

theorem absorption_lanes_literal_total
    (low fixed c2 c8 nodes : aspis_core.field.QM31)
    (openings : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal
      low fixed c2 c8 nodes openings = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal
  refine from_fn_total_usize 16#usize _ (fixed, c2, c8, nodes, low, openings) (fun j hj => ?_)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    aspis_statement.pool_v1.pair_forest_semantic_terminal.absorption_lanes_literal.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
  obtain ⟨q5, hq5⟩ := array_index_total' openings j hj
  by_cases h1 : j.val < 2
  · obtain ⟨q4, hq4⟩ := qm31_mul_total low fixed
    obtain ⟨q6, hq6⟩ := qm31_mul_total q4 q5
    exact ⟨q6, by simp [h1, hq4, hq5, hq6, bind_tc_eq, bind_ok]⟩
  · by_cases h2 : j.val < aspis_statement.poseidon2.RATE.val
    · obtain ⟨b, hb⟩ := qm31_add_total fixed c2
      obtain ⟨q4, hq4⟩ := qm31_mul_total low b
      obtain ⟨q6, hq6⟩ := qm31_mul_total q4 q5
      exact ⟨q6, by simp [h1, h2, hb, hq4, hq5, hq6, bind_tc_eq, bind_ok]⟩
    · obtain ⟨b0, hb0⟩ := qm31_add_total fixed c2
      obtain ⟨b1, hb1⟩ := qm31_add_total b0 c8
      obtain ⟨b, hb⟩ := qm31_add_total b1 nodes
      obtain ⟨q4, hq4⟩ := qm31_mul_total low b
      obtain ⟨q6, hq6⟩ := qm31_mul_total q4 q5
      exact ⟨q6, by simp [h1, h2, hb0, hb1, hb, hq4, hq5, hq6, bind_tc_eq, bind_ok]⟩

theorem semantic_initial_and_absorption_total (hclone : StdRangeCloneUsizeTotal)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption
      pub openings selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption
  obtain ⟨nodes, hnodes⟩ := sum_high_total hclone selectors
    (Array.to_slice (Array.make 2#usize [
      ({ start := 4#usize, «end» := 25#usize } : core.ops.range.Range Usize),
      ({ start := 33#usize, «end» := 57#usize } : core.ops.range.Range Usize)]))
    (by intro r hr; simp [Array.to_slice] at hr; rcases hr with rfl | rfl <;> decide)
  obtain ⟨q, hq⟩ := array_index_total' selectors.high 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := array_index_total' selectors.high 1#usize (by decide)
  obtain ⟨q2, hq2⟩ := qm31_add_total q q1
  obtain ⟨q3, hq3⟩ := array_index_total' selectors.high 25#usize (by decide)
  obtain ⟨q4, hq4⟩ := qm31_add_total q2 q3
  obtain ⟨q5, hq5⟩ := array_index_total' selectors.high 30#usize (by decide)
  obtain ⟨fc, hfc⟩ := qm31_add_total q4 q5
  obtain ⟨q6, hq6⟩ := array_index_total' selectors.high 27#usize (by decide)
  obtain ⟨q7, hq7⟩ := array_index_total' selectors.high 28#usize (by decide)
  obtain ⟨q8, hq8⟩ := array_index_total' selectors.high 29#usize (by decide)
  obtain ⟨⟨tf, fx, pc8, pc2⟩, hivs⟩ := initial_variant_selectors_total pub.variant q6 q7 q8
  obtain ⟨q9, hq9⟩ := array_index_total' selectors.low 0#usize (by decide)
  obtain ⟨q10, hq10⟩ := qm31_add_total fc tf
  obtain ⟨q11, hq11⟩ := qm31_add_total q10 fx
  obtain ⟨fis, hfis⟩ := qm31_mul_total q9 q11
  obtain ⟨ris, hris⟩ := qm31_mul_total q9 nodes
  obtain ⟨full, hfull⟩ := prepared_qm31_new_total fis
  obtain ⟨q12, hq12⟩ := qm31_add_total fis ris
  obtain ⟨forr, hforr⟩ := prepared_qm31_new_total q12
  obtain ⟨init, hinit⟩ := from_fn_total_usize 16#usize
    aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (forr, openings, full) (fun j hj => by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_initial_and_absorption.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      obtain ⟨z, hz⟩ := array_index_total' openings.z j hj
      by_cases hlt : j < aspis_statement.poseidon2.RATE
      · obtain ⟨res, hres⟩ := prepared_qm31_mul_total forr z
        exact ⟨res, by simp [hlt, hz, hres, bind_tc_eq, bind_ok]⟩
      · obtain ⟨res, hres⟩ := prepared_qm31_mul_total full z
        exact ⟨res, by simp [hlt, hz, hres, bind_tc_eq, bind_ok]⟩)
  obtain ⟨q13, hq13⟩ := qm31_add_total q1 q5
  obtain ⟨nf, hnf⟩ := qm31_add_total q13 tf
  obtain ⟨q14, hq14⟩ := qm31_mul_m31_total q aspis_statement.spend.DOMAIN_OWNER_KEY
  obtain ⟨q15, hq15⟩ := qm31_mul_m31_total nf aspis_statement.spend.DOMAIN_NOTE
  obtain ⟨q16, hq16⟩ := qm31_add_total q14 q15
  obtain ⟨q17, hq17⟩ := qm31_mul_m31_total q3 aspis_statement.spend.DOMAIN_NULLIFIER
  obtain ⟨dom, hdom⟩ := qm31_add_total q16 q17
  obtain ⟨q18, hq18⟩ := qm31_mul_m31_total q 8#u32
  obtain ⟨q19, hq19⟩ := qm31_mul_m31_total nf 18#u32
  obtain ⟨q20, hq20⟩ := qm31_add_total q18 q19
  obtain ⟨q21, hq21⟩ := qm31_mul_m31_total q3 16#u32
  obtain ⟨len, hlen⟩ := qm31_add_total q20 q21
  obtain ⟨q22, hq22⟩ := array_index_total' init aspis_statement.poseidon2.RATE
    (by unfold aspis_statement.poseidon2.RATE; decide)
  obtain ⟨q23, hq23⟩ := qm31_mul_total q9 dom
  obtain ⟨q24, hq24⟩ := qm31_sub_total q22 q23
  obtain ⟨init1, hinit1⟩ := array_update_total' init aspis_statement.poseidon2.RATE q24
    (by unfold aspis_statement.poseidon2.RATE; decide)
  set r1 : Usize := Std.Usize.wrapping_add aspis_statement.poseidon2.RATE 1#usize
  have hr1 : r1.val = 9 := by
    have h := usize_add_one_val_s aspis_statement.poseidon2.RATE
      (by unfold aspis_statement.poseidon2.RATE; decide)
    change r1.val = aspis_statement.poseidon2.RATE.val + 1 at h
    have hr : aspis_statement.poseidon2.RATE.val = 8 := by unfold aspis_statement.poseidon2.RATE; decide
    omega
  obtain ⟨q25, hq25⟩ := array_index_total' init1 r1 (by change r1.val < 16; omega)
  obtain ⟨q26, hq26⟩ := qm31_mul_total q9 len
  obtain ⟨q27, hq27⟩ := qm31_sub_total q25 q26
  obtain ⟨init2, hinit2⟩ := array_update_total' init1 r1 q27 (by change r1.val < 16; omega)
  obtain ⟨q29, hq29⟩ := array_index_total' selectors.high 2#usize (by decide)
  obtain ⟨q30, hq30⟩ := qm31_add_total q2 q29
  obtain ⟨q31, hq31⟩ := qm31_add_total q30 q3
  obtain ⟨q32, hq32⟩ := array_index_total' selectors.high 26#usize (by decide)
  obtain ⟨q33, hq33⟩ := qm31_add_total q31 q32
  obtain ⟨q34, hq34⟩ := qm31_add_total q33 q5
  obtain ⟨q35, hq35⟩ := array_index_total' selectors.high 31#usize (by decide)
  obtain ⟨c8, hc8⟩ := qm31_add_total q34 q35
  obtain ⟨q36, hq36⟩ := array_index_total' selectors.high 3#usize (by decide)
  obtain ⟨q37, hq37⟩ := array_index_total' selectors.high 32#usize (by decide)
  obtain ⟨c2, hc2⟩ := qm31_add_total q36 q37
  obtain ⟨c81, hc81⟩ := qm31_add_total c8 pc8
  obtain ⟨c21, hc21⟩ := qm31_add_total c2 pc2
  obtain ⟨q38, hq38⟩ := array_index_total' selectors.low 12#usize (by decide)
  obtain ⟨abs, habs⟩ := absorption_lanes_literal_total q38 fx c21 c81 nodes openings.z
  exact ⟨(init2, abs), by simp [hnodes, hq, hq1, hq2, hq3, hq4, hq5, hfc, hq6, hq7, hq8, hivs,
    hq9, hq10, hq11, hfis, hris, hfull, hq12, hforr, hinit, hq13, hnf, hq14, hq15, hq16, hq17, hdom,
    hq18, hq19, hq20, hq21, hlen, hq22, hq23, hq24, hinit1, hq25, hq26, hq27, hinit2,
    hq29, hq30, hq31, hq32, hq33, hq34, hq35, hc8, hq36, hq37, hc2, hc81, hc21, hq38, habs,
    lift, bind_tc_eq, bind_ok, r1]⟩

theorem add_digest_binding_total
    (output : Array aspis_core.field.QM31 8#usize)
    (selector : aspis_core.field.QM31)
    (opened : Array aspis_core.field.QM31 16#usize)
    (start : Usize) (hstart : start.val + 8 ≤ 16)
    (expected : Array aspis_core.field.M31 8#usize) (right_tweak : Bool) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
      output selector opened start expected right_tweak = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize) (out0 : Array aspis_core.field.QM31 8#usize),
      it.«end».val = 8 → it.start.val + k = 8 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
        it out0 selector opened start expected right_tweak = ok out := by
    intro k
    induction k with
    | zero =>
      intro it out0 hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
      refine ⟨out0, Pin3Fold.loop_done_step _ _ out0 ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it out0 hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      obtain ⟨tgt, htgt⟩ := array_index_total' expected it.start (by change it.start.val < 8; omega)
      have htgt1 : ∃ t1, (if right_tweak then
            do let m ← if Std.Usize.wrapping_add it.start 1#usize = aspis_statement.poseidon2.DIGEST_ELEMS
                 then aspis_core.field.M31.add tgt aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
                 else ok tgt
               ok (it1, m)
          else ok (it1, tgt)) = ok (it1, t1) := by
        cases right_tweak
        · exact ⟨tgt, rfl⟩
        · by_cases heq : Std.Usize.wrapping_add it.start 1#usize = aspis_statement.poseidon2.DIGEST_ELEMS
          · obtain ⟨m, hm⟩ := m31_add_total tgt aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
            exact ⟨m, by simp [heq, hm, bind_tc_eq, bind_ok]⟩
          · exact ⟨tgt, by simp [heq, bind_tc_eq, bind_ok]⟩
      obtain ⟨t1, ht1⟩ := htgt1
      obtain ⟨q, hq⟩ := array_index_total' out0 it.start (by change it.start.val < 8; omega)
      set idx : Usize := Std.Usize.wrapping_add start it.start
      have hidx : idx.val = start.val + it.start.val := usize_add_val_s start it.start (by omega)
      obtain ⟨q1, hq1⟩ := array_index_total' opened idx (by change idx.val < 16; omega)
      obtain ⟨q2, hq2⟩ := sem_lift_m31_total t1
      obtain ⟨q3, hq3⟩ := qm31_sub_total q1 q2
      obtain ⟨q4, hq4⟩ := qm31_mul_total selector q3
      obtain ⟨q5, hq5⟩ := qm31_add_total q q4
      obtain ⟨out1, hout1⟩ := array_update_total' out0 it.start q5 (by change it.start.val < 8; omega)
      obtain ⟨res, hres⟩ := ih it1 out1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨res, Pin3Fold.loop_cont_step _ _ (it1, out1) _ ?_ hres⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body
      simp [hnext, htgt, ht1, hq, hq1, hq2, hq3, hq4, hq5, hout1, lift, bind_tc_eq, bind_ok, idx]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
  exact hloop 8 { start := 0#usize, «end» := aspis_statement.poseidon2.DIGEST_ELEMS } output
    (by unfold aspis_statement.poseidon2.DIGEST_ELEMS; decide) (by decide)

theorem add_schedule_lanes_total (hclone : StdRangeCloneUsizeTotal)
    (packed : Array aspis_core.field.QM31 24#usize)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes
      packed pub openings selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes
  obtain ⟨⟨init, abs⟩, hia⟩ := semantic_initial_and_absorption_total hclone pub openings selectors
  obtain ⟨p1, hp1⟩ := add_preweighted_total packed 0#usize init (by decide) (by decide)
  obtain ⟨out, hout⟩ := add_preweighted_total p1 16#usize abs (by decide) (by decide)
  exact ⟨out, by simp [hia, hp1, hout, bind_tc_eq, bind_ok]⟩

theorem path_lanes_literal_total
    (ps : aspis_core.field.QM31)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal ps openings = ok out := by
  have hloop : ∀ (bit : aspis_core.field.QM31) (k : Nat) (it : core.ops.range.Range Usize)
      (path : Array aspis_core.field.QM31 17#usize),
      it.«end».val = 8 → it.start.val + k = 8 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
        it ps openings.z openings.succ_z bit path = ok out := by
    intro bit k
    induction k with
    | zero =>
      intro it path hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
      refine ⟨path, Pin3Fold.loop_done_step _ _ path ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it path hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      set i1 : Usize := Std.Usize.wrapping_add 1#usize it.start
      have hi1 : i1.val = 1 + it.start.val := usize_add_val_s 1#usize it.start (by change 1 + it.start.val < 2 ^ 32; omega)
      set i2 : Usize := Std.Usize.wrapping_add aspis_statement.poseidon2.RATE it.start
      have hi2 : i2.val = 8 + it.start.val := by
        have h := usize_add_val_s aspis_statement.poseidon2.RATE it.start
          (by unfold aspis_statement.poseidon2.RATE; change 8 + it.start.val < 2 ^ 32; omega)
        change i2.val = aspis_statement.poseidon2.RATE.val + it.start.val at h
        have hr : aspis_statement.poseidon2.RATE.val = 8 := by unfold aspis_statement.poseidon2.RATE; decide
        omega
      set i30 : Usize := Std.Usize.wrapping_add 1#usize aspis_statement.poseidon2.DIGEST_ELEMS
      have hi30 : i30.val = 9 := by
        have h := usize_add_val_s 1#usize aspis_statement.poseidon2.DIGEST_ELEMS
          (by unfold aspis_statement.poseidon2.DIGEST_ELEMS; decide)
        change i30.val = 1 + aspis_statement.poseidon2.DIGEST_ELEMS.val at h
        have hd : aspis_statement.poseidon2.DIGEST_ELEMS.val = 8 := by unfold aspis_statement.poseidon2.DIGEST_ELEMS; decide
        omega
      set i3 : Usize := Std.Usize.wrapping_add i30 it.start
      have hi3 : i3.val = 9 + it.start.val := by
        have h := usize_add_val_s i30 it.start (by omega); change i3.val = i30.val + it.start.val at h; omega
      obtain ⟨cur, hcur⟩ := array_index_total' openings.z i1 (by change i1.val < 16; omega)
      obtain ⟨q, hq⟩ := qm31_sub_total aspis_core.field.QM31.ONE bit
      obtain ⟨q1, hq1⟩ := qm31_mul_total ps q
      obtain ⟨q2, hq2⟩ := array_index_total' openings.succ_z it.start (by change it.start.val < 16; omega)
      obtain ⟨q3, hq3⟩ := qm31_sub_total q2 cur
      obtain ⟨q4, hq4⟩ := qm31_mul_total q1 q3
      obtain ⟨p1, hp1⟩ := array_update_total' path i1 q4 (by change i1.val < 17; omega)
      obtain ⟨q5, hq5⟩ := qm31_mul_total ps bit
      obtain ⟨q6, hq6⟩ := array_index_total' openings.succ_z i2 (by change i2.val < 16; omega)
      obtain ⟨q7, hq7⟩ := qm31_sub_total q6 cur
      obtain ⟨q8, hq8⟩ := qm31_mul_total q5 q7
      obtain ⟨p2, hp2⟩ := array_update_total' p1 i3 q8 (by change i3.val < 17; omega)
      obtain ⟨out, hout⟩ := ih it1 p2 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, p2) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body
      simp [hnext, hcur, hq, hq1, hq2, hq3, hq4, hp1, hq5, hq6, hq7, hq8, hp2, lift, bind_tc_eq, bind_ok, i1, i2, i3, i30]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal
  obtain ⟨bit, hbit⟩ := array_index_total' openings.z 0#usize (by decide)
  obtain ⟨q, hq⟩ := qm31_sub_total bit aspis_core.field.QM31.ONE
  obtain ⟨q1, hq1⟩ := qm31_mul_total bit q
  obtain ⟨q2, hq2⟩ := qm31_mul_total ps q1
  obtain ⟨a, ha⟩ := array_update_total' (Array.repeat 17#usize aspis_core.field.QM31.ZERO) 0#usize q2 (by decide)
  obtain ⟨out, hout⟩ := hloop bit 8 { start := 0#usize, «end» := aspis_statement.poseidon2.DIGEST_ELEMS } a
    (by unfold aspis_statement.poseidon2.DIGEST_ELEMS; decide) (by decide)
  exact ⟨out, by simp only [hbit, hq, hq1, hq2, ha, hout, bind_tc_eq, bind_ok]⟩

theorem add_path_lanes_total (hclone : StdRangeCloneUsizeTotal)
    (packed : Array aspis_core.field.QM31 24#usize)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes
      packed openings selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes
  obtain ⟨q, hq⟩ := sum_high_total hclone selectors
    (Array.to_slice (Array.make 1#usize [({ start := 57#usize, «end» := 63#usize } : core.ops.range.Range Usize)]))
    (by intro r hr; simp [Array.to_slice] at hr; subst hr; decide)
  obtain ⟨q1, hq1⟩ := array_index_total' selectors.low 1#usize (by decide)
  obtain ⟨q2, hq2⟩ := array_index_total' selectors.low 5#usize (by decide)
  obtain ⟨q3, hq3⟩ := qm31_add_total q1 q2
  obtain ⟨q4, hq4⟩ := array_index_total' selectors.low 9#usize (by decide)
  obtain ⟨q5, hq5⟩ := qm31_add_total q3 q4
  obtain ⟨q6, hq6⟩ := array_index_total' selectors.low 13#usize (by decide)
  obtain ⟨q7, hq7⟩ := qm31_add_total q5 q6
  obtain ⟨ps, hps⟩ := qm31_mul_total q q7
  obtain ⟨path, hpath⟩ := path_lanes_literal_total ps openings
  obtain ⟨out, hout⟩ := add_preweighted_total packed 32#usize path (by decide) (by decide)
  exact ⟨out, by simp only [lift, hq, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hps, hpath, hout, bind_tc_eq, bind_ok]⟩

theorem partial_range_total
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    ∃ out, aspis_statement.pool_v1.fee_conservation.partial_range openings = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize)
      (op : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (res : Array aspis_core.field.QM31 31#usize) (rec_ : aspis_core.field.QM31),
      it.«end».val = 30 → it.start.val + k = 30 →
      ∃ out, aspis_statement.pool_v1.fee_conservation.partial_range_loop it op res rec_ = ok out := by
    intro k
    induction k with
    | zero =>
      intro it op res rec_ hend hsum
      unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop
      refine ⟨(op, res, rec_), Pin3Fold.loop_done_step _ _ (op, res, rec_) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it op res rec_ hend hsum
      unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      have hval : ∃ v, (if it.start.val < 10 then
            do let v1 ← Array.index_usize op.z (Std.Usize.wrapping_add 3#usize it.start)
               ok (op.z, op.succ_z, op.xor12_z, it1, v1)
          else
            do let q ← if it.start.val < 24 then
                 Array.index_usize op.succ_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize it.start) 10#usize)
               else
                 Array.index_usize op.xor12_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize it.start) 24#usize)
               ok (op.z, op.succ_z, op.xor12_z, it1, q)) = ok (op.z, op.succ_z, op.xor12_z, it1, v) := by
        by_cases h1 : it.start.val < 10
        · set i0 : Usize := Std.Usize.wrapping_add 3#usize it.start
          have hi0 : i0.val = 3 + it.start.val := usize_add_val_s 3#usize it.start (by change 3 + it.start.val < 2 ^ 32; omega)
          obtain ⟨v, hv⟩ := array_index_total' op.z i0 (by change i0.val < 16; omega)
          exact ⟨v, by simp [h1, hv, bind_tc_eq, bind_ok, i0]⟩
        · by_cases h2 : it.start.val < 24
          · set i0 : Usize := Std.Usize.wrapping_add 2#usize it.start
            have hi0 : i0.val = 2 + it.start.val := usize_add_val_s 2#usize it.start (by change 2 + it.start.val < 2 ^ 32; omega)
            set i1 : Usize := Std.Usize.wrapping_sub i0 10#usize
            have hi1 : i1.val = i0.val - 10 := usize_sub_val_s i0 10#usize (by change 10 ≤ i0.val; omega)
            obtain ⟨v, hv⟩ := array_index_total' op.succ_z i1 (by change i1.val < 16; omega)
            exact ⟨v, by simp [h1, h2, hv, bind_tc_eq, bind_ok, i0, i1]⟩
          · set i0 : Usize := Std.Usize.wrapping_add 10#usize it.start
            have hi0 : i0.val = 10 + it.start.val := usize_add_val_s 10#usize it.start (by change 10 + it.start.val < 2 ^ 32; omega)
            set i1 : Usize := Std.Usize.wrapping_sub i0 24#usize
            have hi1 : i1.val = i0.val - 24 := usize_sub_val_s i0 24#usize (by change 24 ≤ i0.val; omega)
            obtain ⟨v, hv⟩ := array_index_total' op.xor12_z i1 (by change i1.val < 16; omega)
            exact ⟨v, by simp [h1, h2, hv, bind_tc_eq, bind_ok, i0, i1]⟩
      obtain ⟨v, hv⟩ := hval
      obtain ⟨q, hq⟩ := qm31_square_total v
      obtain ⟨q1, hq1⟩ := qm31_sub_total q v
      obtain ⟨res1, hres1⟩ := array_update_total' res it.start q1 (by change it.start.val < 31; omega)
      obtain ⟨q2, hq2⟩ := qm31_mul_m31_total v (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 it.start))
      obtain ⟨rec1, hrec1⟩ := qm31_add_total rec_ q2
      obtain ⟨out, hout⟩ := ih it1 op res1 rec1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, op, res1, rec1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
      simp only [hnext, lift, bind_tc_eq, bind_ok]
      simp [hv, hq, hq1, hres1, hq2, hrec1, bind_tc_eq, bind_ok]
  unfold aspis_statement.pool_v1.fee_conservation.partial_range
  obtain ⟨⟨op1, res1, rec1⟩, hres⟩ := hloop 30 { start := 0#usize, «end» := 30#usize } openings
    (Array.repeat 31#usize aspis_core.field.QM31.ZERO) aspis_core.field.QM31.ZERO (by decide) (by decide)
  obtain ⟨q, hq⟩ := array_index_total' op1.z 2#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_sub_total q rec1
  obtain ⟨out, hout⟩ := array_update_total' res1 30#usize q1 (by decide)
  exact ⟨out, by simp [hres, hq, hq1, hout, bind_tc_eq, bind_ok]⟩

theorem add_value_lanes_total (hmap : StdArrayMapTotal)
    (fee_amount : U32)
    (packed : Array aspis_core.field.QM31 24#usize)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes
      fee_amount packed openings selectors = ok out := by
  have hloop0 : ∀ (op : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (k : Nat) (idx : Usize) (rng : Array aspis_core.field.QM31 33#usize),
      idx.val + k = 10 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0 op rng idx = ok out := by
    intro op k
    induction k with
    | zero =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      have hlt : ¬ (idx < 10#usize) := by change ¬ (idx.val < 10); omega
      refine ⟨(op, rng), Pin3Fold.loop_done_step _ _ (op, rng) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      have hlt : idx < 10#usize := by change idx.val < 10; omega
      obtain ⟨q, hq⟩ := array_index_total' op.z idx (by change idx.val < 16; omega)
      obtain ⟨q1, hq1⟩ := qm31_square_total q
      obtain ⟨q2, hq2⟩ := qm31_sub_total q1 q
      obtain ⟨rng1, hrng1⟩ := array_update_total' rng idx q2 (by change idx.val < 33; omega)
      set idx1 : Usize := Std.Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := usize_add_one_val_s idx (by omega)
      obtain ⟨out, hout⟩ := ih idx1 rng1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (rng1, idx1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
      simp [hlt, hq, hq1, hq2, hrng1, lift, bind_tc_eq, bind_ok, idx1]
  have hloop1 : ∀ (op : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (k : Nat) (idx : Usize) (rng : Array aspis_core.field.QM31 33#usize),
      idx.val + k = 10 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1 op rng idx = ok out := by
    intro op k
    induction k with
    | zero =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      have hlt : ¬ (idx < 10#usize) := by change ¬ (idx.val < 10); omega
      refine ⟨(op, rng), Pin3Fold.loop_done_step _ _ (op, rng) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      have hlt : idx < 10#usize := by change idx.val < 10; omega
      obtain ⟨q, hq⟩ := array_index_total' op.succ_z idx (by change idx.val < 16; omega)
      obtain ⟨q1, hq1⟩ := qm31_square_total q
      obtain ⟨q2, hq2⟩ := qm31_sub_total q1 q
      set pos : Usize := Std.Usize.wrapping_add 10#usize idx
      have hpos : pos.val = 10 + idx.val := usize_add_val_s 10#usize idx (by change 10 + idx.val < 2 ^ 32; omega)
      obtain ⟨rng1, hrng1⟩ := array_update_total' rng pos q2 (by change pos.val < 33; omega)
      set idx1 : Usize := Std.Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := usize_add_one_val_s idx (by omega)
      obtain ⟨out, hout⟩ := ih idx1 rng1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (rng1, idx1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
      simp [hlt, hq, hq1, hq2, hrng1, lift, bind_tc_eq, bind_ok, pos, idx1]
  have hloop2 : ∀ (op : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
      (k : Nat) (idx : Usize) (rng : Array aspis_core.field.QM31 33#usize),
      idx.val + k = 10 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2 op rng idx = ok out := by
    intro op k
    induction k with
    | zero =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      have hlt : ¬ (idx < 10#usize) := by change ¬ (idx.val < 10); omega
      refine ⟨(op, rng), Pin3Fold.loop_done_step _ _ (op, rng) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro idx rng hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      have hlt : idx < 10#usize := by change idx.val < 10; omega
      obtain ⟨q, hq⟩ := array_index_total' op.xor12_z idx (by change idx.val < 16; omega)
      obtain ⟨q1, hq1⟩ := qm31_square_total q
      obtain ⟨q2, hq2⟩ := qm31_sub_total q1 q
      set pos : Usize := Std.Usize.wrapping_add 20#usize idx
      have hpos : pos.val = 20 + idx.val := usize_add_val_s 20#usize idx (by change 20 + idx.val < 2 ^ 32; omega)
      obtain ⟨rng1, hrng1⟩ := array_update_total' rng pos q2 (by change pos.val < 33; omega)
      set idx1 : Usize := Std.Usize.wrapping_add idx 1#usize
      have hidx1 : idx1.val = idx.val + 1 := usize_add_one_val_s idx (by omega)
      obtain ⟨out, hout⟩ := ih idx1 rng1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (rng1, idx1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
      simp [hlt, hq, hq1, hq2, hrng1, lift, bind_tc_eq, bind_ok, pos, idx1]
  have hloop3 : ∀ (rs : aspis_core.field.QM31) (k : Nat)
      (it : core.slice.iter.IterMut aspis_core.field.QM31)
      (bk : core.slice.iter.IterMut aspis_core.field.QM31 → core.slice.iter.IterMut aspis_core.field.QM31),
      it.i + k = it.slice.val.length →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3 it bk rs = ok out := by
    intro rs k
    induction k with
    | zero =>
      intro it bk hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3
      have hlt : ¬ (it.i < it.slice.val.length) := by omega
      have hnext : ∃ nbk, core.slice.iter.IteratorIterMut.next it = ok (none, it, nbk) := by
        unfold core.slice.iter.IteratorIterMut.next
        exact ⟨_, by simp [hlt]; rfl⟩
      obtain ⟨nbk, hnext_eq⟩ := hnext
      refine ⟨(it, fun im => bk (nbk im none)), Pin3Fold.loop_done_step _ _ (it, fun im => bk (nbk im none)) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body
      simp [hnext_eq, bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it bk hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3
      have hlt : it.i < it.slice.val.length := by omega
      have hnext : ∃ res it1 nbk,
          core.slice.iter.IteratorIterMut.next it = ok (some res, it1, nbk) ∧
          it1.i = it.i + 1 ∧ it1.slice = it.slice := by
        unfold core.slice.iter.IteratorIterMut.next
        exact ⟨it.slice.val[it.i]'hlt, { it with i := it.i + 1 }, _, by simp [hlt]; rfl, rfl, rfl⟩
      obtain ⟨res, it1, nbk, hnext_eq, hit1_i, hit1_sl⟩ := hnext
      obtain ⟨res1, hres1⟩ := qm31_mul_total rs res
      obtain ⟨out, hout⟩ := ih it1 (fun im => bk (nbk im (some res1))) (by rw [hit1_i, hit1_sl]; omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, fun im => bk (nbk im (some res1))) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body
      simp [hnext_eq, hres1, bind_tc_eq, bind_ok]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes
  obtain ⟨vs, hvs, _⟩ := hmap
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (Array.make 3#usize [0#usize, 2#usize, 4#usize]) selectors
    (fun off => do
      let i ← lift (Std.Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK)
      let i1 ← lift (Std.Usize.wrapping_add i off)
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors i1)
    (fun off => by
      simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
        aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,
        lift, bind_tc_eq, bind_ok])
    (fun i => by
      have hoff : (Array.make 3#usize [0#usize, 2#usize, 4#usize])[i.val]!.val ≤ 4 := by
        fin_cases i <;> decide
      set b16 : Usize := Std.Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
      have hb16 : b16.val = 1008 := by
        have h := usize_mul_val_s 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
          (by unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide)
        change b16.val = 16 * aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val at h
        have hv : aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val = 63 := by
          unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide
        omega
      set r : Usize := Std.Usize.wrapping_add b16 (Array.make 3#usize [0#usize, 2#usize, 4#usize])[i.val]!
      have hr : r.val = 1008 + (Array.make 3#usize [0#usize, 2#usize, 4#usize])[i.val]!.val := by
        have h := usize_add_val_s b16 ((Array.make 3#usize [0#usize, 2#usize, 4#usize])[i.val]!) (by omega)
        change r.val = b16.val + _ at h; omega
      obtain ⟨q, hq⟩ := selectors_row_total selectors r (by omega)
      exact ⟨q, by simp only [lift, bind_tc_eq, bind_ok]; exact hq⟩)
  obtain ⟨q, hq⟩ := array_index_total' vs 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_add_total aspis_core.field.QM31.ZERO q
  obtain ⟨q2, hq2⟩ := array_index_total' vs 1#usize (by decide)
  obtain ⟨q3, hq3⟩ := qm31_add_total q1 q2
  obtain ⟨q4, hq4⟩ := array_index_total' vs 2#usize (by decide)
  obtain ⟨rs, hrs⟩ := qm31_add_total q3 q4
  obtain ⟨⟨op1, rng1⟩, h0⟩ := hloop0 openings 10 0#usize (Array.repeat 33#usize aspis_core.field.QM31.ZERO) (by decide)
  obtain ⟨⟨op2, rng2⟩, h1⟩ := hloop1 op1 10 0#usize rng1 (by decide)
  obtain ⟨⟨op3, rng3⟩, h2⟩ := hloop2 op2 10 0#usize rng2 (by decide)
  obtain ⟨q5, hq5⟩ := reconstruct_10_total op3.z
  obtain ⟨q6, hq6⟩ := reconstruct_10_total op3.succ_z
  obtain ⟨q7, hq7⟩ := qm31_mul_m31_total q6 (Std.U32.wrapping_shl 1#u32 10#u32)
  obtain ⟨q8, hq8⟩ := qm31_add_total q5 q7
  obtain ⟨q9, hq9⟩ := reconstruct_10_total op3.xor12_z
  obtain ⟨q10, hq10⟩ := qm31_mul_m31_total q9 (Std.U32.wrapping_shl 1#u32 20#u32)
  obtain ⟨rec_, hrec⟩ := qm31_add_total q8 q10
  obtain ⟨q11, hq11⟩ := array_index_total' op3.z 10#usize (by decide)
  obtain ⟨q12, hq12⟩ := qm31_sub_total q11 rec_
  obtain ⟨rng4, hrng4⟩ := array_update_total' rng3 30#usize q12 (by decide)
  obtain ⟨q13, hq13⟩ := array_index_total' op3.succ_z 10#usize (by decide)
  obtain ⟨rng5, hrng5⟩ := array_update_total' rng4 31#usize q13 (by decide)
  obtain ⟨q14, hq14⟩ := array_index_total' op3.xor12_z 10#usize (by decide)
  obtain ⟨rng6, hrng6⟩ := array_update_total' rng5 32#usize q14 (by decide)
  have hitmut : ∃ it ibk,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter rng6 = ok (it, ibk) ∧
      it.i = 0 ∧ it.slice.val.length = 33 := by
    unfold MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    exact ⟨_, _, rfl, rfl, by simp [Array.to_slice, rng6.property]⟩
  obtain ⟨it, ibk, hitmut_eq, hiti, hitlen⟩ := hitmut
  obtain ⟨⟨im, bk⟩, h3⟩ := hloop3 rs 33 it (fun im1 => im1) (by omega)
  obtain ⟨pk1, hpk1⟩ := add_preweighted_total packed 49#usize (ibk (bk im)) (by decide) (by decide)
  set c2 : Usize := Std.Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
  have hc2 : c2.val = 1008 := by
    have h := usize_mul_val_s 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
      (by unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide)
    change c2.val = 16 * aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val at h
    have hv : aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val = 63 := by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide
    omega
  set c3 : Usize := Std.Usize.wrapping_add c2 6#usize
  have hc3 : c3.val = 1014 := by
    have h := usize_add_val_s c2 6#usize (by change c2.val + 6 < 2 ^ 32; omega); change c3.val = c2.val + 6 at h; omega
  obtain ⟨cs, hcs⟩ := selectors_row_total selectors c3 (by omega)
  obtain ⟨part, hpart⟩ := partial_range_total op3
  obtain ⟨part1, hpart1, _⟩ := hmap
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
    part cs (fun x => aspis_core.field.QM31.mul cs x)
    (fun x => by simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31,
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31.call_mut])
    (fun _ => qm31_mul_total cs _)
  obtain ⟨pk2, hpk2⟩ := add_preweighted_total pk1 49#usize part1 (by decide) (by decide)
  obtain ⟨q15, hq15⟩ := array_index_total' op3.z 0#usize (by decide)
  obtain ⟨q16, hq16⟩ := array_index_total' op3.z 1#usize (by decide)
  obtain ⟨q17, hq17⟩ := qm31_sub_total q15 q16
  obtain ⟨q18, hq18⟩ := array_index_total' op3.z 2#usize (by decide)
  obtain ⟨q19, hq19⟩ := qm31_sub_total q17 q18
  obtain ⟨q20, hq20⟩ := qm31_mul_total cs q19
  obtain ⟨q21, hq21⟩ := array_index_total' op3.succ_z 0#usize (by decide)
  obtain ⟨q22, hq22⟩ := array_index_total' op3.succ_z 1#usize (by decide)
  obtain ⟨q23, hq23⟩ := qm31_sub_total q21 q22
  obtain ⟨q24, hq24⟩ := sem_lift_m31_total fee_amount
  obtain ⟨q25, hq25⟩ := qm31_sub_total q23 q24
  obtain ⟨q26, hq26⟩ := qm31_mul_total cs q25
  obtain ⟨out, hout⟩ := add_preweighted_total pk2 82#usize (Array.make 2#usize [q20, q26]) (by decide) (by decide)
  exact ⟨out, by simp [hvs, hq, hq1, hq2, hq3, hq4, hrs, h0, h1, h2, hq5, hq6, hq7, hq8, hq9, hq10,
    hrec, hq11, hq12, hrng4, hq13, hrng5, hq14, hrng6, hitmut_eq, h3, hpk1, hcs, hpart, hpart1, hpk2,
    hq15, hq16, hq17, hq18, hq19, hq20, hq21, hq22, hq23, hq24, hq25, hq26, hout,
    lift, bind_tc_eq, bind_ok, c2, c3]⟩

theorem occupancy_lanes_literal_total
    (inp outp : aspis_core.field.QM31) (exp : aspis_core.field.M31)
    (opened : Array aspis_core.field.QM31 16#usize) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal
      inp outp exp opened = ok out := by
  have hloop : ∀ (om both : aspis_core.field.QM31) (k : Nat) (it : core.ops.range.Range Usize)
      (occ : Array aspis_core.field.QM31 12#usize),
      it.«end».val = 8 → it.start.val + k = 8 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
        it opened om occ both = ok out := by
    intro om both k
    induction k with
    | zero =>
      intro it occ hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
      refine ⟨occ, Pin3Fold.loop_done_step _ _ occ ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it occ hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      set i0 : Usize := Std.Usize.wrapping_add 2#usize it.start
      have hi0 : i0.val = 2 + it.start.val := usize_add_val_s 2#usize it.start (by change 2 + it.start.val < 2 ^ 32; omega)
      set i1 : Usize := Std.Usize.wrapping_add 3#usize it.start
      have hi1 : i1.val = 3 + it.start.val := usize_add_val_s 3#usize it.start (by change 3 + it.start.val < 2 ^ 32; omega)
      obtain ⟨q, hq⟩ := array_index_total' opened i0 (by change i0.val < 16; omega)
      obtain ⟨q1, hq1⟩ := qm31_mul_total om q
      obtain ⟨q2, hq2⟩ := qm31_mul_total both q1
      obtain ⟨occ1, hocc1⟩ := array_update_total' occ i1 q2 (by change i1.val < 12; omega)
      obtain ⟨out, hout⟩ := ih it1 occ1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, occ1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body
      simp [hnext, hq, hq1, hq2, hocc1, lift, bind_tc_eq, bind_ok, i0, i1]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal
  obtain ⟨occ, hocc⟩ := array_index_total' opened 0#usize (by decide)
  obtain ⟨inv, hinv⟩ := array_index_total' opened 1#usize (by decide)
  obtain ⟨om, hom⟩ := qm31_sub_total aspis_core.field.QM31.ONE occ
  obtain ⟨both, hboth⟩ := qm31_add_total inp outp
  obtain ⟨q, hq⟩ := qm31_sub_total occ aspis_core.field.QM31.ONE
  obtain ⟨q1, hq1⟩ := qm31_mul_total occ q
  obtain ⟨q2, hq2⟩ := qm31_mul_total both q1
  obtain ⟨o1, ho1⟩ := array_update_total' (Array.repeat 12#usize aspis_core.field.QM31.ZERO) 0#usize q2 (by decide)
  obtain ⟨q3, hq3⟩ := array_index_total' opened 9#usize (by decide)
  obtain ⟨q4, hq4⟩ := qm31_mul_total q3 inv
  obtain ⟨q5, hq5⟩ := qm31_sub_total q4 occ
  obtain ⟨q6, hq6⟩ := qm31_mul_total both q5
  obtain ⟨o2, ho2⟩ := array_update_total' o1 1#usize q6 (by decide)
  obtain ⟨q7, hq7⟩ := qm31_mul_total om inv
  obtain ⟨q8, hq8⟩ := qm31_mul_total both q7
  obtain ⟨a, ha⟩ := array_update_total' o2 2#usize q8 (by decide)
  obtain ⟨o3, ho3⟩ := hloop om both 8 { start := 0#usize, «end» := aspis_statement.poseidon2.DIGEST_ELEMS } a
    (by unfold aspis_statement.poseidon2.DIGEST_ELEMS; decide) (by decide)
  obtain ⟨q9, hq9⟩ := array_index_total' opened 10#usize (by decide)
  obtain ⟨q10, hq10⟩ := qm31_mul_total q9 om
  obtain ⟨q11, hq11⟩ := qm31_mul_total inp q10
  obtain ⟨q12, hq12⟩ := sem_lift_m31_total exp
  obtain ⟨q13, hq13⟩ := qm31_sub_total occ q12
  obtain ⟨q14, hq14⟩ := qm31_mul_total outp q13
  obtain ⟨q15, hq15⟩ := qm31_add_total q11 q14
  obtain ⟨out, hout⟩ := array_update_total' o3 11#usize q15 (by decide)
  exact ⟨out, by simp only [hocc, hinv, hom, hboth, hq, hq1, hq2, ho1, hq3, hq4, hq5, hq6, ho2,
    hq7, hq8, ha, ho3, hq9, hq10, hq11, hq12, hq13, hq14, hq15, hout, bind_tc_eq, bind_ok]⟩

theorem add_occupancy_lanes_total
    (packed : Array aspis_core.field.QM31 24#usize)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes
      packed pub openings selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes
  have hi0 : aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW = ok 1017#usize := by
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW
    have hp := usize_two_pow_ge_s
    have hmul : 63#usize * 16#usize = ok 1008#usize := by
      simp [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, UScalar.max, UScalarTy.Usize_numBits_eq]
      split_ifs with h
      · apply congrArg ok; apply UScalar.eq_of_val_eq; simp
      · exfalso; simp only [Mul.mul] at h; have h1 : Nat.mul 63 16 = 1008 := rfl; rw [h1] at h; omega
    have hadd : 1008#usize + 9#usize = ok 1017#usize := by
      simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.max, UScalarTy.Usize_numBits_eq]
      split_ifs with h
      · apply congrArg ok; apply UScalar.eq_of_val_eq; simp
      · exfalso; simp only [Add.add] at h; have h1 : Nat.add 1008 9 = 1017 := rfl; rw [h1] at h; omega
    simp only [hmul, hadd, bind_tc_eq, bind_ok]
  have hi1 : aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW = ok 1018#usize := by
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW
    have hp := usize_two_pow_ge_s
    have hmul : 63#usize * 16#usize = ok 1008#usize := by
      simp [HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, UScalar.max, UScalarTy.Usize_numBits_eq]
      split_ifs with h
      · apply congrArg ok; apply UScalar.eq_of_val_eq; simp
      · exfalso; simp only [Mul.mul] at h; have h1 : Nat.mul 63 16 = 1008 := rfl; rw [h1] at h; omega
    have hadd : 1008#usize + 10#usize = ok 1018#usize := by
      simp [HAdd.hAdd, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, UScalar.max, UScalarTy.Usize_numBits_eq]
      split_ifs with h
      · apply congrArg ok; apply UScalar.eq_of_val_eq; simp
      · exfalso; simp only [Add.add] at h; have h1 : Nat.add 1008 10 = 1018 := rfl; rw [h1] at h; omega
    simp only [hmul, hadd, bind_tc_eq, bind_ok]
  obtain ⟨inp, hinp⟩ := selectors_row_total selectors 1017#usize (by decide)
  obtain ⟨outp, houtp⟩ := selectors_row_total selectors 1018#usize (by decide)
  have hexp : ∃ e, aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output pub.variant = ok e := by
    unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output
    cases pub.variant <;> exact ⟨_, rfl⟩
  obtain ⟨exp, hexp_eq⟩ := hexp
  obtain ⟨occ, hocc⟩ := occupancy_lanes_literal_total inp outp exp openings.z
  obtain ⟨out, hout⟩ := add_preweighted_total packed 0#usize occ (by decide) (by decide)
  exact ⟨out, by simp only [hi0, hinp, hi1, houtp, hexp_eq, hocc, hout, bind_tc_eq, bind_ok]⟩

theorem public_digest_lanes_total (hmap : StdArrayMapTotal)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes
      pub openings selectors = ok out := by
  have hloop : ∀ (k : Nat) (it : core.ops.range.Range Usize)
      (digs : Array aspis_core.field.QM31 8#usize)
      (src : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1) (sh : U32),
      it.«end».val = 20 → it.start.val + k = 20 →
      ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
        it openings.z selectors digs src sh = ok out := by
    intro k
    induction k with
    | zero =>
      intro it digs src sh hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
      refine ⟨(digs, src), Pin3Fold.loop_done_step _ _ (digs, src) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body
      rw [range_next_done_s it (by omega)]
      simp [bind_tc_eq, bind_ok]
    | succ k ih =>
      intro it digs src sh hend hsum
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
      obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt_s it (by omega) (by omega)
      set blk : Usize := Std.Usize.wrapping_add 34#usize it.start
      have hblk : blk.val = 34 + it.start.val := usize_add_val_s 34#usize it.start (by change 34 + it.start.val < 2 ^ 32; omega)
      set r0 : Usize := Std.Usize.wrapping_mul blk 16#usize
      have hr0 : r0.val = blk.val * 16 := usize_mul_val_s blk 16#usize (by change blk.val * 16 < 2 ^ 32; omega)
      have hstep : ∃ digs1,
          (if (Std.U64.wrapping_shr src.next_pair_index sh &&& 1#u64) = 0#u64 then
            do let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors r0
               let a1 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root it.start
               aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding digs q openings.z
                 aspis_statement.poseidon2.RATE a1 true
          else
            do let q ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors (Std.Usize.wrapping_add r0 12#usize)
               let a1 ← Array.index_usize src.frontier it.start
               aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding digs q openings.z
                 0#usize a1 false) = ok digs1 := by
        by_cases h0 : (Std.U64.wrapping_shr src.next_pair_index sh &&& 1#u64) = 0#u64
        · obtain ⟨q, hq⟩ := selectors_row_total selectors r0 (by omega)
          obtain ⟨a1, ha1⟩ := empty_root_total hmap it.start (by omega)
          obtain ⟨d1, hd1⟩ := add_digest_binding_total digs q openings.z aspis_statement.poseidon2.RATE
            (by unfold aspis_statement.poseidon2.RATE; decide) a1 true
          exact ⟨d1, by simp [h0, hq, ha1, hd1, bind_tc_eq, bind_ok]⟩
        · set r1 : Usize := Std.Usize.wrapping_add r0 12#usize
          have hr1 : r1.val = r0.val + 12 := usize_add_val_s r0 12#usize (by change r0.val + 12 < 2 ^ 32; omega)
          obtain ⟨q, hq⟩ := selectors_row_total selectors r1 (by omega)
          obtain ⟨a1, ha1⟩ := array_index_total' src.frontier it.start (by change it.start.val < 20; omega)
          obtain ⟨d1, hd1⟩ := add_digest_binding_total digs q openings.z 0#usize (by decide) a1 false
          exact ⟨d1, by simp [h0, hq, ha1, hd1, bind_tc_eq, bind_ok, r1]⟩
      obtain ⟨digs1, hdigs1⟩ := hstep
      set sh1 : U32 := Std.U32.wrapping_add sh 1#u32
      obtain ⟨out, hout⟩ := ih it1 digs1 src sh1 (by rw [hend1]; exact hend) (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, digs1, sh1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body
      simp [hnext, hdigs1, lift, bind_tc_eq, bind_ok, blk, r0, sh1]
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes
  have hrow_const : ∀ (a b : Usize), a.val * 16 + b.val < 1024 →
      ∃ q, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul a 16#usize) b) = ok q := by
    intro a b hlt
    have hm : (Std.Usize.wrapping_mul a 16#usize).val = a.val * 16 :=
      usize_mul_val_s a 16#usize (by change a.val * 16 < 2 ^ 32; omega)
    have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul a 16#usize) b).val = a.val * 16 + b.val := by
      have := usize_add_val_s (Std.Usize.wrapping_mul a 16#usize) b (by omega); omega
    exact selectors_row_total selectors _ (by omega)
  obtain ⟨q, hq⟩ := hrow_const 56#usize 11#usize (by decide)
  obtain ⟨d1, hd1⟩ := add_digest_binding_total (Array.repeat 8#usize aspis_core.field.QM31.ZERO) q openings.z 0#usize (by decide) pub.anchor false
  obtain ⟨q1, hq1⟩ := hrow_const 26#usize 11#usize (by decide)
  obtain ⟨d2, hd2⟩ := add_digest_binding_total d1 q1 openings.z 0#usize (by decide) pub.nullifier false
  have htail : ∀ d3, ∃ out,
      (do
        let q2 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
          ((Std.Usize.wrapping_mul 32#usize 16#usize).wrapping_add 11#usize)
        let digests4 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding d3 q2 openings.z 0#usize pub.change false
        let (digests5, source) ← aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
          { start := 0#usize, «end» := 20#usize } openings.z selectors digests4 pub.transition.live_snapshot 0#u32
        let q3 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
          ((Std.Usize.wrapping_mul 53#usize 16#usize).wrapping_add 11#usize)
        let digests6 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding digests5 q3 openings.z 0#usize pub.transition.candidate_afterstate.next_root false
        let carry ← aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry source.next_pair_index
        if carry.val < 20 then
          do
            let q4 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
              (((Std.Usize.wrapping_add 33#usize carry).wrapping_mul 16#usize).wrapping_add 11#usize)
            let a ← pub.transition.candidate_afterstate.next_frontier.index_usize carry
            aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding digests6 q4 openings.z 0#usize a false
        else ok digests6) = ok out := by
    intro d3
    obtain ⟨q2, hq2⟩ := hrow_const 32#usize 11#usize (by decide)
    obtain ⟨d4, hd4⟩ := add_digest_binding_total d3 q2 openings.z 0#usize (by decide) pub.change false
    obtain ⟨⟨d5, src⟩, hd5⟩ := hloop 20 { start := 0#usize, «end» := 20#usize } d4 pub.transition.live_snapshot 0#u32 (by decide) (by decide)
    obtain ⟨q3, hq3⟩ := hrow_const 53#usize 11#usize (by decide)
    obtain ⟨d6, hd6⟩ := add_digest_binding_total d5 q3 openings.z 0#usize (by decide) pub.transition.candidate_afterstate.next_root false
    obtain ⟨carry, hcarry, _⟩ := bounded_append_carry_total src.next_pair_index
    by_cases hlt : carry.val < 20
    · set b8 : Usize := Std.Usize.wrapping_add 33#usize carry
      have hb8 : b8.val = 33 + carry.val := usize_add_val_s 33#usize carry (by change 33 + carry.val < 2 ^ 32; omega)
      obtain ⟨q4, hq4⟩ := hrow_const b8 11#usize (by change b8.val * 16 + 11 < 1024; omega)
      obtain ⟨a, ha⟩ := array_index_total' pub.transition.candidate_afterstate.next_frontier carry (by change carry.val < 20; omega)
      obtain ⟨out, hout⟩ := add_digest_binding_total d6 q4 openings.z 0#usize (by decide) a false
      exact ⟨out, by simp [hq2, hd4, hd5, hq3, hd6, hcarry, hlt, hq4, ha, hout, bind_tc_eq, bind_ok, b8]⟩
    · exact ⟨d6, by simp [hq2, hd4, hd5, hq3, hd6, hcarry, hlt, bind_tc_eq, bind_ok]⟩
  cases hrec : pub.recipient with
  | none =>
    obtain ⟨out, hout⟩ := htail d2
    exact ⟨out, by simp [hq, hd1, hq1, hd2, hrec, lift, bind_tc_eq, bind_ok]; exact hout⟩
  | some rec_ =>
    obtain ⟨qr, hqr⟩ := hrow_const 29#usize 11#usize (by decide)
    obtain ⟨d3, hd3⟩ := add_digest_binding_total d2 qr openings.z 0#usize (by decide) rec_ false
    obtain ⟨out, hout⟩ := htail d3
    exact ⟨out, by simp [hq, hd1, hq1, hd2, hrec, hqr, hd3, lift, bind_tc_eq, bind_ok]; exact hout⟩

theorem scalar_lanes_total
    (variant : aspis_statement.pool_v1.pair_forest_semantic_terminal.CompiledVariant)
    (wp : Bool) (ia os ptt wt : aspis_core.field.QM31) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes
      variant wp ia os ptt wt = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes
  cases variant
  · obtain ⟨os1, hos1⟩ := qm31_add_total os ptt
    exact ⟨_, by simp [hos1, bind_tc_eq, bind_ok]; rfl⟩
  · cases wp
    · exact ⟨_, rfl⟩
    · obtain ⟨os1, hos1⟩ := qm31_add_total os wt
      exact ⟨_, by simp [hos1, bind_tc_eq, bind_ok]; rfl⟩

theorem semantic_packed_total (hmap : StdArrayMapTotal) (hclone : StdRangeCloneUsizeTotal)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed
      pub openings selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed
  obtain ⟨pk1, hpk1⟩ := add_schedule_lanes_total hclone (Array.repeat 24#usize aspis_core.field.QM31.ZERO) pub openings selectors
  obtain ⟨pk2, hpk2⟩ := add_path_lanes_total hclone pk1 openings selectors
  obtain ⟨pk3, hpk3⟩ := add_value_lanes_total hmap pub.fee_amount pk2 openings selectors
  obtain ⟨pk4, hpk4⟩ := add_occupancy_lanes_total pk3 pub openings selectors
  obtain ⟨digs, hdigs⟩ := public_digest_lanes_total hmap pub openings selectors
  obtain ⟨pk5, hpk5⟩ := add_preweighted_total pk4 84#usize digs (by decide) (by decide)
  obtain ⟨q, hq⟩ := array_index_total' openings.z 1#usize (by decide)
  obtain ⟨q1, hq1⟩ := sem_lift_m31_total pub.asset_id
  obtain ⟨ad, had⟩ := qm31_sub_total q q1
  have hrow_c : ∀ (a b : Usize), a.val * 16 + b.val < 1024 →
      ∃ r, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul a 16#usize) b) = ok r := by
    intro a b hlt
    have hm : (Std.Usize.wrapping_mul a 16#usize).val = a.val * 16 :=
      usize_mul_val_s a 16#usize (by change a.val * 16 < 2 ^ 32; omega)
    have ha : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul a 16#usize) b).val = a.val * 16 + b.val := by
      have := usize_add_val_s (Std.Usize.wrapping_mul a 16#usize) b (by omega); omega
    exact selectors_row_total selectors _ (by omega)
  obtain ⟨q2, hq2⟩ := hrow_c 2#usize 12#usize (by decide)
  obtain ⟨ia, hia⟩ := qm31_mul_total q2 ad
  obtain ⟨q3, hq3⟩ := hrow_c 31#usize 12#usize (by decide)
  obtain ⟨os, hos⟩ := qm31_mul_total q3 ad
  obtain ⟨q4, hq4⟩ := hrow_c 28#usize 12#usize (by decide)
  obtain ⟨ptt, hptt⟩ := qm31_mul_total q4 ad
  set i6 : Usize := Std.Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
  have hi6 : i6.val = 1008 := by
    have h := usize_mul_val_s 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK
      (by unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide)
    change i6.val = 16 * aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val at h
    have hv : aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK.val = 63 := by
      unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK; decide
    omega
  set i7 : Usize := Std.Usize.wrapping_add i6 2#usize
  have hi7 : i7.val = 1010 := by
    have h := usize_add_val_s i6 2#usize (by change i6.val + 2 < 2 ^ 32; omega); change i7.val = i6.val + 2 at h; omega
  obtain ⟨q5, hq5⟩ := selectors_row_total selectors i7 (by omega)
  obtain ⟨q6, hq6⟩ := array_index_total' openings.z 10#usize (by decide)
  obtain ⟨q7, hq7⟩ := sem_lift_m31_total (core.option.Option.unwrap_or pub.withdrawal_amount 0#u32)
  obtain ⟨q8, hq8⟩ := qm31_sub_total q6 q7
  obtain ⟨wt, hwt⟩ := qm31_mul_total q5 q8
  obtain ⟨sc, hsc⟩ := scalar_lanes_total pub.variant pub.withdrawal_amount.isSome ia os ptt wt
  obtain ⟨out, hout⟩ := add_preweighted_total pk5 92#usize sc (by decide) (by decide)
  exact ⟨out, by simp [hpk1, hpk2, hpk3, hpk4, hdigs, hpk5, hq, hq1, had, hq2, hia, hq3, hos,
    hq4, hptt, hq5, hq6, hq7, hq8, hwt, hsc, hout, lift, bind_tc_eq, bind_ok, i6, i7]⟩

#print axioms bounded_append_carry_total
#print axioms add_preweighted_total
#print axioms sum_high_total
#print axioms semantic_packed_total

end Pin3Con
