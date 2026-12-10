import Pin3ConFieldTotal
import CompilerRowInactive26a

set_option maxRecDepth 16384

noncomputable section

namespace Pin3Con

open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Small Usize / Range / Array helpers -/

private theorem usize_two_pow_ge : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by omega) System.Platform.le_numBits

private theorem usize_wrapping_sub_one_val (v : Usize) (hpos : 0 < v.val) :
    (Std.Usize.wrapping_sub v 1#usize).val = v.val - 1 := by
  rw [Usize.wrapping_sub_val_eq]
  have h1 : (1#usize).val = 1 := rfl
  have hlt : v.val < 2 ^ System.Platform.numBits := v.bv.isLt
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq]
  rw [h1]
  have heq : v.val + (2 ^ System.Platform.numBits - 1) = (v.val - 1) + 2 ^ System.Platform.numBits := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_add_one_val (v : Usize) (h : v.val + 1 < 2 ^ 32) :
    (Std.Usize.wrapping_add v 1#usize).val = v.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have h1 : (1#usize).val = 1 := rfl
  have h2 := usize_two_pow_ge
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_mul_two_left_val (v : Usize) (h : 2 * v.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul 2#usize v).val = 2 * v.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h2 : (2#usize).val = 2 := rfl
  have hp := usize_two_pow_ge
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [h2, Nat.mod_eq_of_lt (by omega)]

private theorem usize_wrapping_mul_two_right_val (v : Usize) (h : 2 * v.val < 2 ^ 32) :
    (Std.Usize.wrapping_mul v 2#usize).val = 2 * v.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h2 : (2#usize).val = 2 := rfl
  have hp := usize_two_pow_ge
  simp only [UScalar.size_def, UScalarTy.numBits, UScalarTy.Usize_numBits_eq] at *
  rw [h2, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem fromUsizeU8_val (x : U8) :
    (core.convert.num.FromUsizeU8.from x).val = x.val := by
  have hp := usize_two_pow_ge
  have hx : x.val < 2 ^ 8 := x.bv.isLt
  simp only [core.convert.num.FromUsizeU8.from, UScalar.val, BitVec.toNat_setWidth,
    UScalarTy.Usize_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem fromUsizeU16_val (x : U16) :
    (core.convert.num.FromUsizeU16.from x).val = x.val := by
  have hp := usize_two_pow_ge
  have hx : x.val < 2 ^ 16 := x.bv.isLt
  simp only [core.convert.num.FromUsizeU16.from, UScalar.val, BitVec.toNat_setWidth,
    UScalarTy.Usize_numBits_eq]
  exact Nat.mod_eq_of_lt (by omega)

private theorem array_index_mem {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) (h : Array.index_usize a i = ok x) : x ∈ a.val := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  have h1 : Array.index_usize a i = ok (a.val[i.val]'hl) := by
    simp [Array.index_usize, List.getElem?_eq_getElem hl]
  have hx := Result.ok_injective (h.symm.trans h1)
  rw [hx]; exact List.getElem_mem _

private theorem array_index_eq_getElem! {α : Type} [Inhabited α] {n : Usize} (a : Array α n)
    (i : Usize) (x : α) (hi : i.val < n.val) (h : Array.index_usize a i = ok x) :
    a.val[i.val]! = x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  have h1 : Array.index_usize a i = ok (a.val[i.val]'hl) := by
    simp [Array.index_usize, List.getElem?_eq_getElem hl]
  have hx := Result.ok_injective (h.symm.trans h1)
  simp [getElem!_def, List.getElem?_eq_getElem hl, hx]

theorem range_next_lt (it : core.ops.range.Range Usize)
    (hlt : it.start.val < it.«end».val) (hsmall : it.start.val < 2 ^ 31) :
    ∃ it1 : core.ops.range.Range Usize,
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, it1) ∧
      it1.start.val = it.start.val + 1 ∧ it1.«end» = it.«end» := by
  have hmax : it.start.val < UScalar.max .Usize := by
    simp only [UScalar.max, UScalarTy.Usize_numBits_eq]
    have hp := usize_two_pow_ge
    omega
  have hlt_size : it.start.val + 1 < 2 ^ System.Platform.numBits := by
    have hp := usize_two_pow_ge; omega
  refine ⟨{ start := UScalar.ofNatCore (it.start.val + 1) hlt_size, «end» := it.«end» }, ?_, ?_, rfl⟩
  · simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
      core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
      core.cmp.impls.PartialOrdUsize.lt, hmax, hlt]
  · simp

theorem range_next_done (it : core.ops.range.Range Usize)
    (hge : ¬ (it.start.val < it.«end».val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, hge]

/-! ## Part 1: `state_only_selected_mask_value` totality -/

theorem cm31_mul_i_total (v : aspis_core.field.CM31) :
    ∃ c, aspis_core.state_only_hiding.cm31_mul_i v = ok c := by
  unfold aspis_core.state_only_hiding.cm31_mul_i
  obtain ⟨m, hm⟩ := m31_neg_total v.b
  obtain ⟨c, hc⟩ := cm31_new_total m v.a
  exact ⟨c, by simp only [hm, hc, bind_tc_eq, bind_ok]⟩

theorem cm31_mul_r_total (v : aspis_core.field.CM31) :
    ∃ c, aspis_core.state_only_hiding.cm31_mul_r v = ok c := by
  unfold aspis_core.state_only_hiding.cm31_mul_r
  obtain ⟨m, hm⟩ := m31_double_total v.a
  obtain ⟨m1, hm1⟩ := m31_sub_total m v.b
  obtain ⟨m2, hm2⟩ := m31_double_total v.b
  obtain ⟨m3, hm3⟩ := m31_add_total v.a m2
  obtain ⟨c, hc⟩ := cm31_new_total m1 m3
  exact ⟨c, by simp only [hm, hm1, hm2, hm3, hc, bind_tc_eq, bind_ok]⟩

theorem mul_tower_basis_total (v : aspis_core.field.QM31) (coord : Usize) (h : coord.val < 4) :
    ∃ q, aspis_core.state_only_hiding.mul_tower_basis v coord = ok q := by
  unfold aspis_core.state_only_hiding.mul_tower_basis
  match hval : coord.val with
  | 0 => exact ⟨_, rfl⟩
  | 1 =>
    obtain ⟨c, hc⟩ := cm31_mul_i_total v.c0
    obtain ⟨c1, hc1⟩ := cm31_mul_i_total v.c1
    exact ⟨_, by simp only [hc, hc1, bind_tc_eq, bind_ok]; rfl⟩
  | 2 =>
    obtain ⟨c, hc⟩ := cm31_mul_r_total v.c1
    exact ⟨_, by simp only [hc, bind_tc_eq, bind_ok]; rfl⟩
  | 3 =>
    obtain ⟨c, hc⟩ := cm31_mul_r_total v.c1
    obtain ⟨c1, hc1⟩ := cm31_mul_i_total c
    obtain ⟨c2, hc2⟩ := cm31_mul_i_total v.c0
    exact ⟨_, by simp only [hc, hc1, hc2, bind_tc_eq, bind_ok]; rfl⟩
  | n + 4 => omega

theorem selected_mask_linears_loop_total (point : Array aspis_core.field.QM31 10#usize) :
    ∀ (k : Nat) (v : Usize) (suf wt : aspis_core.field.QM31),
      v.val = k → k ≤ 10 →
      ∃ out, aspis_core.state_only_hiding.selected_mask_linears_loop point suf wt v = ok out := by
  intro k
  induction k with
  | zero =>
    intro v suf wt hv _
    unfold aspis_core.state_only_hiding.selected_mask_linears_loop
    have hgt : ¬ (v > 0#usize) := by change ¬ (v.val > 0); omega
    refine ⟨(suf, wt), Pin3Fold.loop_done_step _ _ (suf, wt) ?_⟩
    dsimp only
    unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body
    simp only [hgt, ↓reduceIte]
  | succ k ih =>
    intro v suf wt hv hle
    unfold aspis_core.state_only_hiding.selected_mask_linears_loop
    have hgt : v > 0#usize := by change v.val > 0; omega
    set v1 : Usize := Std.Usize.wrapping_sub v 1#usize
    have hv1 : v1.val = k := by
      have h := usize_wrapping_sub_one_val v (by omega); change v1.val = v.val - 1 at h; omega
    obtain ⟨q, hq⟩ := array_index_total' point v1 (by change v1.val < 10; omega)
    obtain ⟨suf1, hsuf1⟩ := qm31_add_total suf q
    by_cases hnz : v1 != 0#usize
    · obtain ⟨wt1, hwt1⟩ := qm31_add_total wt suf1
      obtain ⟨out, hout⟩ := ih v1 suf1 wt1 hv1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (suf1, wt1, v1) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body
      simp only [hgt, ↓reduceIte, lift, bind_tc_eq, bind_ok]
      change (do let q ← point.index_usize v1; let suf1 ← suf.add q; if (v1 != 0#usize) = true then do let wt1 ← wt.add suf1; ok (ControlFlow.cont (suf1, wt1, v1)) else ok (ControlFlow.cont (suf1, wt, v1))) = _
      simp only [hq, hsuf1, hnz, ↓reduceIte, hwt1, bind_tc_eq, bind_ok]
    · obtain ⟨out, hout⟩ := ih v1 suf1 wt hv1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (suf1, wt, v1) _ ?_ hout⟩
      dsimp only
      unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body
      simp only [hgt, ↓reduceIte, lift, bind_tc_eq, bind_ok]
      change (do let q ← point.index_usize v1; let suf1 ← suf.add q; if (v1 != 0#usize) = true then do let wt1 ← wt.add suf1; ok (ControlFlow.cont (suf1, wt1, v1)) else ok (ControlFlow.cont (suf1, wt, v1))) = _
      simp only [hq, hsuf1, hnz, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]

theorem selected_mask_linears_total (point : Array aspis_core.field.QM31 10#usize) :
    ∃ out, aspis_core.state_only_hiding.selected_mask_linears point = ok out := by
  unfold aspis_core.state_only_hiding.selected_mask_linears
  obtain ⟨⟨suf, wt⟩, hloop⟩ := selected_mask_linears_loop_total point 10
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS
    aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO
    (by unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS; decide) (by omega)
  obtain ⟨q, hq⟩ := qm31_mul_m31_total suf 3#u32
  obtain ⟨q1, hq1⟩ := qm31_mul_m31_total wt 22#u32
  obtain ⟨q2, hq2⟩ := qm31_add_total q q1
  obtain ⟨q3, hq3⟩ := qm31_mul_m31_total suf 275#u32
  obtain ⟨q4, hq4⟩ := qm31_mul_m31_total wt 150#u32
  obtain ⟨q5, hq5⟩ := qm31_add_total q3 q4
  exact ⟨(q2, q5), by simp [hloop, hq, hq1, hq2, hq3, hq4, hq5, bind_tc_eq, bind_ok]⟩

theorem mask_power_26_total (v : aspis_core.field.QM31) :
    ∃ q, aspis_core.state_only_hiding.mask_power_26 v = ok q := by
  unfold aspis_core.state_only_hiding.mask_power_26
  obtain ⟨x2, hx2⟩ := qm31_square_total v
  obtain ⟨x4, hx4⟩ := qm31_square_total x2
  obtain ⟨x8, hx8⟩ := qm31_square_total x4
  obtain ⟨x16, hx16⟩ := qm31_square_total x8
  obtain ⟨q, hq⟩ := qm31_mul_total x16 x8
  obtain ⟨q1, hq1⟩ := qm31_mul_total q x2
  exact ⟨q1, by simp only [hx2, hx4, hx8, hx16, hq, hq1, bind_tc_eq, bind_ok]⟩

private theorem factor_exponents_lt27 :
    ∀ x ∈ aspis_core.state_only_hiding.FACTOR_EXPONENTS.val, x.val < 27 := by
  have h : aspis_core.state_only_hiding.FACTOR_EXPONENTS.val.all (fun x => decide (x.val < 27)) = true := by
    unfold aspis_core.state_only_hiding.FACTOR_EXPONENTS
    decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem mask_only_factor_exponents_lt27 :
    ∀ x ∈ aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS.val, x.val < 27 := by
  have h : aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS.val.all (fun x => decide (x.val < 27)) = true := by
    unfold aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS
    decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

theorem state_only_selected_mask_value_loop0_total (c1 : Array aspis_core.field.QM31 16#usize) :
    ∀ (k : Nat) (it : core.ops.range.Range Usize) (coeffs : Array aspis_core.field.QM31 27#usize),
      it.«end».val = 16 → it.start.val + k = 16 →
      ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value_loop0 it c1 coeffs = ok out := by
  intro k
  induction k with
  | zero =>
    intro it coeffs hend hsum
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
    refine ⟨coeffs, Pin3Fold.loop_done_step _ _ coeffs ?_⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
    rw [range_next_done it (by omega)]
    simp [bind_tc_eq, bind_ok]
  | succ k ih =>
    intro it coeffs hend hsum
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
    obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt it (by omega) (by omega)
    obtain ⟨q, hq⟩ := array_index_total' c1 it.start (by change it.start.val < 16; omega)
    have hand_lt : (it.start &&& 3#usize).val < 4 := by
      rw [UScalar.val_and]
      have h3 : (3#usize).val = 3 := rfl
      rw [h3]
      have : it.start.val &&& 3 ≤ 3 := Nat.and_le_right
      omega
    obtain ⟨q1, hq1⟩ := mul_tower_basis_total q (it.start &&& 3#usize) hand_lt
    obtain ⟨i1, hi1⟩ := array_index_total' aspis_core.state_only_hiding.FACTOR_EXPONENTS it.start
      (by change it.start.val < 16; omega)
    have hi1_lt : i1.val < 27 :=
      factor_exponents_lt27 i1 (array_index_mem _ _ _ (by change it.start.val < 16; omega) hi1)
    set i2 : Usize := core.convert.num.FromUsizeU8.from i1
    have hi2_lt : i2.val < 27 := by rw [show i2.val = i1.val from fromUsizeU8_val i1]; exact hi1_lt
    obtain ⟨a, ha⟩ := array_update_total' coeffs i2 q1 (by change i2.val < 27; exact hi2_lt)
    obtain ⟨out, hout⟩ := ih it1 a (by rw [hend1]; exact hend) (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, a) _ ?_ hout⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop0.body
    simp [hnext, bind_tc_eq, bind_ok, hq, lift, hq1, hi1, ha, i2]

theorem state_only_selected_mask_value_loop1_total (mc1 : Array aspis_core.field.QM31 10#usize) :
    ∀ (k : Nat) (it : core.ops.range.Range Usize) (coeffs : Array aspis_core.field.QM31 27#usize),
      it.«end».val = 10 → it.start.val + k = 10 →
      ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value_loop1 it mc1 coeffs = ok out := by
  intro k
  induction k with
  | zero =>
    intro it coeffs hend hsum
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
    refine ⟨coeffs, Pin3Fold.loop_done_step _ _ coeffs ?_⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
    rw [range_next_done it (by omega)]
    simp [bind_tc_eq, bind_ok]
  | succ k ih =>
    intro it coeffs hend hsum
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
    obtain ⟨it1, hnext, hst1, hend1⟩ := range_next_lt it (by omega) (by omega)
    obtain ⟨q, hq⟩ := array_index_total' mc1 it.start (by change it.start.val < 10; omega)
    have hand_lt : (it.start &&& 3#usize).val < 4 := by
      rw [UScalar.val_and]
      have h3 : (3#usize).val = 3 := rfl
      rw [h3]
      have : it.start.val &&& 3 ≤ 3 := Nat.and_le_right
      omega
    obtain ⟨q1, hq1⟩ := mul_tower_basis_total q (it.start &&& 3#usize) hand_lt
    obtain ⟨i1, hi1⟩ := array_index_total' aspis_core.state_only_hiding.MASK_ONLY_FACTOR_EXPONENTS it.start
      (by change it.start.val < 10; omega)
    have hi1_lt : i1.val < 27 :=
      mask_only_factor_exponents_lt27 i1 (array_index_mem _ _ _ (by change it.start.val < 10; omega) hi1)
    set i2 : Usize := core.convert.num.FromUsizeU8.from i1
    have hi2_lt : i2.val < 27 := by rw [show i2.val = i1.val from fromUsizeU8_val i1]; exact hi1_lt
    obtain ⟨a, ha⟩ := array_update_total' coeffs i2 q1 (by change i2.val < 27; exact hi2_lt)
    obtain ⟨out, hout⟩ := ih it1 a (by rw [hend1]; exact hend) (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, a) _ ?_ hout⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop1.body
    simp [hnext, bind_tc_eq, bind_ok, hq, lift, hq1, hi1, ha, i2]

theorem state_only_selected_mask_value_loop2_total
    (coeffs : Array aspis_core.field.QM31 27#usize)
    (prep : aspis_core.field.PreparedQm31Multiplier) :
    ∀ (k : Nat) (e : Usize) (sh : aspis_core.field.QM31),
      e.val = k → k ≤ 26 →
      ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value_loop2 coeffs prep sh e = ok out := by
  intro k
  induction k with
  | zero =>
    intro e sh he _
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
    have hgt : ¬ (e > 0#usize) := by change ¬ (e.val > 0); omega
    refine ⟨sh, Pin3Fold.loop_done_step _ _ sh ?_⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
    simp only [hgt, ↓reduceIte]
  | succ k ih =>
    intro e sh he hle
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop2
    have hgt : e > 0#usize := by change e.val > 0; omega
    set e1 : Usize := Std.Usize.wrapping_sub e 1#usize
    have he1 : e1.val = k := by
      have h := usize_wrapping_sub_one_val e (by omega); change e1.val = e.val - 1 at h; omega
    obtain ⟨q, hq⟩ := prepared_qm31_mul_total prep sh
    obtain ⟨q1, hq1⟩ := array_index_total' coeffs e1 (by change e1.val < 27; omega)
    obtain ⟨sh1, hsh1⟩ := qm31_add_total q q1
    obtain ⟨out, hout⟩ := ih e1 sh1 he1 (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (sh1, e1) _ ?_ hout⟩
    dsimp only
    unfold aspis_core.state_only_hiding.state_only_selected_mask_value_loop2.body
    simp [hgt, lift, bind_tc_eq, bind_ok, hq, hq1, hsh1, e1]

theorem state_only_selected_mask_value_total
    (c1 : Array aspis_core.field.QM31 16#usize)
    (mc1 : Array aspis_core.field.QM31 10#usize)
    (explicit_g : aspis_core.field.QM31)
    (point : Array aspis_core.field.QM31 10#usize) :
    ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value c1 mc1 explicit_g point = ok out := by
  unfold aspis_core.state_only_hiding.state_only_selected_mask_value
  obtain ⟨⟨lin, elin⟩, hlin⟩ := selected_mask_linears_total point
  obtain ⟨c_1, hc1⟩ := state_only_selected_mask_value_loop0_total c1 16
    { start := 0#usize, «end» := aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS }
    (Array.repeat 27#usize aspis_core.field.QM31.ZERO)
    (by unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_C1_COLUMNS; decide) (by decide)
  obtain ⟨c_2, hc2⟩ := state_only_selected_mask_value_loop1_total mc1 10
    { start := 0#usize, «end» := aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS }
    c_1
    (by unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS; decide) (by decide)
  obtain ⟨prep, hprep⟩ := prepared_qm31_new_total lin
  obtain ⟨sh0, hsh0⟩ := array_index_total' c_2
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE
    (by unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE; decide)
  obtain ⟨sh1, hsh1⟩ := state_only_selected_mask_value_loop2_total c_2 prep 26
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE sh0
    (by unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_FACTOR_DEGREE; decide) (by omega)
  obtain ⟨q, hq⟩ := mask_power_26_total elin
  obtain ⟨q1, hq1⟩ := qm31_add_total aspis_core.field.QM31.ONE q
  obtain ⟨q2, hq2⟩ := qm31_mul_total q1 explicit_g
  obtain ⟨out, hout⟩ := qm31_add_total sh1 q2
  exact ⟨out, by simp [hlin, hc1, hc2, hprep, hsh0, hsh1, hq, hq1, hq2, hout, bind_tc_eq, bind_ok]⟩

/-! ## Part 2: `Selectors` and `pair_forest_copy_terminal.evaluate_with_selectors` totality -/

theorem lift_m31_total (v : aspis_core.field.M31) :
    ∃ q, aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31 v = ok q := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31
  unfold aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
  exact ⟨_, by simp [bind_tc_eq, bind_ok]; rfl⟩

theorem selector_mask_sum_16_loop_total
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (values : Array aspis_core.field.QM31 16#usize) (complement : Bool) :
    ∀ (n : Nat) (mask : U16) (sum : aspis_core.field.QM31),
      mask.val ≤ n →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
        values mask complement sum = ok out := by
  intro n
  induction n with
  | zero =>
    intro mask sum hle
    have h0 : mask = 0#u16 := by
      apply UScalar.eq_of_val_eq; change mask.val = 0; omega
    have hnz : (mask != 0#u16) = false := by rw [h0]; rfl
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
    refine ⟨sum, Pin3Fold.loop_done_step _ _ sum ?_⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
    intro mask sum hle
    by_cases h0 : mask.val = 0
    · exact ih mask sum (by omega)
    · have hnz : (mask != 0#u16) = true := by
        cases h : (mask != 0#u16)
        · exfalso
          have : mask = 0#u16 := by simpa using h
          exact h0 (by rw [this]; rfl)
        · rfl
      obtain ⟨tz, htz_eq, _, htz_nz⟩ := htz mask
      have ⟨htz_lt, _, _⟩ := htz_nz h0
      set idx : Usize := UScalar.cast .Usize tz
      have hidx_lt : idx.val < 16 := by
        change (UScalar.cast .Usize tz).val < 16
        have hp := usize_two_pow_ge
        simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth, UScalarTy.Usize_numBits_eq]
        have htz_bv : tz.bv.toNat < 16 := htz_lt
        have hlt_pow : tz.bv.toNat < 2 ^ System.Platform.numBits := by omega
        rw [Nat.mod_eq_of_lt hlt_pow]
        exact htz_bv
      obtain ⟨q, hq⟩ := array_index_total' values idx (by change idx.val < 16; exact hidx_lt)
      have hstep : ∃ sum1,
          (if complement then
            do let q ← Array.index_usize values idx; aspis_core.field.QM31.sub sum q
          else
            do let q ← Array.index_usize values idx; aspis_core.field.QM31.add sum q) = ok sum1 := by
        cases complement
        · obtain ⟨s1, hs1⟩ := qm31_add_total sum q
          exact ⟨s1, by simp only [Bool.false_eq_true, ↓reduceIte, hq, hs1, bind_tc_eq, bind_ok]⟩
        · obtain ⟨s1, hs1⟩ := qm31_sub_total sum q
          exact ⟨s1, by simp only [↓reduceIte, hq, hs1, bind_tc_eq, bind_ok]⟩
      obtain ⟨sum1, hsum1⟩ := hstep
      set mask1 : U16 := mask &&& (Std.U16.wrapping_sub mask 1#u16)
      have hmask1_lt : mask1.val < mask.val := by
        have hval := I3.maskTail_val26 mask
        change mask1.val = mask.val &&& (mask.val - 1) at hval
        rw [hval]
        have hle_and : mask.val &&& (mask.val - 1) ≤ mask.val - 1 := Nat.and_le_right
        omega
      obtain ⟨out, hout⟩ := ih mask1 sum1 (by omega)
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (mask1, sum1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16_loop.body
      simp [hnz, htz_eq, bind_tc_eq, bind_ok, lift, hsum1, idx, mask1]

theorem selector_mask_sum_16_total
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (values : Array aspis_core.field.QM31 16#usize) (mask : U16) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16 values mask = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.selector_mask_sum_16
  obtain ⟨c, hc, _⟩ := hco mask
  by_cases hgt : c > 8#u32
  · obtain ⟨out, hout⟩ := selector_mask_sum_16_loop_total htz values true (~~~ mask).val (~~~ mask)
      aspis_core.field.QM31.ONE (le_refl _)
    exact ⟨out, by simp only [hc, hgt, ↓reduceIte, bind_tc_eq, bind_ok, decide_true, hout]⟩
  · obtain ⟨out, hout⟩ := selector_mask_sum_16_loop_total htz values false mask.val mask
      aspis_core.field.QM31.ZERO (le_refl _)
    exact ⟨out, by simp only [hc, hgt, ↓reduceIte, bind_tc_eq, bind_ok, decide_false, hout]⟩

theorem selectors_expand_loop0_loop0_total {N : Usize} (hN : N.val < 2 ^ 31)
    (prep : aspis_core.field.PreparedQm31Multiplier) :
    ∀ (k : Nat) (idx : Usize) (weights : Array aspis_core.field.QM31 N),
      idx.val = k → 2 * k ≤ N.val →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
        weights prep idx = ok out := by
  intro k
  induction k with
  | zero =>
    intro idx weights hidx _
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
    have hgt : ¬ (idx > 0#usize) := by change ¬ (idx.val > 0); omega
    refine ⟨weights, Pin3Fold.loop_done_step _ _ weights ?_⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
    simp only [hgt, ↓reduceIte]
  | succ k ih =>
    intro idx weights hidx hle
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
    have hgt : idx > 0#usize := by change idx.val > 0; omega
    set idx1 : Usize := Std.Usize.wrapping_sub idx 1#usize
    have hidx1 : idx1.val = k := by
      have h := usize_wrapping_sub_one_val idx (by omega); change idx1.val = idx.val - 1 at h; omega
    obtain ⟨par, hpar⟩ := array_index_total' weights idx1 (by omega)
    obtain ⟨rt, hrt⟩ := prepared_qm31_mul_total prep par
    obtain ⟨lf, hlf⟩ := qm31_sub_total par rt
    set i0 : Usize := Std.Usize.wrapping_mul 2#usize idx1
    have hi0 : i0.val = 2 * k := by
      have h := usize_wrapping_mul_two_left_val idx1 (by omega); change i0.val = 2 * idx1.val at h; omega
    obtain ⟨w1, hw1⟩ := array_update_total' weights i0 lf (by omega)
    set i2 : Usize := Std.Usize.wrapping_add i0 1#usize
    have hi2 : i2.val = 2 * k + 1 := by
      have h := usize_wrapping_add_one_val i0 (by omega); change i2.val = i0.val + 1 at h; omega
    obtain ⟨w2, hw2⟩ := array_update_total' w1 i2 rt (by omega)
    obtain ⟨out, hout⟩ := ih idx1 w2 hidx1 (by omega)
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (w2, idx1) _ ?_ hout⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
    simp [hgt, lift, bind_tc_eq, bind_ok, hpar, hrt, hlf, hw1, hw2, idx1, i0, i2]

theorem selectors_expand_loop0_total {N : Usize} (hN : N.val < 2 ^ 31) :
    ∀ (k : Nat) (it : core.slice.iter.Iter aspis_core.field.QM31)
      (weights : Array aspis_core.field.QM31 N) (len : Usize),
      it.i + k = it.slice.length → len.val * 2 ^ k ≤ N.val →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0 it weights len = ok out := by
  intro k
  induction k with
  | zero =>
    intro it weights len hsum _
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
    have hlt : ¬ (it.i < it.slice.length) := by omega
    refine ⟨weights, Pin3Fold.loop_done_step _ _ weights ?_⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
    unfold core.slice.iter.IteratorSliceIter.next
    simp [hlt, bind_tc_eq, bind_ok]
  | succ k ih =>
    intro it weights len hsum hle
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
    have hlt : it.i < it.slice.length := by omega
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
    have h2len : 2 * len.val ≤ N.val := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    set x := it.slice.val[it.i]'(by simpa using hlt)
    obtain ⟨prep, hprep⟩ := prepared_qm31_new_total x
    obtain ⟨w1, hw1⟩ := selectors_expand_loop0_loop0_total hN prep len.val len weights rfl h2len
    set len1 : Usize := Std.Usize.wrapping_mul len 2#usize
    have hlen1 : len1.val = 2 * len.val := usize_wrapping_mul_two_right_val len (by omega)
    have hle' : len1.val * 2 ^ k ≤ N.val := by rw [hlen1]; nlinarith
    set it1 : core.slice.iter.Iter aspis_core.field.QM31 := { it with i := it.i + 1 }
    have hnext_eq : core.slice.iter.IteratorSliceIter.next it = ok (some x, it1) := by
      unfold core.slice.iter.IteratorSliceIter.next
      simp [hlt, x, it1]
    obtain ⟨out, hout⟩ := ih it1 w1 len1 (by dsimp only [it1]; omega) hle'
    refine ⟨out, Pin3Fold.loop_cont_step _ _ (it1, w1, len1) _ ?_ hout⟩
    dsimp only
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
    simp [hnext_eq, bind_tc_eq, bind_ok, hprep, hw1, lift, len1]

theorem selectors_expand_total (N : Usize) (hN : N.val < 2 ^ 31)
    (coords : Slice aspis_core.field.QM31)
    (hle : 2 ^ coords.val.length ≤ N.val) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand N coords = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand
  have hNpos : 0 < N.val := by
    have : 1 ≤ 2 ^ coords.val.length := Nat.one_le_two_pow
    omega
  obtain ⟨a, ha⟩ := array_update_total' (Array.repeat N aspis_core.field.QM31.ZERO) 0#usize
    aspis_core.field.QM31.ONE (by change 0 < N.val; omega)
  have hiter : ∃ it : core.slice.iter.Iter aspis_core.field.QM31,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter coords = ok it ∧
      it.i = 0 ∧ it.slice.length = coords.val.length := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨it, hit, hiti, hitlen⟩ := hiter
  obtain ⟨out, hout⟩ := selectors_expand_loop0_total hN coords.val.length it a 1#usize
    (by omega) (by change 1 * 2 ^ coords.val.length ≤ N.val; omega)
  exact ⟨out, by simp only [ha, hit, bind_tc_eq, bind_ok, hout]⟩

theorem selectors_boxed_at_point_total (point : Array aspis_core.field.QM31 10#usize) :
    ∃ s, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point = ok s := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point
  have hs0 : ∃ s : Slice aspis_core.field.QM31,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.QM31))
        point { «end» := 6#usize } = ok s ∧ s.val.length = 6 := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hlen : point.val.length = 10 := point.property
    have hcond : (6#usize).val ≤ point.to_slice.length := by
      simp [Array.to_slice, hlen]
    split
    · exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice, hlen]⟩
    · exfalso; rename_i hneg; exact hneg hcond
  have hs1 : ∃ s : Slice aspis_core.field.QM31,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice aspis_core.field.QM31))
        point { start := 6#usize } = ok s ∧ s.val.length = 4 := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have hlen : point.val.length = 10 := point.property
    have hcond : (6#usize).val ≤ point.to_slice.length := by
      simp [Array.to_slice, hlen]
    split
    · exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice, hlen]⟩
    · exfalso; rename_i hneg; exact hneg hcond
  obtain ⟨s0, hs0_eq, hs0_len⟩ := hs0
  obtain ⟨s1, hs1_eq, hs1_len⟩ := hs1
  obtain ⟨a, ha⟩ := selectors_expand_total 64#usize (by decide) s0 (by rw [hs0_len]; decide)
  obtain ⟨a1, ha1⟩ := selectors_expand_total 16#usize (by decide) s1 (by rw [hs1_len]; decide)
  exact ⟨{ high := a, low := a1 }, by simp only [hs0_eq, ha, hs1_eq, ha1, bind_tc_eq, bind_ok]⟩

theorem selectors_row_total
    (self : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (row : Usize) (hrow : row.val < 1024) :
    ∃ q, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row self row = ok q := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row
  set hi : Usize := Std.Usize.wrapping_shr row 4#u32
  have hhi : hi.val < 64 := by
    change (Std.Usize.wrapping_shr row 4#u32).val < 64
    have hnb : 4 < System.Platform.numBits := by
      have := System.Platform.le_numBits; omega
    simp only [Std.Usize.wrapping_shr, UScalar.wrapping_shr, UScalar.val,
      BitVec.toNat_ushiftRight, UScalarTy.Usize_numBits_eq]
    have h4 : (4#u32).bv.toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt hnb]
    change row.val >>> 4 < 64
    rw [Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨q, hq⟩ := array_index_total' self.high hi (by change hi.val < 64; exact hhi)
  set lo : Usize := row &&& 15#usize
  have hlo : lo.val < 16 := by
    change (row &&& 15#usize).val < 16
    rw [UScalar.val_and]
    have h15 : (15#usize).val = 15 := rfl
    rw [h15]
    have : row.val &&& 15 ≤ 15 := Nat.and_le_right
    omega
  obtain ⟨q1, hq1⟩ := array_index_total' self.low lo (by change lo.val < 16; exact hlo)
  obtain ⟨out, hout⟩ := qm31_mul_total q q1
  exact ⟨out, by simp only [lift, bind_tc_eq, bind_ok, hq, hq1, hout]⟩

theorem selectors_active_total
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (self : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    ∃ q, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active self = ok q := by
  have hloop : ∀ (k : Nat) (blk : Usize) (sum : aspis_core.field.QM31),
      blk.val + k = 64 →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
        self sum blk = ok out := by
    intro k
    induction k with
    | zero =>
      intro blk sum hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
      have hlt : ¬ (blk < 64#usize) := by change ¬ (blk.val < 64); omega
      refine ⟨sum, Pin3Fold.loop_done_step _ _ sum ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro blk sum hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop
      have hlt : blk < 64#usize := by change blk.val < 64; omega
      obtain ⟨mask, hmask⟩ := array_index_total'
        aspis_statement.pool_v1.pair_forest_copy_terminal.constants.ACTIVE_ROW_MASKS blk
        (by change blk.val < 64; omega)
      set blk1 : Usize := Std.Usize.wrapping_add blk 1#usize
      have hblk1 : blk1.val = blk.val + 1 := usize_wrapping_add_one_val blk (by omega)
      by_cases hnz : mask != 0#u16
      · have hmask_ne : mask.val ≠ 0 := by
          intro h0
          have hm : mask = 0#u16 := UScalar.eq_of_val_eq h0
          subst hm; simp at hnz
        obtain ⟨q, hq⟩ := array_index_total' self.high blk (by change blk.val < 64; omega)
        obtain ⟨q1, hq1⟩ := selector_mask_sum_16_total hco htz self.low mask
        obtain ⟨q2, hq2⟩ := qm31_mul_total q q1
        obtain ⟨sum2, hsum2⟩ := qm31_add_total sum q2
        obtain ⟨out, hout⟩ := ih blk1 sum2 (by omega)
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (self, sum2, blk1) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
        simp [hlt, hmask, hmask_ne, hq, hq1, hq2, hsum2, lift, bind_tc_eq, bind_ok, blk1]
      · have hmask_eq : mask.val = 0 := by simpa using hnz
        obtain ⟨out, hout⟩ := ih blk1 sum (by omega)
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (self, sum, blk1) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal_loop.body
        simp [hlt, hmask, hmask_eq, lift, bind_tc_eq, bind_ok, blk1]
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active
    aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.active_literal
  exact hloop 64 0#usize aspis_core.field.QM31.ZERO (by decide)

private def patternValid (p : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern) : Bool :=
  (List.range 16).all (fun i =>
    if p.kinds.val[i]! = 1#u8 then decide (p.columns.val[i]!.val < 16) else true)

private theorem copy_patterns_valid :
    ∀ p ∈ aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS.val,
      patternValid p = true := by
  have h : aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS.val.all patternValid = true := by
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS
      aspis_statement.pool_v1.pair_forest_copy_terminal.constants.PATTERN_U8_ALL_ZERO
      aspis_statement.pool_v1.pair_forest_copy_terminal.constants.PATTERN_U8_ALL_ONE
      aspis_statement.pool_v1.pair_forest_copy_terminal.constants.PATTERN_U32_ALL_ZERO
    decide
  exact List.all_eq_true.mp h

theorem pattern_values_total
    (openings : Array aspis_core.field.QM31 16#usize) (lambda : aspis_core.field.QM31) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values openings lambda = ok out := by
  have hloop0 : ∀ (k : Nat) (limb : Usize) (pows : Array aspis_core.field.QM31 16#usize) (pw : aspis_core.field.QM31),
      limb.val + k = 16 →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
        lambda pows pw limb = ok out := by
    intro k
    induction k with
    | zero =>
      intro limb pows pw hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
      have hlt : ¬ (limb < aspis_statement.poseidon2.POSEIDON2_WIDTH) := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change ¬ (limb.val < 16); omega
      refine ⟨(pows, limb), Pin3Fold.loop_done_step _ _ (pows, limb) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro limb pows pw hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0
      have hlt : limb < aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change limb.val < 16; omega
      obtain ⟨a, ha⟩ := array_update_total' pows limb pw (by change limb.val < 16; omega)
      obtain ⟨pw1, hpw1⟩ := qm31_mul_total pw lambda
      set limb1 : Usize := Std.Usize.wrapping_add limb 1#usize
      have hlimb1 : limb1.val = limb.val + 1 := usize_wrapping_add_one_val limb (by omega)
      obtain ⟨out, hout⟩ := ih limb1 a pw1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (a, pw1, limb1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop0.body
      simp [hlt, ha, hpw1, lift, bind_tc_eq, bind_ok, limb1]
  have hinner : ∀ (pows : Array aspis_core.field.QM31 16#usize)
      (pat : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern),
      patternValid pat = true →
      ∀ (k : Nat) (limb : Usize) (val : aspis_core.field.QM31),
        limb.val + k = 16 →
        ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
          openings pows limb pat val = ok out := by
    intro pows pat hpat k
    induction k with
    | zero =>
      intro limb val hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
      have hlt : ¬ (limb < aspis_statement.poseidon2.POSEIDON2_WIDTH) := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change ¬ (limb.val < 16); omega
      refine ⟨(limb, val), Pin3Fold.loop_done_step _ _ (limb, val) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro limb val hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0
      have hlt : limb < aspis_statement.poseidon2.POSEIDON2_WIDTH := by
        unfold aspis_statement.poseidon2.POSEIDON2_WIDTH; change limb.val < 16; omega
      obtain ⟨ki, hki⟩ := array_index_total' pat.kinds limb (by change limb.val < 16; omega)
      set limb1 : Usize := Std.Usize.wrapping_add limb 1#usize
      have hlimb1 : limb1.val = limb.val + 1 := usize_wrapping_add_one_val limb (by omega)
      by_cases hk1 : ki = 1#u8
      · obtain ⟨col, hcol⟩ := array_index_total' pat.columns limb (by change limb.val < 16; omega)
        have hcol_lt : col.val < 16 := by
          have hmem : limb.val ∈ List.range 16 := List.mem_range.mpr (by omega)
          have hall := List.all_eq_true.mp hpat limb.val hmem
          have hki_eq : pat.kinds.val[limb.val]! = ki :=
            array_index_eq_getElem! _ _ _ (by change limb.val < 16; omega) hki
          have hcol_eq : pat.columns.val[limb.val]! = col :=
            array_index_eq_getElem! _ _ _ (by change limb.val < 16; omega) hcol
          rw [hki_eq, hcol_eq, hk1] at hall
          simpa using of_decide_eq_true hall
        set i2 : Usize := core.convert.num.FromUsizeU8.from col
        have hi2_lt : i2.val < 16 := by rw [show i2.val = col.val from fromUsizeU8_val col]; exact hcol_lt
        obtain ⟨q, hq⟩ := array_index_total' openings i2 (by change i2.val < 16; exact hi2_lt)
        obtain ⟨off, hoff⟩ := array_index_total' pat.offsets limb (by change limb.val < 16; omega)
        obtain ⟨q1, hq1⟩ := lift_m31_total off
        obtain ⟨src, hsrc⟩ := qm31_add_total q q1
        obtain ⟨q2, hq2⟩ := array_index_total' pows limb (by change limb.val < 16; omega)
        obtain ⟨q3, hq3⟩ := qm31_mul_total q2 src
        obtain ⟨val1, hval1⟩ := qm31_add_total val q3
        obtain ⟨out, hout⟩ := ih limb1 val1 (by omega)
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (limb1, val1) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
        simp [hlt, hki, hk1, hcol, lift, hq, hoff, hq1, hsrc, hq2, hq3, hval1, bind_tc_eq, bind_ok, i2, limb1]
      · obtain ⟨out, hout⟩ := ih limb1 val (by omega)
        refine ⟨out, Pin3Fold.loop_cont_step _ _ (limb1, val) _ ?_ hout⟩
        dsimp only
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1_loop0.body
        simp [hlt, hki, hk1, lift, bind_tc_eq, bind_ok, limb1]
  have hloop1 : ∀ (pows : Array aspis_core.field.QM31 16#usize)
      (k : Nat) (pi : Usize) (limb : Usize) (res : Array aspis_core.field.QM31 14#usize),
      pi.val + k = 14 →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
        openings pows limb res pi = ok out := by
    intro pows k
    induction k with
    | zero =>
      intro pi limb res hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
      have hlt : ¬ (pi < aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1) := by
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1
        change ¬ (pi.val < 14); omega
      refine ⟨res, Pin3Fold.loop_done_step _ _ res ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro pi limb res hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1
      have hlt : pi < aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1 := by
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1
        change pi.val < 14; omega
      obtain ⟨pat, hpat⟩ := array_index_total'
        aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS pi
        (by change pi.val < 14; omega)
      have hpat_mem := array_index_mem _ _ _ (by change pi.val < 14; omega) hpat
      obtain ⟨⟨limb1, val⟩, hval⟩ := hinner pows pat (copy_patterns_valid pat hpat_mem) 16 0#usize
        aspis_core.field.QM31.ZERO (by decide)
      obtain ⟨res1, hres1⟩ := array_update_total' res pi val (by change pi.val < 14; omega)
      set pi1 : Usize := Std.Usize.wrapping_add pi 1#usize
      have hpi1 : pi1.val = pi.val + 1 := usize_wrapping_add_one_val pi (by omega)
      obtain ⟨out, hout⟩ := ih pi1 limb1 res1 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (limb1, res1, pi1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body
      simp [hlt, hpat, hval, hres1, lift, bind_tc_eq, bind_ok, pi1]
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values
    aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal
  obtain ⟨⟨pows, limb⟩, hpows⟩ := hloop0 16 0#usize (Array.repeat 16#usize aspis_core.field.QM31.ZERO) lambda (by decide)
  obtain ⟨out, hout⟩ := hloop1 pows 14 0#usize limb (Array.repeat 14#usize aspis_core.field.QM31.ZERO) (by decide)
  exact ⟨out, by simp [hpows, hout, bind_tc_eq, bind_ok]⟩

theorem copy_residual_total
    (row : aspis_statement.pool_v1.pair_forest_copy_terminal.CopyRowExtension)
    (helper chi : aspis_core.field.QM31) :
    ∃ q, aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual row helper chi = ok q := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.copy_residual
  obtain ⟨q, hq⟩ := array_index_total' row.producer_values 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := qm31_sub_total chi q
  obtain ⟨q2, hq2⟩ := array_index_total' row.producer_values 1#usize (by decide)
  obtain ⟨q3, hq3⟩ := qm31_sub_total chi q2
  obtain ⟨q4, hq4⟩ := array_index_total' row.consumer_values 0#usize (by decide)
  obtain ⟨q5, hq5⟩ := qm31_sub_total chi q4
  obtain ⟨q6, hq6⟩ := array_index_total' row.consumer_values 1#usize (by decide)
  obtain ⟨q7, hq7⟩ := qm31_sub_total chi q6
  obtain ⟨q8, hq8⟩ := array_index_total' (Array.make 4#usize [q1, q3, q5, q7]) 0#usize (by decide)
  obtain ⟨q9, hq9⟩ := array_index_total' (Array.make 4#usize [q1, q3, q5, q7]) 1#usize (by decide)
  obtain ⟨pd, hpd⟩ := qm31_mul_total q8 q9
  obtain ⟨q10, hq10⟩ := array_index_total' (Array.make 4#usize [q1, q3, q5, q7]) 2#usize (by decide)
  obtain ⟨q11, hq11⟩ := array_index_total' (Array.make 4#usize [q1, q3, q5, q7]) 3#usize (by decide)
  obtain ⟨cd, hcd⟩ := qm31_mul_total q10 q11
  obtain ⟨q12, hq12⟩ := array_index_total' row.producer_weights 0#usize (by decide)
  obtain ⟨q13, hq13⟩ := qm31_mul_total q12 q9
  obtain ⟨q14, hq14⟩ := array_index_total' row.producer_weights 1#usize (by decide)
  obtain ⟨q15, hq15⟩ := qm31_mul_total q14 q8
  obtain ⟨pn, hpn⟩ := qm31_add_total q13 q15
  obtain ⟨q16, hq16⟩ := array_index_total' row.consumer_weights 0#usize (by decide)
  obtain ⟨q17, hq17⟩ := qm31_mul_total q16 q11
  obtain ⟨q18, hq18⟩ := array_index_total' row.consumer_weights 1#usize (by decide)
  obtain ⟨q19, hq19⟩ := qm31_mul_total q18 q10
  obtain ⟨cn, hcn⟩ := qm31_add_total q17 q19
  obtain ⟨q20, hq20⟩ := qm31_mul_total helper cd
  obtain ⟨q21, hq21⟩ := qm31_add_total q20 cn
  obtain ⟨q22, hq22⟩ := qm31_mul_total pd q21
  obtain ⟨q23, hq23⟩ := qm31_mul_total cd pn
  obtain ⟨unmuted, hunmuted⟩ := qm31_sub_total q22 q23
  obtain ⟨q24, hq24⟩ := qm31_mul_total pd cd
  obtain ⟨out, hout⟩ := qm31_mul_total q24 unmuted
  exact ⟨out, by simp only [hq, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hpd, hq10, hq11, hcd,
    hq12, hq13, hq14, hq15, hpn, hq16, hq17, hq18, hq19, hcn, hq20, hq21, hq22, hq23, hunmuted,
    hq24, hout, bind_tc_eq, bind_ok]⟩

private def linkValid (l : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestLink) : Bool :=
  decide (l.weight_kind.val ≤ 4) &&
  decide (l.producer.row.val < 1024) &&
  decide (l.producer.slot.val < 2) &&
  decide (l.producer.pattern.val < 14) &&
  decide (l.consumer.row.val < 1024) &&
  decide (l.consumer.slot.val < 2) &&
  decide (l.consumer.pattern.val < 14)

private theorem copy_links_valid :
    ∀ l ∈ aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS.val,
      linkValid l = true := by
  have h : aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS.val.all linkValid = true := by
    unfold aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS
    decide
  exact List.all_eq_true.mp h

theorem link_weight_total
    (link : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestLink)
    (append_index : U64)
    (variant : aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1)
    (hwk : link.weight_kind.val ≤ 4) :
    ∃ m, aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight link append_index variant = ok m := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.link_weight
  have hcases : link.weight_kind = ⟨0#8⟩ ∨ link.weight_kind = ⟨1#8⟩ ∨ link.weight_kind = ⟨2#8⟩ ∨
      link.weight_kind = ⟨3#8⟩ ∨ link.weight_kind = ⟨4#8⟩ := by
    have h0 : link.weight_kind.val = 0 ∨ link.weight_kind.val = 1 ∨ link.weight_kind.val = 2 ∨
        link.weight_kind.val = 3 ∨ link.weight_kind.val = 4 := by omega
    rcases h0 with h | h | h | h | h
    · left; exact UScalar.eq_of_val_eq h
    · right; left; exact UScalar.eq_of_val_eq h
    · right; right; left; exact UScalar.eq_of_val_eq h
    · right; right; right; left; exact UScalar.eq_of_val_eq h
    · right; right; right; right; exact UScalar.eq_of_val_eq h
  rcases hcases with h | h | h | h | h <;> rw [h]
  · exact ⟨_, rfl⟩
  · cases variant <;> exact ⟨_, by
      simp [aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
        lift, bind_tc_eq, bind_ok]; rfl⟩
  · cases variant <;> exact ⟨_, by
      simp [aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1.Insts.CoreCmpPartialEqPoolV1PairForestCompiledVariantV1.eq,
        lift, bind_tc_eq, bind_ok]; rfl⟩
  · exact ⟨_, by simp [lift, bind_tc_eq, bind_ok]; rfl⟩
  · exact ⟨_, by simp [lift, bind_tc_eq, bind_ok]; rfl⟩

theorem accumulate_endpoint_total
    (values weights : Array aspis_core.field.QM31 2#usize)
    (ep : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestEndpoint)
    (tag : U32) (weight : aspis_core.field.M31)
    (patterns : Array aspis_core.field.QM31 14#usize)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hrow : ep.row.val < 1024) (hslot : ep.slot.val < 2) (hpat : ep.pattern.val < 14) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint
      values weights ep tag weight patterns selectors = ok out := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.accumulate_endpoint
  set r : Usize := core.convert.num.FromUsizeU16.from ep.row
  have hr : r.val < 1024 := by rw [show r.val = ep.row.val from fromUsizeU16_val ep.row]; exact hrow
  obtain ⟨sel, hsel⟩ := selectors_row_total selectors r hr
  set sl : Usize := core.convert.num.FromUsizeU8.from ep.slot
  have hsl : sl.val < 2 := by rw [show sl.val = ep.slot.val from fromUsizeU8_val ep.slot]; exact hslot
  obtain ⟨q, hq⟩ := array_index_total' weights sl (by change sl.val < 2; exact hsl)
  obtain ⟨q1, hq1⟩ := qm31_mul_m31_total sel weight
  obtain ⟨q2, hq2⟩ := qm31_add_total q q1
  obtain ⟨w1, hw1⟩ := array_update_total' weights sl q2 (by change sl.val < 2; exact hsl)
  obtain ⟨q3, hq3⟩ := lift_m31_total tag
  set pi : Usize := core.convert.num.FromUsizeU8.from ep.pattern
  have hpi : pi.val < 14 := by rw [show pi.val = ep.pattern.val from fromUsizeU8_val ep.pattern]; exact hpat
  obtain ⟨q4, hq4⟩ := array_index_total' patterns pi (by change pi.val < 14; exact hpi)
  obtain ⟨comp, hcomp⟩ := qm31_add_total q3 q4
  obtain ⟨q5, hq5⟩ := array_index_total' values sl (by change sl.val < 2; exact hsl)
  obtain ⟨q6, hq6⟩ := qm31_mul_total sel comp
  obtain ⟨q7, hq7⟩ := qm31_add_total q5 q6
  obtain ⟨v1, hv1⟩ := array_update_total' values sl q7 (by change sl.val < 2; exact hsl)
  exact ⟨(v1, w1), by simp only [lift, hsel, hq, hq1, hq2, hw1, hq3, hq4, hcomp, hq5, hq6, hq7, hv1,
    bind_tc_eq, bind_ok]⟩

theorem pair_forest_copy_evaluate_with_selectors_total
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (openings : Array aspis_core.field.QM31 16#usize)
    (h1_z : aspis_core.field.QM31)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (lambda chi : aspis_core.field.QM31)
    (append_index : U64)
    (variant : aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1) :
    ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
      openings h1_z selectors lambda chi append_index variant = ok out := by
  have hloop : ∀ (pats : Array aspis_core.field.QM31 14#usize)
      (k : Nat) (li : Usize) (a a1 a2 a3 : Array aspis_core.field.QM31 2#usize),
      li.val + k = 136 →
      ∃ out, aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
        selectors append_index variant pats a a1 a2 a3 li = ok out := by
    intro pats k
    induction k with
    | zero =>
      intro li a a1 a2 a3 hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
      have hlt : ¬ (li < aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1) := by
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1
        change ¬ (li.val < 136); omega
      refine ⟨(a, a1, a2, a3), Pin3Fold.loop_done_step _ _ (a, a1, a2, a3) ?_⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro li a a1 a2 a3 hsum
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop
      have hlt : li < aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1 := by
        unfold aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1
        change li.val < 136; omega
      obtain ⟨link, hlink⟩ := array_index_total'
        aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_LINKS li
        (by change li.val < 136; omega)
      have hlink_mem := array_index_mem _ _ _ (by change li.val < 136; omega) hlink
      have hv := copy_links_valid link hlink_mem
      simp only [linkValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hwk, hpr⟩, hps⟩, hpp⟩, hcr⟩, hcs⟩, hcp⟩
      obtain ⟨wt, hwt⟩ := link_weight_total link append_index variant hwk
      obtain ⟨⟨a4, a5⟩, hp⟩ := accumulate_endpoint_total a a1 link.producer link.tag wt pats selectors hpr hps hpp
      obtain ⟨⟨a6, a7⟩, hc⟩ := accumulate_endpoint_total a2 a3 link.consumer link.tag wt pats selectors hcr hcs hcp
      set li1 : Usize := Std.Usize.wrapping_add li 1#usize
      have hli1 : li1.val = li.val + 1 := usize_wrapping_add_one_val li (by omega)
      obtain ⟨out, hout⟩ := ih li1 a4 a5 a6 a7 (by omega)
      refine ⟨out, Pin3Fold.loop_cont_step _ _ (a4, a5, a6, a7, li1) _ ?_ hout⟩
      dsimp only
      unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors_loop.body
      simp [hlt, hlink, hwt, hp, hc, lift, bind_tc_eq, bind_ok, li1]
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors
  obtain ⟨pats, hpats⟩ := pattern_values_total openings lambda
  obtain ⟨⟨a4, a5, a6, a7⟩, hacc⟩ := hloop pats 136 0#usize
    (Array.repeat 2#usize aspis_core.field.QM31.ZERO)
    (Array.repeat 2#usize aspis_core.field.QM31.ZERO)
    (Array.repeat 2#usize aspis_core.field.QM31.ZERO)
    (Array.repeat 2#usize aspis_core.field.QM31.ZERO) (by decide)
  obtain ⟨act, hact⟩ := selectors_active_total hco htz selectors
  obtain ⟨q, hq⟩ := copy_residual_total
    { producer_values := a4, producer_weights := a5, consumer_values := a6, consumer_weights := a7 } h1_z chi
  obtain ⟨q1, hq1⟩ := qm31_mul_total act q
  exact ⟨{ residual := q1, active := act },
    by simp [hpats, hacc, hact, hq, hq1, bind_tc_eq, bind_ok]⟩

#print axioms state_only_selected_mask_value_total
#print axioms selectors_boxed_at_point_total
#print axioms selectors_row_total
#print axioms selectors_active_total
#print axioms pair_forest_copy_evaluate_with_selectors_total

end Pin3Con
