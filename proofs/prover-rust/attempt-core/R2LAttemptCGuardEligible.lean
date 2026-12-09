import R2LAttemptCInactive
import R2LAttemptCEligibilityCore
import TraceLinkP
import PlatformWord

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Standard-library `Iterator::any` contract on a `Usize` range `s..e` for
pure `FnMut` closures that do not mutate their state. -/
def StdIteratorAnyRangeUsize : Prop :=
  ∀ {F : Type} (inst : core.ops.function.FnMut F Usize Bool)
    (s e : Usize) (f : F) (p : Usize → Bool),
    s.val ≤ e.val →
    (∀ i : Usize, s.val ≤ i.val → i.val < e.val → inst.call_mut f i = ok (p i, f)) →
    ∃ r, core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      inst { start := s, «end» := e } f =
        ok (decide (∃ i : Usize, s.val ≤ i.val ∧ i.val < e.val ∧ p i = true), r)

theorem eligible_scalar_eq (a b : Usize) : a = b ↔ a.val = b.val := by
  constructor
  · intro h; exact congrArg (fun x : Usize => x.val) h
  · exact UScalar.eq_of_val_eq

private theorem usize_of_nat_core_val (n : Nat) (hn : n < 65536) :
    (Usize.ofNatCore n (by scalar_tac)).val = n := by
  simp [Usize.ofNatCore]

private theorem wrap_mul_small (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 65536) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have h65 : (65536 : Nat) < Usize.size := by scalar_tac
  simpa [Usize.size] using Nat.mod_eq_of_lt (Nat.lt_trans h h65)

private theorem mul_usize_eq (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 65536) :
    a * b = ok (Usize.ofNatCore (a.val * b.val) (by scalar_tac)) := by
  obtain ⟨q, hq, hqv⟩ := query_spec_result (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]

private theorem add_usize_eq (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 65536) :
    a + b = ok (Usize.ofNatCore (a.val + b.val) (by scalar_tac)) := by
  obtain ⟨q, hq, hqv⟩ := query_spec_result (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]

private theorem const_912_eq (platform : I1.PlatformWord64) :
    aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = ok 912#usize := by
  simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1]
  rw [mul_usize_eq platform 57#usize 16#usize (by decide)]
  congr 1

private theorem const_1008_eq (platform : I1.PlatformWord64) :
    aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
  simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1]
  rw [mul_usize_eq platform 63#usize 16#usize (by decide)]
  congr 1

private theorem const_1024_eq (_platform : I1.PlatformWord64) :
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS = ok 1024#usize := by
  unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS
  exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 10#i32
    (by decide) (by decide) (by decide) 1024#usize (by decide)

private theorem const_864_eq (platform : I1.PlatformWord64) :
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END = ok 864#usize := by
  simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_ROW_END,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_POSEIDON_BLOCKS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  rw [add_usize_eq platform 34#usize 20#usize (by decide), bind_ok]
  rw [mul_usize_eq platform _ 16#usize (by simp [Usize.ofNatCore])]
  congr 1

private theorem const_960_eq (platform : I1.PlatformWord64) :
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START = ok 960#usize := by
  simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_VALUE_AUX_ROW_START,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_END,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_BLOCKS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START]
  rw [mul_usize_eq platform 6#usize 16#usize (by decide), bind_ok]
  rw [const_864_eq platform, bind_ok]
  rw [add_usize_eq platform 864#usize _ (by simp [Usize.ofNatCore])]
  congr 1

private theorem partial_bit_cell_vals (platform : I1.PlatformWord64)
    (bit : Usize) (hb : bit.val < 30) :
    ∃ c1 c2 : Usize,
      aspis_statement.pool_v1.fee_conservation.partial_bit_cell 1008#usize bit = ok (c1, c2) ∧
      (c1.val, c2.val) =
        (if bit.val < 10 then (1014, 3 + bit.val)
         else if bit.val < 24 then (1015, bit.val - 8)
         else (1018, bit.val - 14)) := by
  unfold aspis_statement.pool_v1.fee_conservation.partial_bit_cell
  by_cases h10 : bit < 10#usize
  · have h10n : bit.val < 10 := h10
    simp only [h10, h10n, ite_true, lift, bind_ok]
    refine ⟨_, _, rfl, ?_⟩
    have h1 : (Usize.wrapping_add 1008#usize 6#usize).val = 1014 := by
      simpa only [show (1008#usize).val = 1008 from rfl, show (6#usize).val = 6 from rfl] using
        I2.wrap_add_small platform 1008#usize 6#usize (by decide)
    have h2 : (Usize.wrapping_add 3#usize bit).val = 3 + bit.val := by
      simpa only [show (3#usize).val = 3 from rfl] using
        I2.wrap_add_small platform 3#usize bit (by change 3 + bit.val < 65536; omega)
    rw [h1, h2]
  · have h10n : ¬ bit.val < 10 := h10
    simp only [h10, h10n, ite_false]
    by_cases h24 : bit < 24#usize
    · have h24n : bit.val < 24 := h24
      simp only [h24, h24n, ite_true, lift, bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      have h1 : (Usize.wrapping_add 1008#usize 7#usize).val = 1015 := by
        simpa only [show (1008#usize).val = 1008 from rfl, show (7#usize).val = 7 from rfl] using
          I2.wrap_add_small platform 1008#usize 7#usize (by decide)
      have ha : (Usize.wrapping_add 2#usize bit).val = 2 + bit.val := by
        simpa only [show (2#usize).val = 2 from rfl] using
          I2.wrap_add_small platform 2#usize bit (by change 2 + bit.val < 65536; omega)
      have hs : (Usize.wrapping_sub (Usize.wrapping_add 2#usize bit) 10#usize).val = bit.val - 8 := by
        have hsub := I2.wrap_sub_small platform (Usize.wrapping_add 2#usize bit) 10#usize
          (by change 10 ≤ (Usize.wrapping_add 2#usize bit).val; omega)
        rw [hsub, ha]; simp only [show (10#usize).val = 10 from rfl]; omega
      rw [h1, hs]
    · have h24n : ¬ bit.val < 24 := h24
      simp only [h24, h24n, ite_false, lift, bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      have h1 : (Usize.wrapping_add 1008#usize 10#usize).val = 1018 := by
        simpa only [show (1008#usize).val = 1008 from rfl, show (10#usize).val = 10 from rfl] using
          I2.wrap_add_small platform 1008#usize 10#usize (by decide)
      have ha : (Usize.wrapping_add 10#usize bit).val = 10 + bit.val := by
        simpa only [show (10#usize).val = 10 from rfl] using
          I2.wrap_add_small platform 10#usize bit (by change 10 + bit.val < 65536; omega)
      have hs : (Usize.wrapping_sub (Usize.wrapping_add 10#usize bit) 24#usize).val = bit.val - 14 := by
        have hsub := I2.wrap_sub_small platform (Usize.wrapping_add 10#usize bit) 24#usize
          (by change 24 ≤ (Usize.wrapping_add 10#usize bit).val; omega)
        rw [hsub, ha]; simp only [show (24#usize).val = 24 from rfl]; omega
      rw [h1, hs]

private theorem is_partial_bit_cell_spec (hAny : StdIteratorAnyRangeUsize)
    (platform : I1.PlatformWord64) (row lane : Usize) :
    aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell 1008#usize row lane =
      ok (decide ((row.val = 1014 ∧ 3 ≤ lane.val ∧ lane.val < 13) ∨
        (row.val = 1015 ∧ 2 ≤ lane.val ∧ lane.val < 16) ∨
        (row.val = 1018 ∧ 10 ≤ lane.val ∧ lane.val < 16))) := by
  unfold aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell
  let p : Usize → Bool := fun bit =>
    decide ((if bit.val < 10 then (1014, 3 + bit.val)
      else if bit.val < 24 then (1015, bit.val - 8)
      else (1018, bit.val - 14)) = (row.val, lane.val))
  have hcall : ∀ bit : Usize, (0#usize).val ≤ bit.val → bit.val < (30#usize).val →
      aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        (1008#usize, row, lane) bit = ok (p bit, (1008#usize, row, lane)) := by
    intro bit _ hbit
    have hb30 : bit.val < 30 := hbit
    obtain ⟨c1, c2, hc, hvals⟩ := partial_bit_cell_vals platform bit hb30
    have e : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        ((1008#usize, row, lane) : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure) bit =
        (do let (cr, cc) ← aspis_statement.pool_v1.fee_conservation.partial_bit_cell 1008#usize bit
            if cr = row then ok (decide (cc = lane), ((1008#usize, row, lane) : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure))
            else ok (false, ((1008#usize, row, lane) : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure))) := rfl
    rw [e, hc, bind_ok]
    change (if c1 = row
            then ok (decide (c2 = lane), ((1008#usize, row, lane) : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure))
            else ok (false, ((1008#usize, row, lane) : aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure))) =
           ok (p bit, (1008#usize, row, lane))
    have hdec : (if c1 = row then decide (c2 = lane) else false) = p bit := by
      dsimp only [p]
      rw [← hvals]
      by_cases hcr : c1 = row
      · subst hcr
        simp only [ite_true]
        by_cases hcl : c2 = lane
        · subst hcl; simp
        · have hcl' : c2.val ≠ lane.val := fun h => hcl (UScalar.eq_of_val_eq h)
          simp [hcl, hcl']
      · have hcr' : c1.val ≠ row.val := fun h => hcr (UScalar.eq_of_val_eq h)
        simp [hcr, hcr']
    by_cases hcr : c1 = row
    · simp only [hcr, ite_true] at hdec ⊢; rw [hdec]
    · simp only [hcr, ite_false] at hdec ⊢; rw [hdec]
  obtain ⟨r, hr⟩ := hAny
    aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
    (0#usize) (30#usize) (1008#usize, row, lane) p (by decide) hcall
  rw [hr, bind_ok]
  apply congrArg ok
  have hiff : (∃ i : Usize, (0#usize).val ≤ i.val ∧ i.val < (30#usize).val ∧ p i = true) ↔
      ((row.val = 1014 ∧ 3 ≤ lane.val ∧ lane.val < 13) ∨
        (row.val = 1015 ∧ 2 ≤ lane.val ∧ lane.val < 16) ∨
        (row.val = 1018 ∧ 10 ≤ lane.val ∧ lane.val < 16)) := by
    constructor
    · rintro ⟨i, _, hi, hpi⟩
      have hi30 : i.val < 30 := hi
      dsimp only [p] at hpi
      simp only [decide_eq_true_eq] at hpi
      split_ifs at hpi with h10 h24 <;> obtain ⟨hr_eq, hl_eq⟩ := Prod.ext_iff.mp hpi <;> omega
    · rintro (⟨hr1, hl1, hl2⟩ | ⟨hr1, hl1, hl2⟩ | ⟨hr1, hl1, hl2⟩)
      · have hval : (Usize.wrapping_sub lane 3#usize).val = lane.val - 3 := by
          simpa only [show (3#usize).val = 3 from rfl] using
            I2.wrap_sub_small platform lane 3#usize (by change 3 ≤ lane.val; omega)
        refine ⟨Usize.wrapping_sub lane 3#usize, Nat.zero_le _, ?_, ?_⟩
        · rw [hval, show (30#usize).val = 30 from rfl]; omega
        · dsimp only [p]; rw [hval]; simp only [decide_eq_true_eq]; split_ifs <;> simp_all <;> omega
      · have hval : (Usize.wrapping_add lane 8#usize).val = lane.val + 8 := by
          simpa only [show (8#usize).val = 8 from rfl] using
            I2.wrap_add_small platform lane 8#usize (by change lane.val + 8 < 65536; omega)
        refine ⟨Usize.wrapping_add lane 8#usize, Nat.zero_le _, ?_, ?_⟩
        · rw [hval, show (30#usize).val = 30 from rfl]; omega
        · dsimp only [p]; rw [hval]; simp only [decide_eq_true_eq]; split_ifs <;> simp_all <;> omega
      · have hval : (Usize.wrapping_add lane 14#usize).val = lane.val + 14 := by
          simpa only [show (14#usize).val = 14 from rfl] using
            I2.wrap_add_small platform lane 14#usize (by change lane.val + 14 < 65536; omega)
        refine ⟨Usize.wrapping_add lane 14#usize, Nat.zero_le _, ?_, ?_⟩
        · rw [hval, show (30#usize).val = 30 from rfl]; omega
        · dsimp only [p]; rw [hval]; simp only [decide_eq_true_eq]; split_ifs <;> simp_all <;> omega
  simp only [hiff]

private theorem forest_path_base_row_spec (platform : I1.PlatformWord64)
    (level : Usize) (hl : level.val < 24) :
    ∃ base : Usize,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1 level =
        ok (some base) ∧
      base.val = 912 + 16 * (level.val / 4) + 4 * (level.val % 4) + 1 := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_path_base_row_v1
  simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  have hnot : ¬ (level ≥ 24#usize) := by change ¬ (24 ≤ level.val); omega
  simp only [hnot, ite_false]
  have hdiv : level / 4#usize = ok (Usize.ofNatCore (level.val / 4) (by scalar_tac)) := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec level (y := 4#usize) (by decide)
    rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]
  have hrem : level % 4#usize = ok (Usize.ofNatCore (level.val % 4) (by scalar_tac)) := by
    obtain ⟨q, hq, hqv⟩ := query_spec_result (UScalar.rem_spec level (y := 4#usize) (by decide))
    rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]
  rw [hdiv, bind_ok]
  simp only [lift, bind_ok]
  rw [const_912_eq platform, bind_ok, hrem, bind_ok]
  have h_arr : ∀ (i j : Usize), i.val < 6 → j.val < 4 →
      ∃ a x, Array.index_usize aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1 i = ok a ∧
        Array.index_usize a j = ok x ∧ x.val = 4 * j.val + 1 := by
    intro i j hi hj
    have hi' : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize ∨ i = 4#usize ∨ i = 5#usize := by
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 by omega) with h|h|h|h|h|h
      · exact Or.inl (UScalar.eq_of_val_eq h)
      · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h)))))
    have hj' : j = 0#usize ∨ j = 1#usize ∨ j = 2#usize ∨ j = 3#usize := by
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 by omega) with h|h|h|h
      · exact Or.inl (UScalar.eq_of_val_eq h)
      · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h))
      · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h)))
      · exact Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h)))
    rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hj' with rfl|rfl|rfl|rfl <;>
      simp [Array.index_usize, aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PATH_BASE_LOCAL_ROWS_V1]
  obtain ⟨a, x, ha, hx, hxv⟩ := h_arr (Usize.ofNatCore (level.val / 4) (by scalar_tac)) (Usize.ofNatCore (level.val % 4) (by scalar_tac))
    (by rw [usize_of_nat_core_val (level.val / 4) (by omega)]; omega)
    (by rw [usize_of_nat_core_val (level.val % 4) (by omega)]; omega)
  rw [usize_of_nat_core_val (level.val % 4) (by omega)] at hxv
  rw [ha, bind_ok, hx, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hdiv_le : level.val / 4 ≤ 5 := by omega
  have hm : (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize).val =
      (level.val / 4) * 16 := by
    have hm_lt : (Usize.ofNatCore (level.val / 4) (by scalar_tac)).val * (16#usize).val < 65536 := by
      rw [usize_of_nat_core_val _ (by omega), show (16#usize).val = 16 from rfl]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 hdiv_le) (by decide)
    have h := wrap_mul_small platform (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize hm_lt
    rw [usize_of_nat_core_val _ (by omega), show (16#usize).val = 16 from rfl] at h
    exact h
  have ha1 : (Usize.wrapping_add 912#usize (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)).val =
      912 + (level.val / 4) * 16 := by
    have h := I2.wrap_add_small platform 912#usize
      (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)
      (by rw [hm]; change 912 + (level.val / 4) * 16 < 65536; omega)
    rw [h, hm]; rfl
  have ha2 := I2.wrap_add_small platform
    (Usize.wrapping_add 912#usize (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize))
    x (by rw [ha1, hxv]; omega)
  rw [ha2, ha1, hxv]; omega

private theorem range_next_some (platform : I1.PlatformWord64)
    (iter : core.ops.range.Range Usize) (entered : iter.start.val < iter.end.val)
    (small : iter.start.val < 65535) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some iter.start, { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.end }) := by
  obtain ⟨⟨opt, next⟩, run, value, start, finish⟩ := query_spec_result
    (core.iter.range.IteratorRange.next_Usize_some_spec iter entered)
  have inc : (Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 := by
    simpa only [show (1#usize).val = 1 from rfl] using
      I2.wrap_add_small platform iter.start 1#usize (by change iter.start.val + 1 < 65536; omega)
  have same : next = { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.end } := by
    cases next with
    | mk s e =>
      dsimp only at start finish
      have hs : s = Usize.wrapping_add iter.start 1#usize := by apply UScalar.eq_of_val_eq; omega
      cases hs; cases finish; rfl
  simpa only [value, same] using run

private theorem range_next_none (iter : core.ops.range.Range Usize)
    (stopped : iter.end.val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter) := by
  obtain ⟨⟨opt, next⟩, run, value, same⟩ := query_spec_result
    (core.iter.range.IteratorRange.next_Usize_none_spec iter stopped)
  simpa only [value, same] using run

private theorem forest_path_aux_cell_is_used_spec (platform : I1.PlatformWord64)
    (row lane : Usize) (hrlo : 912 ≤ row.val) (hrhi : row.val < 1008) (hl : lane.val < 16) :
    aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used row lane =
      ok (decide (row.val % 4 = 2 ∨ (row.val % 4 = 1 ∧ lane.val ≤ 8))) := by
  have loop_spec : ∀ (fuel : Nat) (k : Usize), k.val ≤ 24 → 24 - k.val = fuel →
      aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop
        { start := k, «end» := 24#usize } row lane =
      ok (decide (∃ level : Nat, k.val ≤ level ∧ level < 24 ∧
        let base := 912 + 16 * (level / 4) + 4 * (level % 4) + 1
        (row.val = base ∧ lane.val ≤ 8) ∨ row.val = base + 1)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop
      rw [loop.eq_1]
      unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body
      have hnone := range_next_none { start := k, «end» := 24#usize } (by change 24 ≤ k.val; omega)
      rw [hnone, bind_ok]
      dsimp! only
      have hempty : ¬ ∃ level : Nat, k.val ≤ level ∧ level < 24 ∧
          ((row.val = 912 + 16 * (level / 4) + 4 * (level % 4) + 1 ∧ lane.val ≤ 8) ∨
            row.val = 912 + 16 * (level / 4) + 4 * (level % 4) + 1 + 1) := by
        rintro ⟨level, h1, h2, _⟩; omega
      simp [hempty]
    | succ n ih =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop
      rw [loop.eq_1]
      unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop.body
      have hsome := range_next_some platform { start := k, «end» := 24#usize } (by change k.val < 24; omega) (by change k.val < 65535; omega)
      rw [hsome, bind_ok]
      dsimp! only
      obtain ⟨base, hbase, hbasev⟩ := forest_path_base_row_spec platform k (by omega)
      rw [hbase, bind_ok]
      dsimp! only
      by_cases hhit : (row.val = base.val ∧ lane.val ≤ 8) ∨ row.val = base.val + 1
      · have htrue : (if row = base then if lane ≤ 8#usize then ok (ControlFlow.done true)
            else do let i ← lift (Usize.wrapping_add base 1#usize); if row = i then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 24#usize } : core.ops.range.Range Usize))
            else do let i ← lift (Usize.wrapping_add base 1#usize); if row = i then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 24#usize } : core.ops.range.Range Usize))) = ok (ControlFlow.done true) := by
          rcases hhit with ⟨hrb, hle⟩ | hrb1
          · have hrb' : row = base := UScalar.eq_of_val_eq hrb
            have hle' : lane ≤ 8#usize := hle
            simp [hrb', hle']
          · have hrb' : row ≠ base := fun h => by have := congrArg UScalar.val h; omega
            have hi : Usize.wrapping_add base 1#usize = row := by
              apply UScalar.eq_of_val_eq
              have ha := I2.wrap_add_small platform base 1#usize (by change base.val + 1 < 65536; omega)
              rw [ha]; simp only [show (1#usize).val = 1 from rfl]; omega
            simp [hrb', lift, hi]
        rw [htrue, bind_ok]
        dsimp! only
        have hex : ∃ level : Nat, k.val ≤ level ∧ level < 24 ∧
            ((row.val = 912 + 16 * (level / 4) + 4 * (level % 4) + 1 ∧ lane.val ≤ 8) ∨
              row.val = 912 + 16 * (level / 4) + 4 * (level % 4) + 1 + 1) :=
          ⟨k.val, le_rfl, by omega, by rwa [← hbasev]⟩
        simp [hex]
      · have hi : (Usize.wrapping_add base 1#usize).val = base.val + 1 := by
          have ha := I2.wrap_add_small platform base 1#usize (by change base.val + 1 < 65536; omega)
          simpa only [show (1#usize).val = 1 from rfl] using ha
        have hcont : (if row = base then if lane ≤ 8#usize then ok (ControlFlow.done true)
            else do let i ← lift (Usize.wrapping_add base 1#usize); if row = i then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 24#usize } : core.ops.range.Range Usize))
            else do let i ← lift (Usize.wrapping_add base 1#usize); if row = i then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 24#usize } : core.ops.range.Range Usize))) =
            ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 24#usize } : core.ops.range.Range Usize)) := by
          by_cases hrb : row = base
          · have hle : ¬ lane ≤ 8#usize := fun h => hhit (Or.inl ⟨congrArg UScalar.val hrb, h⟩)
            have hri : base ≠ Usize.wrapping_add base 1#usize := fun h => by
              have hv := congrArg UScalar.val h; rw [hi] at hv; omega
            simp only [hrb, hle, ite_true, ite_false, lift, bind_ok, hri]
          · have hri : row ≠ Usize.wrapping_add base 1#usize := fun h => hhit (Or.inr (by rw [← hi]; exact congrArg UScalar.val h))
            simp only [hrb, ite_false, lift, bind_ok, hri]
        rw [hcont, bind_ok]
        dsimp! only
        have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
          have ha := I2.wrap_add_small platform k 1#usize (by change k.val + 1 < 65536; omega)
          simpa only [show (1#usize).val = 1 from rfl] using ha
        change aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used_loop
          { start := Usize.wrapping_add k 1#usize, «end» := 24#usize } row lane = _
        rw [ih (Usize.wrapping_add k 1#usize) (by omega) (by omega)]
        apply congrArg ok
        have hiff : (∃ level : Nat, (Usize.wrapping_add k 1#usize).val ≤ level ∧ level < 24 ∧
              let base := 912 + 16 * (level / 4) + 4 * (level % 4) + 1
              (row.val = base ∧ lane.val ≤ 8) ∨ row.val = base + 1) ↔
            (∃ level : Nat, k.val ≤ level ∧ level < 24 ∧
              let base := 912 + 16 * (level / 4) + 4 * (level % 4) + 1
              (row.val = base ∧ lane.val ≤ 8) ∨ row.val = base + 1) := by
          constructor
          · rintro ⟨level, h1, h2, h3⟩; exact ⟨level, by omega, h2, h3⟩
          · rintro ⟨level, h1, h2, h3⟩
            by_cases heq : level = k.val
            · subst level; exfalso; apply hhit; dsimp only at h3; rwa [hbasev]
            · exact ⟨level, by omega, h2, h3⟩
        simp only [hiff]
  unfold aspis_statement.pool_v1.pair_forest_hiding.forest_path_aux_cell_is_used
  simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_PRIVATE_DIRECTIONS_V1]
  rw [loop_spec 24 0#usize (by decide) (by decide)]
  apply congrArg ok
  have hiff : (∃ level : Nat, (0#usize).val ≤ level ∧ level < 24 ∧
        let base := 912 + 16 * (level / 4) + 4 * (level % 4) + 1
        (row.val = base ∧ lane.val ≤ 8) ∨ row.val = base + 1) ↔
      (row.val % 4 = 2 ∨ (row.val % 4 = 1 ∧ lane.val ≤ 8)) := by
    constructor
    · rintro ⟨level, _, hl24, h⟩
      have hmod : (912 + 16 * (level / 4) + 4 * (level % 4) + 1) % 4 = 1 := by omega
      rcases h with ⟨hr, hle⟩ | hr
      · right; exact ⟨by omega, hle⟩
      · left; omega
    · intro h
      refine ⟨(row.val - 912) / 4, Nat.zero_le _, by omega, ?_⟩
      have h4 : 912 + 16 * (((row.val - 912) / 4) / 4) + 4 * (((row.val - 912) / 4) % 4) =
          912 + 4 * ((row.val - 912) / 4) := by omega
      dsimp only
      rw [h4]
      rcases h with h2 | ⟨h1, hle⟩
      · right; omega
      · left; exact ⟨by omega, hle⟩
  simp only [hiff]

private theorem nat_xor_12_lt_960 (n : Nat) (hn : n < 960) : n ^^^ 12 < 960 := by
  have hdiv : (n ^^^ 12) >>> 4 = (n >>> 4) ^^^ (12 >>> 4) := by rw [Nat.shiftRight_xor_distrib]
  have h12 : 12 >>> 4 = 0 := by decide
  rw [h12, Nat.xor_zero] at hdiv
  have hn16 : n >>> 4 < 60 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.shiftRight_eq_div_pow] at hdiv
  omega

private theorem pair_path_base_row_lt_960 (platform : I1.PlatformWord64)
    (level : Usize) (hl : level.val < 21) :
    ∃ base : Usize,
      aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1 level = ok (some base) ∧
      base.val < 959 := by
  unfold aspis_statement.pool_v1.pair_tree_profile.pool_v1_pair_path_base_row_v1
  simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_LOCAL_ROW_OFFSET,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PATH_AUX_ROW_START]
  have hnot : ¬ (level ≥ 21#usize) := by change ¬ (21 ≤ level.val); omega
  simp only [hnot, ite_false]
  have hdiv : level / 4#usize = ok (Usize.ofNatCore (level.val / 4) (by scalar_tac)) := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec level (y := 4#usize) (by decide)
    rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]
  have hrem : level % 4#usize = ok (Usize.ofNatCore (level.val % 4) (by scalar_tac)) := by
    obtain ⟨q, hq, hqv⟩ := query_spec_result (UScalar.rem_spec level (y := 4#usize) (by decide))
    rw [hq]; congr 1; apply UScalar.eq_of_val_eq; simp [hqv, Usize.ofNatCore]
  rw [hdiv, bind_ok]
  simp only [lift, bind_ok]
  rw [const_864_eq platform, bind_ok, hrem, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hdiv_le : level.val / 4 ≤ 5 := by omega
  have hrem_lt : level.val % 4 < 4 := by omega
  have hm1 : (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize).val =
      (level.val / 4) * 16 := by
    have hm_lt : (Usize.ofNatCore (level.val / 4) (by scalar_tac)).val * (16#usize).val < 65536 := by
      rw [usize_of_nat_core_val (level.val / 4) (by omega), show (16#usize).val = 16 from rfl]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 hdiv_le) (by decide)
    simpa only [usize_of_nat_core_val (level.val / 4) (by omega), show (16#usize).val = 16 from rfl] using
      wrap_mul_small platform (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize hm_lt
  have hm2 : (Usize.wrapping_mul 2#usize (Usize.ofNatCore (level.val % 4) (by scalar_tac))).val =
      2 * (level.val % 4) := by
    have hm_lt : (2#usize).val * (Usize.ofNatCore (level.val % 4) (by scalar_tac)).val < 65536 := by
      rw [usize_of_nat_core_val (level.val % 4) (by omega), show (2#usize).val = 2 from rfl]
      omega
    simpa only [usize_of_nat_core_val (level.val % 4) (by omega), show (2#usize).val = 2 from rfl] using
      wrap_mul_small platform 2#usize (Usize.ofNatCore (level.val % 4) (by scalar_tac)) hm_lt
  have ha1 : (Usize.wrapping_add 864#usize (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)).val =
      864 + (level.val / 4) * 16 := by
    have h := I2.wrap_add_small platform 864#usize
      (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)
      (by rw [hm1]; change 864 + (level.val / 4) * 16 < 65536; omega)
    rw [h, hm1]; rfl
  have ha2 : (Usize.wrapping_add (Usize.wrapping_add 864#usize (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)) 1#usize).val =
      864 + (level.val / 4) * 16 + 1 := by
    have h := I2.wrap_add_small platform _ 1#usize (by rw [ha1]; change 864 + (level.val / 4) * 16 + 1 < 65536; omega)
    rw [h, ha1]; rfl
  have ha3 := I2.wrap_add_small platform
    (Usize.wrapping_add (Usize.wrapping_add 864#usize (Usize.wrapping_mul (Usize.ofNatCore (level.val / 4) (by scalar_tac)) 16#usize)) 1#usize)
    (Usize.wrapping_mul 2#usize (Usize.ofNatCore (level.val % 4) (by scalar_tac)))
    (by rw [ha2, hm2]; omega)
  rw [ha3, ha2, hm2]; omega

private theorem pair_path_aux_cell_is_used_false (platform : I1.PlatformWord64)
    (row lane : Usize) (hr : 960 ≤ row.val) :
    aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used row lane = ok false := by
  have loop_false : ∀ (fuel : Nat) (k : Usize), k.val ≤ 21 → 21 - k.val = fuel →
      aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop
        { start := k, «end» := 21#usize } row lane = ok false := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop
      rw [loop.eq_1]
      conv_lhs => arg 1; unfold aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body
      have hnone := range_next_none { start := k, «end» := 21#usize } (by change 21 ≤ k.val; omega)
      rw [hnone, bind_ok]
      simp [bind_ok]
    | succ n ih =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop
      rw [loop.eq_1]
      conv_lhs => arg 1; unfold aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop.body
      have hsome := range_next_some platform { start := k, «end» := 21#usize } (by change k.val < 21; omega) (by change k.val < 65535; omega)
      rw [hsome, bind_ok]
      dsimp! only
      obtain ⟨base, hbase, hbase_lt⟩ := pair_path_base_row_lt_960 platform k (by omega)
      rw [hbase, bind_ok]
      dsimp! only
      have hne1 : row ≠ base := fun h => by have := congrArg UScalar.val h; omega
      have hadd : (Usize.wrapping_add base 1#usize).val = base.val + 1 := by
        have h := I2.wrap_add_small platform base 1#usize (by change base.val + 1 < 65536; omega)
        simpa only [show (1#usize).val = 1 from rfl] using h
      have hne2 : row ≠ Usize.wrapping_add base 1#usize := fun h => by
        have hv := congrArg UScalar.val h; rw [hadd] at hv; omega
      have hxor : (base ^^^ 12#usize).val < 960 := by
        simp only [HXor.hXor, UScalar.xor, UScalar.val, BitVec.toNat_xor]
        exact nat_xor_12_lt_960 base.val (by omega)
      have hne3 : row ≠ base ^^^ 12#usize := fun h => by
        have := congrArg UScalar.val h; omega
      simp only [hne1, ite_false, lift, hne2, hne3, bind_ok]
      have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
        have h := I2.wrap_add_small platform k 1#usize (by change k.val + 1 < 65536; omega)
        simpa only [show (1#usize).val = 1 from rfl] using h
      change aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used_loop
        { start := Usize.wrapping_add k 1#usize, «end» := 21#usize } row lane = ok false
      exact ih (Usize.wrapping_add k 1#usize) (by omega) (by omega)
  unfold aspis_statement.pool_v1.pair_tree_hiding.path_aux_cell_is_used
  simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_PRIVATE_DIRECTIONS]
  exact loop_false 21 0#usize (by decide) (by decide)

private theorem pair_value_aux_cell_is_used_spec (platform : I1.PlatformWord64)
    (row lane : Usize) (hrlo : 960 ≤ row.val) (hrhi : row.val < 976) (hl : lane.val < 16) :
    aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used row lane =
      ok (decide (((row.val - 960 < 6 ∨ row.val - 960 = 8 ∨ row.val - 960 = 12 ∨ row.val - 960 = 14) ∧ lane.val ≤ 10) ∨
        (row.val - 960 = 6 ∧ lane.val < 3) ∨ (row.val - 960 = 7 ∧ lane.val < 2))) := by
  have loop_spec : ∀ (fuel : Nat) (k : Usize), k.val ≤ 3 → 3 - k.val = fuel →
      aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop
        { start := k, «end» := 3#usize } row lane =
      ok (decide ((∃ v : Nat, k.val ≤ v ∧ v < 3 ∧
          (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧
          lane.val ≤ 10) ∨ (row.val = 966 ∧ lane.val < 3) ∨ (row.val = 967 ∧ lane.val < 2))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop
      rw [loop.eq_1]
      unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body
      have hnone := range_next_none { start := k, «end» := 3#usize } (by change 3 ≤ k.val; omega)
      rw [hnone, bind_ok]
      dsimp! only
      rw [const_960_eq platform, bind_ok]
      simp only [lift, bind_ok]
      have h966 : Usize.wrapping_add 960#usize 6#usize = 966#usize := by
        apply UScalar.eq_of_val_eq
        simpa only [show (960#usize).val = 960 from rfl, show (6#usize).val = 6 from rfl, show (966#usize).val = 966 from rfl] using
          I2.wrap_add_small platform 960#usize 6#usize (by decide)
      have h967 : Usize.wrapping_add 960#usize 7#usize = 967#usize := by
        apply UScalar.eq_of_val_eq
        simpa only [show (960#usize).val = 960 from rfl, show (7#usize).val = 7 from rfl, show (967#usize).val = 967 from rfl] using
          I2.wrap_add_small platform 960#usize 7#usize (by decide)
      rw [h966, h967]
      have hno : ¬ ∃ v : Nat, k.val ≤ v ∧ v < 3 ∧
          (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧ lane.val ≤ 10 := by
        rintro ⟨v, h1, h2, _⟩; omega
      have hk3 : k.val = 3 := by omega
      by_cases r6 : row = 966#usize
      · have r6v : row.val = 966 := by rw [r6]; decide
        by_cases l3 : lane < 3#usize
        · have l3v : lane.val < 3 := l3
          simp [r6, l3, r6v, l3v]
        · have l3v : ¬ lane.val < 3 := l3
          have r7 : row ≠ 967#usize := fun h => by rw [r6] at h; cases h
          simp [r6, l3, r7, r6v, l3v, hk3]
          exact fun _ h1 h2 _ => by omega
      · have r6v : row.val ≠ 966 := fun h => r6 (UScalar.eq_of_val_eq h)
        by_cases r7 : row = 967#usize
        · have r7v : row.val = 967 := by rw [r7]; decide
          by_cases l2 : lane < 2#usize
          · have l2v : lane.val < 2 := l2
            simp [r6, r7, l2, r6v, r7v, l2v]
          · have l2v : ¬ lane.val < 2 := l2
            simp [r6, r7, l2, r6v, r7v, l2v, hk3]
            exact fun _ h1 h2 _ => by omega
        · have r7v : row.val ≠ 967 := fun h => r7 (UScalar.eq_of_val_eq h)
          simp [r6, r7, r6v, r7v, hno]
    | succ n ih =>
      intro k hk hfuel
      unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop
      rw [loop.eq_1]
      conv_lhs => arg 1; unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop.body
      have hsome := range_next_some platform { start := k, «end» := 3#usize } (by change k.val < 3; omega) (by change k.val < 65535; omega)
      rw [hsome, bind_ok]
      dsimp! only
      simp only [const_960_eq platform, lift, bind_ok]
      have hmul : (Usize.wrapping_mul 2#usize k).val = 2 * k.val := by
        simpa only [show (2#usize).val = 2 from rfl] using
          wrap_mul_small platform 2#usize k (by change 2 * k.val < 65536; omega)
      have hbase : (Usize.wrapping_add 960#usize (Usize.wrapping_mul 2#usize k)).val = 960 + 2 * k.val := by
        have h := I2.wrap_add_small platform 960#usize (Usize.wrapping_mul 2#usize k) (by rw [hmul]; change 960 + 2 * k.val < 65536; omega)
        simpa only [show (960#usize).val = 960 from rfl, hmul] using h
      set base := Usize.wrapping_add 960#usize (Usize.wrapping_mul 2#usize k)
      have hbase1 : (Usize.wrapping_add base 1#usize).val = 960 + 2 * k.val + 1 := by
        have h := I2.wrap_add_small platform base 1#usize (by change base.val + 1 < 65536; omega)
        simpa only [show (1#usize).val = 1 from rfl, hbase] using h
      have hbasexor : (base ^^^ 12#usize).val = (960 + 2 * k.val) ^^^ 12 := by
        have hx : (base ^^^ 12#usize).val = base.val ^^^ (12#usize).val :=
          @BitVec.toNat_xor UScalarTy.Usize.numBits base.bv (12#usize).bv
        rw [hx, hbase]
        rfl
      have hbody_step :
          (if row = base then
              if lane ≤ 10#usize then ok (ControlFlow.done true)
              else
                if row = Usize.wrapping_add base 1#usize then
                  if lane ≤ 10#usize then ok (ControlFlow.done true)
                  else
                    if row = base ^^^ 12#usize then if lane ≤ 10#usize then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
                    else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
                else
                  if row = base ^^^ 12#usize then if lane ≤ 10#usize then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
                  else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
            else
              if row = Usize.wrapping_add base 1#usize then
                if lane ≤ 10#usize then ok (ControlFlow.done true)
                else
                  if row = base ^^^ 12#usize then if lane ≤ 10#usize then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
                  else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
              else
                if row = base ^^^ 12#usize then if lane ≤ 10#usize then ok (ControlFlow.done true) else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))
                else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))) =
          (if (row.val = 960 + 2 * k.val ∨ row.val = 960 + 2 * k.val + 1 ∨ row.val = (960 + 2 * k.val) ^^^ 12) ∧ lane.val ≤ 10 then
            ok (ControlFlow.done true)
          else ok (ControlFlow.cont ({ start := Usize.wrapping_add k 1#usize, «end» := 3#usize } : core.ops.range.Range Usize))) := by
        by_cases hle : lane ≤ 10#usize
        · have hlev : lane.val ≤ 10 := hle
          by_cases h1 : row = base
          · have h1v : row.val = 960 + 2 * k.val := by rw [h1, hbase]
            simp [h1, hle, h1v, hlev, hbase]
          · have h1v : row.val ≠ 960 + 2 * k.val := fun h => h1 (UScalar.eq_of_val_eq (by rw [hbase, h]))
            by_cases h2 : row = Usize.wrapping_add base 1#usize
            · have h2v : row.val = 960 + 2 * k.val + 1 := by rw [h2, hbase1]
              simp [h1, h2, hle, h2v, hlev, hbase1]
            · have h2v : row.val ≠ 960 + 2 * k.val + 1 := fun h => h2 (UScalar.eq_of_val_eq (by rw [hbase1, h]))
              by_cases h3 : row = base ^^^ 12#usize
              · have h3v : row.val = (960 + 2 * k.val) ^^^ 12 := by rw [h3, hbasexor]
                simp [h1, h2, h3, hle, h3v, hlev, hbasexor]
              · have h3v : row.val ≠ (960 + 2 * k.val) ^^^ 12 := fun h => h3 (UScalar.eq_of_val_eq (by rw [hbasexor, h]))
                simp [h1, h2, h3, h1v, h2v, h3v]
        · have hlev : ¬ lane.val ≤ 10 := hle
          simp only [hle, ite_false, hlev, and_false]
          split_ifs <;> rfl
      rw [hbody_step]
      by_cases hhit : (row.val = 960 + 2 * k.val ∨ row.val = 960 + 2 * k.val + 1 ∨ row.val = (960 + 2 * k.val) ^^^ 12) ∧ lane.val ≤ 10
      · rw [if_pos hhit, bind_ok]
        dsimp! only
        have hex : (∃ v : Nat, k.val ≤ v ∧ v < 3 ∧ (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧ lane.val ≤ 10) ∨
            (row.val = 966 ∧ lane.val < 3) ∨ (row.val = 967 ∧ lane.val < 2) :=
          Or.inl ⟨k.val, le_rfl, by omega, hhit.1, hhit.2⟩
        simp only [eq_true hex, decide_true]
      · rw [if_neg hhit, bind_ok]
        dsimp! only
        have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
          have h := I2.wrap_add_small platform k 1#usize (by change k.val + 1 < 65536; omega)
          rw [h]; rfl
        change aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used_loop
          { start := Usize.wrapping_add k 1#usize, «end» := 3#usize } row lane = _
        rw [ih (Usize.wrapping_add k 1#usize) (by omega) (by omega)]
        apply congrArg ok
        have hiff : ((∃ v : Nat, (Usize.wrapping_add k 1#usize).val ≤ v ∧ v < 3 ∧
                (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧
                lane.val ≤ 10) ∨ (row.val = 966 ∧ lane.val < 3) ∨ (row.val = 967 ∧ lane.val < 2)) ↔
              ((∃ v : Nat, k.val ≤ v ∧ v < 3 ∧
                (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧
                lane.val ≤ 10) ∨ (row.val = 966 ∧ lane.val < 3) ∨ (row.val = 967 ∧ lane.val < 2)) := by
          constructor
          · rintro (⟨v, h1, h2, h3, h4⟩ | h6 | h7)
            · exact Or.inl ⟨v, by omega, h2, h3, h4⟩
            · exact Or.inr (Or.inl h6)
            · exact Or.inr (Or.inr h7)
          · rintro (⟨v, h1, h2, h3, h4⟩ | h6 | h7)
            · by_cases heq : v = k.val
              · subst v; exfalso; exact hhit ⟨h3, h4⟩
              · exact Or.inl ⟨v, by omega, h2, h3, h4⟩
            · exact Or.inr (Or.inl h6)
            · exact Or.inr (Or.inr h7)
        simp only [hiff]
  unfold aspis_statement.pool_v1.pair_tree_hiding.value_aux_cell_is_used
  rw [loop_spec 3 0#usize (by decide) (by decide)]
  apply congrArg ok
  have hx0 : (960 + 2 * 0) ^^^ 12 = 972 := by decide
  have hx1 : (960 + 2 * 1) ^^^ 12 = 974 := by decide
  have hx2 : (960 + 2 * 2) ^^^ 12 = 968 := by decide
  have hiff : ((∃ v : Nat, (0#usize).val ≤ v ∧ v < 3 ∧
        (row.val = 960 + 2 * v ∨ row.val = 960 + 2 * v + 1 ∨ row.val = (960 + 2 * v) ^^^ 12) ∧
        lane.val ≤ 10) ∨ (row.val = 966 ∧ lane.val < 3) ∨ (row.val = 967 ∧ lane.val < 2)) ↔
      (((row.val - 960 < 6 ∨ row.val - 960 = 8 ∨ row.val - 960 = 12 ∨ row.val - 960 = 14) ∧ lane.val ≤ 10) ∨
        (row.val - 960 = 6 ∧ lane.val < 3) ∨ (row.val - 960 = 7 ∧ lane.val < 2)) := by
    constructor
    · rintro (⟨v, _, hv3, hrow, hle⟩ | ⟨h6, h3⟩ | ⟨h7, h2⟩)
      · have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [hx0] at hrow; left; exact ⟨by omega, hle⟩
        · rw [hx1] at hrow; left; exact ⟨by omega, hle⟩
        · rw [hx2] at hrow; left; exact ⟨by omega, hle⟩
      · right; left; omega
      · right; right; omega
    · rintro (⟨hrow, hle⟩ | ⟨h6, h3⟩ | ⟨h7, h2⟩)
      · rcases hrow with hlt6 | h8 | h12 | h14
        · refine Or.inl ⟨(row.val - 960) / 2, Nat.zero_le _, by omega, ?_, hle⟩; omega
        · refine Or.inl ⟨2, Nat.zero_le _, by omega, ?_, hle⟩; right; right; rw [hx2]; omega
        · refine Or.inl ⟨0, Nat.zero_le _, by omega, ?_, hle⟩; right; right; rw [hx0]; omega
        · refine Or.inl ⟨1, Nat.zero_le _, by omega, ?_, hle⟩; right; right; rw [hx1]; omega
      · right; left; omega
      · right; right; omega
  simp only [hiff]

private theorem pair_occupancy_aux_cell_is_used_spec (platform : I1.PlatformWord64)
    (row lane : Usize) (hrlo : 960 ≤ row.val) (hrhi : row.val < 976) (hl : lane.val < 16) :
    aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used row lane =
      ok (decide ((row.val - 960 = 9 ∧ lane.val ≤ 10) ∨ (row.val - 960 = 10 ∧ lane.val < 10))) := by
  unfold aspis_statement.pool_v1.pair_tree_hiding.occupancy_aux_cell_is_used
  have h969 : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = ok 969#usize := by
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW]
    rw [const_960_eq platform, bind_ok]
    rw [add_usize_eq platform 960#usize 9#usize (by decide)]
    congr 1
  have h970 : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = ok 970#usize := by
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW]
    rw [const_960_eq platform, bind_ok]
    rw [add_usize_eq platform 960#usize 10#usize (by decide)]
    congr 1
  have h10b : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok 10#usize := by
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END,
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START]
    rw [add_usize_eq platform 2#usize 8#usize (by decide)]
    congr 1
  have h10a : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN = ok 10#usize := by
    simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_INPUT_SELECTED_SIDE_COLUMN] using h10b
  rw [h969, bind_ok]
  by_cases r9 : row = 969#usize
  · have r9v : row.val = 969 := by rw [r9]; decide
    rw [if_pos r9, h10a, bind_ok]
    by_cases l10 : lane ≤ 10#usize
    · have l10v : lane.val ≤ 10 := l10
      simp [l10, r9v, l10v]
    · have l10v : ¬ lane.val ≤ 10 := l10
      have r10 : row ≠ 970#usize := fun h => by rw [r9] at h; cases h
      simp [l10, h970, r10, r9v, l10v]
  · have r9v : row.val ≠ 969 := fun h => r9 (UScalar.eq_of_val_eq h)
    rw [if_neg r9, h970, bind_ok]
    by_cases r10 : row = 970#usize
    · have r10v : row.val = 970 := by rw [r10]; decide
      rw [if_pos r10, h10b, bind_ok]
      by_cases l10 : lane < 10#usize
      · have l10v : lane.val < 10 := l10
        simp [l10, r9v, r10v, l10v]
      · have l10v : ¬ lane.val < 10 := l10
        simp [l10, r9v, r10v, l10v]
    · have r10v : row.val ≠ 970 := fun h => r10 (UScalar.eq_of_val_eq h)
      have hne9 : row.val - 960 ≠ 9 := by omega
      have hne10 : row.val - 960 ≠ 10 := by omega
      simp [r10, hne9, hne10]

theorem guard_eligible_model (hAny : StdIteratorAnyRangeUsize)
    (platform : I1.PlatformWord64) (row lane : Usize) :
    prover.guard_eligible row lane = ok (decide (PTOP.TraceLinkP.eligible row.val lane.val)) := by
  unfold prover.guard_eligible
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1
    PTOP.TraceLinkP.eligible
  rw [const_1024_eq platform, bind_ok]
  by_cases hr : row ≥ 1024#usize
  · have hrn : ¬ row.val < 1024 := by change 1024 ≤ row.val at hr; omega
    simp [hr, hrn]
  · have hrn : row.val < 1024 := by change ¬ 1024 ≤ row.val at hr; omega
    simp only [hr, ite_false]
    simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS]
    by_cases hl : lane ≥ 16#usize
    · have hln : ¬ lane.val < 16 := by change 16 ≤ lane.val at hl; omega
      simp [hl, hln]
    · have hln : lane.val < 16 := by change ¬ 16 ≤ lane.val at hl; omega
      simp only [hl, ite_false]
      unfold aspis_statement.pool_v1.pair_forest_hiding.forest_poseidon_row
      simp only [aspis_statement.pool_v1.pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
        aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS,
        aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1]
      have h912 : Usize.wrapping_mul 57#usize 16#usize = 912#usize := by
        apply UScalar.eq_of_val_eq
        simpa only [show (57#usize).val = 57 from rfl, show (16#usize).val = 16 from rfl, show (912#usize).val = 912 from rfl] using
          wrap_mul_small platform 57#usize 16#usize (by decide)
      rw [lift, h912, bind_ok]
      by_cases hpos : row < 912#usize
      · have hposn : row.val < 912 := hpos
        simp only [hpos, hposn, ite_true]
        obtain ⟨q, hq, hqv⟩ := query_spec_result (UScalar.rem_spec row (y := 16#usize) (by decide))
        rw [hq, bind_ok]
        have hq_eq : q.val = row.val % 16 := by rw [hqv]; rfl
        have hn14 : row.val ≠ 1014 := by omega
        have hn15 : row.val ≠ 1015 := by omega
        have hn18 : row.val ≠ 1018 := by omega
        simp [hrn, hln, hq_eq, hn14, hn15, hn18]
      · have hposn : ¬ row.val < 912 := hpos
        simp only [hpos, hposn, decide_false, Bool.false_eq_true, ite_false]
        unfold aspis_statement.pool_v1.pair_forest_hiding.forest_aux_cell_is_used
        simp only [const_1008_eq platform, bind_ok, is_partial_bit_cell_spec hAny platform row lane]
        by_cases hfee : (row.val = 1014 ∧ 3 ≤ lane.val ∧ lane.val < 13) ∨
            (row.val = 1015 ∧ 2 ≤ lane.val ∧ lane.val < 16) ∨
            (row.val = 1018 ∧ 10 ≤ lane.val ∧ lane.val < 16)
        · simp [hfee]
        · have hfee_false : decide ((row.val = 1014 ∧ 3 ≤ lane.val ∧ lane.val < 13) ∨
              (row.val = 1015 ∧ 2 ≤ lane.val ∧ True) ∨
              (row.val = 1018 ∧ 10 ≤ lane.val ∧ True)) = false := by
            rw [decide_eq_false_iff_not]; omega
          simp only [hln, hfee_false, Bool.false_eq_true, ite_false, const_912_eq platform, bind_ok, hpos, not_false_eq_true, true_and, hrn]
          by_cases hmid : row < 1008#usize
          · have hmidn : row.val < 1008 := hmid
            simp only [hmid, hmidn, ite_true, forest_path_aux_cell_is_used_spec platform row lane (by omega) hmidn hln, bind_ok]
            apply congrArg ok
            by_cases hmod : row.val % 4 = 2 ∨ (row.val % 4 = 1 ∧ lane.val ≤ 8)
            · rcases hmod with h2 | ⟨h1, h8⟩
              · simp [h2]
              · simp [h1, h8]
            · have h4 : row.val % 4 = 0 ∨ row.val % 4 = 1 ∨ row.val % 4 = 2 ∨ row.val % 4 = 3 := by omega
              by_cases h8 : lane.val ≤ 8
              · rcases h4 with h|h|h|h <;> simp [h, h8] <;> omega
              · rcases h4 with h|h|h|h <;> simp [h, h8] <;> omega
          · have hmidn : ¬ row.val < 1008 := hmid
            simp only [hmid, hmidn, ite_false, aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
            have h48 : Usize.wrapping_mul 3#usize 16#usize = 48#usize := by
              apply UScalar.eq_of_val_eq
              simpa only [show (3#usize).val = 3 from rfl, show (16#usize).val = 16 from rfl, show (48#usize).val = 48 from rfl] using
                wrap_mul_small platform 3#usize 16#usize (by decide)
            rw [lift, h48, bind_ok, lift, bind_ok]
            have htr : (Usize.wrapping_sub row 48#usize).val = row.val - 48 := by
              have h := I2.wrap_sub_small platform row 48#usize (by change 48 ≤ row.val; omega)
              rw [h]; rfl
            set tr := Usize.wrapping_sub row 48#usize
            unfold aspis_statement.pool_v1.pair_tree_hiding.pool_v1_pair_aux_cell_is_relation_used_v1
            simp only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_COLUMNS]
            have hnot864 : ¬ tr < 864#usize := by change ¬ tr.val < 864; omega
            have hnot1024 : ¬ tr ≥ 1024#usize := by change ¬ 1024 ≤ tr.val; omega
            have hnot16 : ¬ lane ≥ 16#usize := hl
            rw [const_864_eq platform, bind_ok, if_neg hnot864, const_1024_eq platform, bind_ok, if_neg hnot1024, if_neg hnot16]
            rw [pair_path_aux_cell_is_used_false platform tr lane (by omega), bind_ok]
            simp only [Bool.false_eq_true, ite_false]
            rw [pair_value_aux_cell_is_used_spec platform tr lane (by omega) (by omega) hln]
            rw [pair_occupancy_aux_cell_is_used_spec platform tr lane (by omega) (by omega) hln]
            have hsub : tr.val - 960 = row.val - 1008 := by omega
            rw [hsub]
            by_cases hv : ((row.val - 1008 < 6 ∨ row.val - 1008 = 8 ∨ row.val - 1008 = 12 ∨ row.val - 1008 = 14) ∧ lane.val ≤ 10) ∨
                (row.val - 1008 = 6 ∧ lane.val < 3) ∨ (row.val - 1008 = 7 ∧ lane.val < 2)
            · simp only [hv, decide_true, ite_true, bind_ok]
              apply congrArg ok
              rw [show decide (¬True) = false from rfl]
              symm; rw [decide_eq_false_iff_not]
              intro ⟨_, h⟩; exact h (by rcases hv with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)))
            · by_cases ho : (row.val - 1008 = 9 ∧ lane.val ≤ 10) ∨ (row.val - 1008 = 10 ∧ lane.val < 10)
              · simp only [hv, ho, decide_false, Bool.false_eq_true, ite_false, decide_true, bind_ok]
                apply congrArg ok
                rw [show decide (¬True) = false from rfl]
                symm; rw [decide_eq_false_iff_not]
                intro ⟨_, h⟩; exact h (Or.inr (Or.inr (Or.inr True.intro)))
              · simp only [hv, ho, decide_false, Bool.false_eq_true, ite_false, bind_ok]
                apply congrArg ok
                rw [show decide (¬False) = true from rfl]
                symm; rw [decide_eq_true_iff]
                refine ⟨?_, ?_⟩
                · rintro (h1 | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
                  · exact hfee (Or.inl h1)
                  · exact hfee (Or.inr (Or.inl ⟨h1, h2, hln⟩))
                  · exact hfee (Or.inr (Or.inr ⟨h1, h2, hln⟩))
                · rintro (h1 | h2 | h3 | h4)
                  · exact hv (Or.inl h1)
                  · exact hv (Or.inr (Or.inl h2))
                  · exact hv (Or.inr (Or.inr h3))
                  · exact h4

#print axioms eligible_scalar_eq
#print axioms guard_eligible_model
end PTOP.R2L.C
end
