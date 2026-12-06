import SatCloseBank
import SatCloseTree

/-! Route C small bank facts at the auxiliary payment bank: consistency, asset,
occupancy, value range, path, schedule and node-zero rows. Each is a Nat
statement about the exported cells, checked by one bounded `decide +kernel`,
then transported to the bank words through `bank_cells`. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- The exported cell at column i and physical row r, read through the row tree. -/
@[irreducible] def cell (i r : Nat) : Nat := treeCell i r

theorem val_bank (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    (I2.bankWord9 bankCompilation i r).val = cell i r := by
  rw [bank_cells i r hi hr, cell_tree i r hi hr, cell]

theorem abs_bank (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    absM31 (I2.bankWord9 bankCompilation i r) = ((cell i r : Nat) : M31Exact) := by
  change ((I2.bankWord9 bankCompilation i r).val : M31Exact) = _
  rw [val_bank i r hi hr]
#print axioms abs_bank

theorem bank_eq (i r : Nat) (hi : i < 16) (hr : r < 1024) (y : Std.U32) (h : cell i r = y.val) :
    I2.bankWord9 bankCompilation i r = y :=
  UScalar.eq_of_val_eq (by rw [val_bank i r hi hr]; exact h)

theorem bank_eq_bank (i r j s : Nat) (hi : i < 16) (hr : r < 1024) (hj : j < 16) (hs : s < 1024)
    (h : cell i r = cell j s) : I2.bankWord9 bankCompilation i r = I2.bankWord9 bankCompilation j s :=
  UScalar.eq_of_val_eq (by rw [val_bank i r hi hr, val_bank j s hj hs]; exact h)

/-! Cons and asset. -/

/-- v2: the fee enters the second value lane: 50000 = 49963 + 37 (fee 37 of the real payment). -/
theorem cons_nat : cell 0 1014 = cell 1 1014 + cell 2 1014 ∧ cell 0 1015 = cell 1 1015 + 37 := by
  decide +kernel
#print axioms cons_nat

theorem fee_abs : absM31 PTOP.Satisfier.Payment.semanticPublic.fee_amount = ((37 : Nat) : M31Exact) := by
  change ((PTOP.Satisfier.Payment.semanticPublic.fee_amount).val : M31Exact) = _
  rw [PTOP.Satisfier.Payment.semantic_fee]

theorem cons_fact :
    absM31 (I2.bankWord9 bankCompilation 0 1014) - absM31 (I2.bankWord9 bankCompilation 1 1014) -
      absM31 (I2.bankWord9 bankCompilation 2 1014) = 0 ∧
    absM31 (I2.bankWord9 bankCompilation 0 1015) - absM31 (I2.bankWord9 bankCompilation 1 1015) -
      absM31 PTOP.Satisfier.Payment.semanticPublic.fee_amount = 0 := by
  rw [abs_bank 0 1014 (by decide) (by decide), abs_bank 1 1014 (by decide) (by decide),
    abs_bank 2 1014 (by decide) (by decide), abs_bank 0 1015 (by decide) (by decide),
    abs_bank 1 1015 (by decide) (by decide), fee_abs, cons_nat.1, cons_nat.2]
  constructor
  · push_cast
    ring
  · push_cast
    ring

theorem asset_nat : cell 1 44 = 77 ∧ cell 1 508 = 77 ∧ cell 1 460 = 77 := by
  decide +kernel
#print axioms asset_nat

theorem asset_fact : I2.AssetBank26 bankCompilation true PTOP.Satisfier.Payment.semanticPublic.asset_id := by
  have ha : PTOP.Satisfier.Payment.semanticPublic.asset_id = 77#u32 := rfl
  rw [ha]
  refine ⟨bank_eq 1 44 (by decide) (by decide) _ asset_nat.1,
    bank_eq 1 508 (by decide) (by decide) _ asset_nat.2.1,
    fun _ => bank_eq 1 460 (by decide) (by decide) _ asset_nat.2.2⟩

/-! Occupancy rows. -/

theorem occRow_congr (N M : Nat → Nat) (h : ∀ j, j < 10 → N j = M j) (hm : OccRow27 M) : OccRow27 N := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  have e0 := h 0 (by decide)
  have e1 := h 1 (by decide)
  have e9 := h 9 (by decide)
  refine ⟨fun j hj => (h j hj) ▸ h1 j hj, ?_, ?_, ?_, ?_⟩
  · rw [e0]; exact h2
  · rw [e0, e1, e9]; exact h3
  · rw [e0, e1]; exact h4
  · intro hz k hk
    rw [h (2 + k) (by omega)]
    exact h5 (e0 ▸ hz) k hk

theorem occ_nat : OccRow27 (fun j => cell j 1017) ∧ (cell 10 1017 = 0 ∨ cell 0 1017 = 1) ∧
    OccRow27 (fun j => cell j 1018) ∧ cell 0 1018 = 1 := by
  unfold OccRow27
  decide +kernel
#print axioms occ_nat

theorem occ_fact : OccBank27 bankCompilation true := by
  obtain ⟨o1, o2, o3, o4⟩ := occ_nat
  refine ⟨occRow_congr _ _ (fun j hj => val_bank j 1017 (by omega) (by decide)) o1, ?_,
    occRow_congr _ _ (fun j hj => val_bank j 1018 (by omega) (by decide)) o3, ?_⟩
  · rw [val_bank 10 1017 (by decide) (by decide), val_bank 0 1017 (by decide) (by decide)]
    exact o2
  · rw [val_bank 0 1018 (by decide) (by decide)]
    exact o4

/-! Value range rows. -/

theorem range_nat (j : Nat) (hj : j < 3) :
    (∀ i, i < 10 → cell i (1008 + 2*j) ≤ 1) ∧ (∀ i, i < 10 → cell i (1008 + (2*j+1)) ≤ 1) ∧
    (∀ i, i < 10 → cell i (1008 + ((2*j) ^^^ 12)) ≤ 1) ∧
    cell 10 (1008 + 2*j) = (∑ i ∈ Finset.range 10, cell i (1008 + 2*j) * 2^i) +
      (∑ i ∈ Finset.range 10, cell i (1008 + (2*j+1)) * 2^i) * 2^10 +
      (∑ i ∈ Finset.range 10, cell i (1008 + ((2*j) ^^^ 12)) * 2^i) * 2^20 ∧
    cell 10 (1008 + (2*j+1)) = 0 ∧ cell 10 (1008 + ((2*j) ^^^ 12)) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
#print axioms range_nat

theorem bool_sq (x : Nat) (h : x ≤ 1) : ((x : M31Exact)) * (x : M31Exact) - (x : M31Exact) = 0 := by
  rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp

theorem sum_abs (r : Nat) (hr : r < 1024) :
    (∑ i ∈ Finset.range 10, absM31 (I2.bankWord9 bankCompilation i r) * 2^i) =
      ∑ i ∈ Finset.range 10, ((cell i r : Nat) : M31Exact) * 2^i :=
  Finset.sum_congr rfl (fun i hi => by rw [abs_bank i r (by simp at hi; omega) hr])

theorem range_fact (j : Nat) (hj : j < 3) : I2.ValueRangeRows22 bankCompilation j := by
  obtain ⟨b0, b1, b2, rec, z1, z2⟩ := range_nat j hj
  have x12 : (2*j) ^^^ 12 < 16 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide
  have ab : ∀ i r, i < 16 → r < 1024 → absM31 (I2.bankWord9 bankCompilation i r) = ((cell i r : Nat) : M31Exact) :=
    abs_bank
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [ab i _ (by omega) (by omega)]; exact bool_sq _ (b0 i hi)
  · rw [ab i _ (by omega) (by omega)]; exact bool_sq _ (b1 i hi)
  · rw [ab i _ (by omega) (by omega)]; exact bool_sq _ (b2 i hi)
  · rw [ab 10 _ (by decide) (by omega)]
    rw [sum_abs (1008 + 2*j) (by omega), sum_abs (1008 + (2*j+1)) (by omega),
      sum_abs (1008 + ((2*j) ^^^ 12)) (by omega)]
    rw [rec]
    push_cast
    ring
  · rw [ab 10 _ (by decide) (by omega), z1]; simp
  · rw [ab 10 _ (by decide) (by omega), z2]; simp

/-! Path rows. -/

theorem path_nat : ∀ l, l < 24 →
    cell 0 (912 + I2.pathRow l) ≤ 1 ∧
    (cell 0 (912 + I2.pathRow l) = 0 → ∀ k, k < 8 → cell k (912 + I2.pathRow l + 1) = cell (1 + k) (912 + I2.pathRow l)) ∧
    (cell 0 (912 + I2.pathRow l) = 1 → ∀ k, k < 8 →
      cell (8 + k) (912 + I2.pathRow l + 1) = cell (1 + k) (912 + I2.pathRow l)) := by
  unfold I2.pathRow
  decide +kernel
#print axioms path_nat

theorem path_fact : I2.PathBank26 bankCompilation := by
  intro l hl
  have hr : I2.pathRow l ≤ 93 := by unfold I2.pathRow; omega
  obtain ⟨p0, p1, p2⟩ := path_nat l hl
  refine ⟨?_, fun h0 k hk => ?_, fun h1 k hk => ?_⟩
  · rw [val_bank 0 _ (by decide) (by omega)]; exact p0
  · have h := congrArg UScalar.val h0
    rw [val_bank 0 _ (by decide) (by omega)] at h
    exact bank_eq_bank _ _ _ _ (by omega) (by omega) (by omega) (by omega) (p1 h k hk)
  · have h := congrArg UScalar.val h1
    rw [val_bank 0 _ (by decide) (by omega)] at h
    exact bank_eq_bank _ _ _ _ (by omega) (by omega) (by omega) (by omega) (p2 h k hk)

/-! Schedule rows. -/

theorem pre_nat (n : Nat) (D L : Std.U32) (h : I2.FirstSpec26 true n D L) :
    ∀ k, k < 16 → cell k (16 * n) = (if k = 8 then D else if k = 9 then L else 0#u32).val := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · decide +kernel
  · rcases hn with rfl | rfl | ⟨rfl, _⟩ <;> decide +kernel
  · decide +kernel

theorem eight_nat (n : Nat) (h : I2.EightSet26 true n) : ∀ k, k < 16 → 8 ≤ k → cell k (16 * n + 12) = 0 := by
  unfold I2.EightSet26 at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, rfl | rfl⟩ <;> decide +kernel

theorem two_nat (n : Nat) (h : I2.TwoSet26 true n) : ∀ k, k < 16 → 2 ≤ k → cell k (16 * n + 12) = 0 := by
  unfold I2.TwoSet26 at h
  rcases h with rfl | rfl | ⟨_, rfl⟩ <;> decide +kernel

theorem first_small (n : Nat) (D L : Std.U32) (h : I2.FirstSpec26 true n D L) : n ≤ 30 := by
  rcases h with ⟨rfl, _⟩ | ⟨hn, _⟩ | ⟨rfl, _⟩ <;> omega

theorem sched_fact : I2.SchedBank26 bankCompilation true := by
  refine ⟨fun n D L h k hk => ?_, fun h => absurd h (by decide), fun n h k h8 hk => ?_, fun n h k h2 hk => ?_⟩
  · have hn := first_small n D L h
    exact bank_eq k (16 * n) hk (by omega) _ (pre_nat n D L h k hk)
  · have hn : n ≤ 31 := by unfold I2.EightSet26 at h; omega
    exact bank_eq k (16 * n + 12) hk (by omega) _ (eight_nat n h k hk h8)
  · have hn : n ≤ 32 := by unfold I2.TwoSet26 at h; omega
    exact bank_eq k (16 * n + 12) hk (by omega) _ (two_nat n h k hk h2)

/-! Node-zero rows, through the retained range-contains row. -/

theorem node_kind_range (std : I2.StdRangeInclusiveContains) (h : Usize)
    (hk : aspis_statement.pool_v1.pair_forest_copy_builder.node_kind h = ok true) :
    (4 ≤ h.val ∧ h.val ≤ 24) ∨ (33 ≤ h.val ∧ h.val ≤ 56) := by
  have incl : ∀ lo hi x : Usize,
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
        core.cmp.PartialOrdUsize ⟨lo, hi, false⟩ x = ok (decide (lo ≤ x ∧ x ≤ hi)) := fun lo hi x => by
    simpa only [core.ops.range.RangeInclusive.new, bind_ok] using std lo hi x
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.node_kind at hk
  simp only [core.ops.range.RangeInclusive.new, bind_ok, incl] at hk
  by_cases h1 : (4#usize ≤ h ∧ h ≤ 24#usize)
  · exact Or.inl ⟨h1.1, h1.2⟩
  · right
    simp at hk
    have hk' := hk (fun a => by
      by_contra hc
      exact h1 ⟨a, Nat.le_of_not_lt hc⟩)
    exact ⟨hk'.1, hk'.2⟩

theorem node_nat : ∀ n, n < 57 → ((4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) →
    (∀ k, k < 8 → cell k (16 * n) = 0) ∧ (∀ k, k < 16 → 8 ≤ k → cell k (16 * n + 12) = 0) := by
  decide +kernel
#print axioms node_nat

theorem nz_fact (std : I2.StdRangeInclusiveContains) : I2.NodeZeroRows25 bankCompilation := by
  intro n hn hk
  have hr := node_kind_range std (I2.usizen9 n) hk
  have hv : (I2.usizen9 n).val = n := by
    simp [I2.usizen9, Nat.mod_eq_of_lt (show n < 65536 by omega)]
  rw [hv] at hr
  obtain ⟨z0, z1⟩ := node_nat n hn hr
  exact ⟨fun k hk => by rw [val_bank k (16 * n) (by omega) (by omega)]; exact z0 k hk,
    fun k h8 hk => by rw [val_bank k (16 * n + 12) (by omega) (by omega)]; exact z1 k hk h8⟩

/-! v2 partial-range block: the 30 bits of the partial value (rows 1014, 1015, 1018). -/

theorem partial_nat :
    (∀ b, b < 30 → cell (I2.PartialWriterValueS7Core.cellOf b).2 (I2.PartialWriterValueS7Core.cellOf b).1 ≤ 1) ∧
    cell 2 1014 = ∑ b ∈ Finset.range 30,
      cell (I2.PartialWriterValueS7Core.cellOf b).2 (I2.PartialWriterValueS7Core.cellOf b).1 * 2 ^ b := by
  decide +kernel
#print axioms partial_nat

theorem partial_fact : I2.PartialRows22 bankCompilation := by
  have hb : ∀ b, b < 30 → absM31 (I2.partialBitWord bankCompilation b) =
      ((cell (I2.PartialWriterValueS7Core.cellOf b).2 (I2.PartialWriterValueS7Core.cellOf b).1 : Nat) : M31Exact) := by
    intro b hb
    have hcell : (I2.PartialWriterValueS7Core.cellOf b).1 < 1024 ∧ (I2.PartialWriterValueS7Core.cellOf b).2 < 16 := by
      unfold I2.PartialWriterValueS7Core.cellOf; split_ifs <;> omega
    exact abs_bank _ _ hcell.2 hcell.1
  refine ⟨fun b hbb => ?_, ?_⟩
  · rw [hb b hbb]; exact bool_sq _ (partial_nat.1 b hbb)
  · rw [abs_bank 2 1014 (by decide) (by decide),
      Finset.sum_congr rfl (fun b hbb => by rw [hb b (Finset.mem_range.mp hbb)]), partial_nat.2]
    push_cast
    ring

#print axioms cons_fact
#print axioms partial_fact
#print axioms asset_fact
#print axioms occ_fact
#print axioms range_fact
#print axioms path_fact
#print axioms sched_fact
#print axioms nz_fact
end PTOP.Satisfier.Close
end
