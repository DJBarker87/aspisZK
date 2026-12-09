import AspisHonestCopyHelper
import R0P.LaneMap
import R0P.LogUpChain
import R0P.CopyRegistry

/-! W2, part 1: helper column 26 as the Rust prover writes it, at the run's own lam and chi, and
its two sums.

Rust source (codex/demo-relayer-20261201 at ca8ecf2f3c4, under crates/):
* aspis-statement/src/pool_v1/pair_forest_semantic_oracle.rs `build_pool_v1_pair_forest_copy_helper_v1`
  calls logup.rs `build_copy_logup_helper`: on EVERY row the value is the producer fractions minus
  the consumer fractions of that row's slots, a zero-weight slot skipped. A copy-inactive row has
  no endpoint, so its value is 0 (`rowHelper_inactive` below).
* aspis-prover/src/state_only_hiding.rs `build_mask_material_for_layout`: the dependent row is
  `first_inactive_row` of the pair-forest active rows, which is row 0 (`row0_inactive`; the Rust
  table pair_forest_copy_terminal_constants.rs `ACTIVE_ROW_MASKS` and R0P `copyActiveRowMasks`
  are the same 64 numbers, entry 0 = 6144). `sample_mask_h1_padding_row` draws one value per
  inactive row other than row 0 and leaves every other row 0 (`drawnPad`);
  `balance_qm31_copy_inactive` then writes `0 - sum` of the other inactive rows into row 0
  (`balancePad`). `samplePad draws` is that output, for any draw values.
* `apply_h1_padding_mask_for_active` refuses (`TraceShape`, mapped to `Error::Public`) unless the
  padding is zero on active rows and sums to zero on inactive rows, then adds it row by row.
* host_semantic.rs `build_with_helper_mode` refuses unless `state_only_copy_helper_sum` (the sum of
  all 1024 rows of the padded helper) is zero.

`ProverPad pad` is exactly the set of paddings the sampler can produce (`samplePad_prover`,
`samplePad_of_prover`). For every such pad:
* column 26 of `withHelper` is the Rust H1 `rowHelper + pad` on every row (`col26_rust`);
* the inactive sum is zero (`inactive_sum_zero`, `A_H1inactive`), so the apply check passes;
* the total is zero given `CopyLinkBalance` (`total_sum_zero`, `A_H1`), so the host sum check
  passes. The total uses no pole premise: the cancellation is termwise between identical terms
  (re-indexing argument of R0Z.HelperSum, branch 6af2f8d9632
  docs/research/v8-r0-zk-20261009/lean/R0Z/HelperSum.lean, copied here because R0Z is not in this
  lane's environment).

Model scope: lam, chi, the trace and the padding are over one field `K`; the Rust values are QM31.
Nothing here identifies the Rust row list `pool_v1_pair_forest_copy_active_rows_v1` with
`CopyActiveRow` beyond the equal mask constants, nor the Rust slot assignment (arity counter)
with the registry's `slot` fields (W7). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestHelperW2
open R0P R0P.Sumcheck AspisRefine.HonestCopyHelper

/-- Row 0 is copy-inactive: the first entry of the active-row mask table is 6144, bit 0 clear.
So the Rust `first_inactive_row` is row 0. -/
theorem row0_inactive : ¬ CopyActiveRow (0 : Fin 1024) := by decide

attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K]

/-- `sample_mask_h1_padding_row`: a draw on an inactive row other than the dependent row 0,
zero (no draw) elsewhere. -/
def drawnPad (draws : Fin 1024 → K) (r : Fin 1024) : K :=
  if ¬ CopyActiveRow r ∧ r ≠ 0 then draws r else 0

/-- `balance_qm31_copy_inactive` with dependent row 0: row 0 becomes `0 - sum` of the other
inactive rows, every other row unchanged. -/
def balancePad (table : Fin 1024 → K) (r : Fin 1024) : K :=
  if r = 0 then 0 - ∑ j ∈ copyInactiveRows.erase 0, table j else table r

/-- The H1 padding the prover samples, for draw values `draws`. -/
def samplePad (draws : Fin 1024 → K) : Fin 1024 → K := balancePad (drawnPad draws)

/-- The paddings the sampler can produce: zero on active rows, row 0 balancing the other
inactive rows. -/
def ProverPad (pad : Fin 1024 → K) : Prop :=
  (∀ r, CopyActiveRow r → pad r = 0) ∧ pad 0 = -(∑ j ∈ copyInactiveRows.erase 0, pad j)

theorem ne_zero_of_active {r : Fin 1024} (hr : CopyActiveRow r) : r ≠ 0 := by
  rintro rfl
  exact row0_inactive hr

theorem mem_erase_inactive {j : Fin 1024} (hj : j ∈ copyInactiveRows.erase 0) :
    ¬ CopyActiveRow j ∧ j ≠ 0 := by
  rw [Finset.mem_erase] at hj
  exact ⟨(Finset.mem_filter.mp hj.2).2, hj.1⟩

theorem zero_mem_inactive : (0 : Fin 1024) ∈ copyInactiveRows :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, row0_inactive⟩

/-- Every sampled padding is a prover padding. -/
theorem samplePad_prover (draws : Fin 1024 → K) : ProverPad (samplePad draws) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [samplePad, balancePad, if_neg (ne_zero_of_active hr), drawnPad]
    rw [if_neg (fun h => h.1 hr)]
  · have hs : (∑ j ∈ copyInactiveRows.erase 0, samplePad draws j) =
        ∑ j ∈ copyInactiveRows.erase 0, drawnPad draws j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [samplePad, balancePad, if_neg (mem_erase_inactive hj).2]
    rw [hs]
    show balancePad (drawnPad draws) 0 = _
    unfold balancePad
    rw [if_pos rfl, zero_sub]

/-- Every prover padding is what the sampler outputs when the draws are the padding itself, so
`ProverPad` is exactly the set of producible paddings. -/
theorem samplePad_of_prover {pad : Fin 1024 → K} (hp : ProverPad pad) : samplePad pad = pad := by
  funext r
  have hdraw : ∀ j ∈ copyInactiveRows.erase 0, drawnPad pad j = pad j := by
    intro j hj
    simp only [drawnPad, if_pos (mem_erase_inactive hj)]
  by_cases h0 : r = 0
  · subst h0
    simp only [samplePad, balancePad, if_pos rfl, Finset.sum_congr rfl hdraw, zero_sub]
    exact hp.2.symm
  · simp only [samplePad, balancePad, if_neg h0, drawnPad]
    by_cases ha : CopyActiveRow r
    · rw [if_neg (fun h => h.1 ha), hp.1 r ha]
    · rw [if_pos ⟨ha, h0⟩]

/-- The prover padding sums to zero over the copy-inactive rows. -/
theorem pad_inactive_sum {pad : Fin 1024 → K} (hp : ProverPad pad) :
    ∑ r ∈ copyInactiveRows, pad r = 0 := by
  rw [← Finset.add_sum_erase _ _ zero_mem_inactive, hp.2, neg_add_cancel]

/-- The prover padding sums to zero over all rows. -/
theorem pad_total_sum {pad : Fin 1024 → K} (hp : ProverPad pad) : ∑ r, pad r = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ CopyActiveRow]
  have ha : ∑ r ∈ Finset.univ.filter CopyActiveRow, pad r = 0 :=
    Finset.sum_eq_zero (fun r hr => hp.1 r (Finset.mem_filter.mp hr).2)
  rw [ha, zero_add]
  exact pad_inactive_sum hp

/-- The two checks of `apply_h1_padding_mask_for_active` pass for every prover padding. -/
theorem apply_check (pad : Fin 1024 → K) (hp : ProverPad pad) :
    (∀ r, CopyActiveRow r → pad r = 0) ∧ ∑ r ∈ copyInactiveRows, pad r = 0 :=
  ⟨hp.1, pad_inactive_sum hp⟩

/-! ### The helper -/

/-- A copy-inactive row carries no endpoint, so every slot weight there is zero. -/
theorem rowWeights_inactive (pub : Public K) (b : Fin 1024) (hb : ¬ CopyActiveRow b)
    (e : CopyLink → CopyEndpoint) (he : e = CopyLink.producer ∨ e = CopyLink.consumer)
    (s : Fin 2) : copyRowWeights pub b e s = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨link, hl, rfl⟩ := List.mem_map.mp hx
  have hact := copyLinks_endpoints_active link hl
  rw [if_neg]
  rintro ⟨hrow, _⟩
  apply hb
  rcases he with rfl | rfl
  · rw [← hrow]; exact hact.1
  · rw [← hrow]; exact hact.2

/-- `build_copy_logup_helper` writes 0 on a copy-inactive row. -/
theorem rowHelper_inactive (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024)
    (hb : ¬ CopyActiveRow b) : rowHelper pub lam chi A b = 0 := by
  unfold rowHelper
  rw [rowWeights_inactive pub b hb _ (Or.inl rfl) 0, rowWeights_inactive pub b hb _ (Or.inl rfl) 1,
    rowWeights_inactive pub b hb _ (Or.inr rfl) 0, rowWeights_inactive pub b hb _ (Or.inr rfl) 1]
  simp only [zero_div, sub_zero, add_zero]

/-- Column 26 of `withHelper` on an active row. -/
theorem col26_active (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (b : Fin 1024) (hb : CopyActiveRow b) :
    withHelper pub lam chi pad A 26 b = rowHelper pub lam chi A b := by
  simp only [withHelper, Fin.isValue, if_pos hb]
  rfl

/-- Column 26 of `withHelper` on an inactive row. -/
theorem col26_inactive (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (b : Fin 1024) (hb : ¬ CopyActiveRow b) : withHelper pub lam chi pad A 26 b = pad b := by
  simp only [withHelper, Fin.isValue, if_neg hb]
  rfl

/-- For every prover padding, column 26 of `withHelper` is the Rust H1: the builder's value on
every row plus the padding (`add_qm31_rows`). -/
theorem col26_rust (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (b : Fin 1024) :
    withHelper pub lam chi pad A 26 b = rowHelper pub lam chi A b + pad b := by
  by_cases hb : CopyActiveRow b
  · rw [col26_active pub lam chi pad A b hb, hp.1 b hb, add_zero]
  · rw [col26_inactive pub lam chi pad A b hb, rowHelper_inactive pub lam chi A b hb, zero_add]

/-! ### Re-indexing (after R0Z.HelperSum) -/

/-- The sum, over a list, of the entries keyed at (row r, slot s). -/
def slotSum {α : Type} (L : List α) (row : α → Fin 1024) (slot : α → Fin 2) (g : α → K)
    (r : Fin 1024) (s : Fin 2) : K :=
  (L.map (fun l => if row l = r ∧ slot l = s then g l else 0)).sum

theorem slotSum_cons {α : Type} (a : α) (L : List α) (row : α → Fin 1024) (slot : α → Fin 2)
    (g : α → K) (r : Fin 1024) (s : Fin 2) :
    slotSum (a :: L) row slot g r s =
      (if row a = r ∧ slot a = s then g a else 0) + slotSum L row slot g r s := by
  unfold slotSum
  rw [List.map_cons, List.sum_cons]

theorem slotSum_eq_zero {α : Type} (a : α) (L : List α) (row : α → Fin 1024)
    (slot : α → Fin 2) (g : α → K)
    (hn : (row a, slot a) ∉ L.map (fun l => (row l, slot l))) :
    slotSum L row slot g (row a) (slot a) = 0 := by
  unfold slotSum
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  have hne : ¬ (row l = row a ∧ slot l = slot a) := by
    rintro ⟨h1, h2⟩
    exact hn (List.mem_map.2 ⟨l, hl, Prod.ext h1 h2⟩)
  exact if_neg hne

theorem sum_single_slot {α : Type} (a : α) (row : α → Fin 1024) (slot : α → Fin 2) (c : K) :
    ∑ r : Fin 1024, ∑ s : Fin 2, (if row a = r ∧ slot a = s then c else 0) = c := by
  rw [Finset.sum_eq_single (row a), Finset.sum_eq_single (slot a)]
  · exact if_pos ⟨rfl, rfl⟩
  · intro s _ hs
    exact if_neg (fun h => hs h.2.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    exact Finset.sum_eq_zero (fun s _ => if_neg (fun h => hr h.1.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- With distinct (row, slot) keys, the row-slot sum of `(chi - value)⁻¹ * weight` is the list
sum of the same expression per entry. -/
theorem sum_slots {α : Type} (L : List α) (row : α → Fin 1024) (slot : α → Fin 2)
    (v w : α → K) (chi : K) (hn : (L.map (fun l => (row l, slot l))).Nodup) :
    ∑ r : Fin 1024, ∑ s : Fin 2,
        (chi - slotSum L row slot v r s)⁻¹ * slotSum L row slot w r s =
      (L.map (fun l => (chi - v l)⁻¹ * w l)).sum := by
  induction L with
  | nil => simp only [slotSum, List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    have key : ∀ (r : Fin 1024) (s : Fin 2),
        (chi - slotSum (a :: L) row slot v r s)⁻¹ * slotSum (a :: L) row slot w r s =
          (chi - slotSum L row slot v r s)⁻¹ * slotSum L row slot w r s +
            if row a = r ∧ slot a = s then (chi - v a)⁻¹ * w a else 0 := by
      intro r s
      rw [slotSum_cons, slotSum_cons]
      by_cases hc : row a = r ∧ slot a = s
      · obtain ⟨rfl, rfl⟩ := hc
        rw [slotSum_eq_zero a L row slot v hn.1, slotSum_eq_zero a L row slot w hn.1]
        simp only [and_self, ↓reduceIte, add_zero, sub_zero, mul_zero, zero_add]
      · simp only [if_neg hc, zero_add, add_zero]
    simp only [key, Finset.sum_add_distrib, ih hn.2, List.map_cons, List.sum_cons,
      sum_single_slot]
    exact add_comm _ _

/-- `rowHelper` in slot-catalogue form. -/
theorem rowHelper_slots (pub : Public K) (lam chi : K) (A : Trace K) (b : Fin 1024) :
    rowHelper pub lam chi A b =
      (∑ s : Fin 2,
        (chi - slotSum copyLinks (fun l => l.producer.row) (fun l => l.producer.slot)
          (fun l => copyTupleValue lam (copyEndpointTuple A l.tag l.producer)) b s)⁻¹ *
        slotSum copyLinks (fun l => l.producer.row) (fun l => l.producer.slot)
          (fun l => copyLinkWeight l pub.nextPairIndex pub.variant) b s) -
      ∑ s : Fin 2,
        (chi - slotSum copyLinks (fun l => l.consumer.row) (fun l => l.consumer.slot)
          (fun l => copyTupleValue lam (copyEndpointTuple A l.tag l.consumer)) b s)⁻¹ *
        slotSum copyLinks (fun l => l.consumer.row) (fun l => l.consumer.slot)
          (fun l => copyLinkWeight l pub.nextPairIndex pub.variant) b s := by
  change rowHelper pub lam chi A b =
    (∑ s : Fin 2, (chi - copyRowValues A lam b CopyLink.producer s)⁻¹ *
        copyRowWeights pub b CopyLink.producer s) -
      ∑ s : Fin 2, (chi - copyRowValues A lam b CopyLink.consumer s)⁻¹ *
        copyRowWeights pub b CopyLink.consumer s
  unfold rowHelper
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [div_eq_mul_inv]
  ring

/-- The helper sums to zero over all 1024 rows for every trace with `CopyLinkBalance`, at every
lam and chi. No pole premise: both terms of a link are identical expressions. -/
theorem sum_rowHelper_zero (pub : Public K) (A : Trace K) (hbal : CopyLinkBalance pub A)
    (lam chi : K) : ∑ b, rowHelper pub lam chi A b = 0 := by
  simp only [rowHelper_slots, Finset.sum_sub_distrib]
  rw [sum_slots copyLinks (fun l => l.producer.row) (fun l => l.producer.slot)
      (fun l => copyTupleValue lam (copyEndpointTuple A l.tag l.producer))
      (fun l => copyLinkWeight l pub.nextPairIndex pub.variant) chi copy_producer_slots_nodup,
    sum_slots copyLinks (fun l => l.consumer.row) (fun l => l.consumer.slot)
      (fun l => copyTupleValue lam (copyEndpointTuple A l.tag l.consumer))
      (fun l => copyLinkWeight l pub.nextPairIndex pub.variant) chi copy_consumer_slots_nodup,
    sub_eq_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro link hl
  by_cases hw : copyLinkWeight (K := K) link pub.nextPairIndex pub.variant = 0
  · simp only [hw, mul_zero]
  · have h := hbal link hl hw
    change copyEndpointTuple A link.tag link.producer =
      copyEndpointTuple A link.tag link.consumer at h
    simp only [h]

/-! ### The two sums of column 26 -/

/-- Inactive sum of column 26 is zero for every prover padding. -/
theorem inactive_sum_zero (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) : ∑ r ∈ copyInactiveRows, withHelper pub lam chi pad A 26 r = 0 := by
  have h : ∀ r ∈ copyInactiveRows, withHelper pub lam chi pad A 26 r = pad r :=
    fun r hr => col26_inactive pub lam chi pad A r (Finset.mem_filter.mp hr).2
  exact (Finset.sum_congr rfl h).trans (pad_inactive_sum hp)

/-- Total sum of column 26 is zero for every prover padding and every balanced trace. -/
theorem total_sum_zero (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (hbal : CopyLinkBalance pub A) :
    ∑ r, withHelper pub lam chi pad A 26 r = 0 := by
  simp only [col26_rust pub lam chi pad A hp, Finset.sum_add_distrib,
    sum_rowHelper_zero pub A hbal lam chi, pad_total_sum hp, add_zero]

/-- Active sum of column 26 is zero (the active part of ArithHelper (b)). -/
theorem active_sum_zero (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (hbal : CopyLinkBalance pub A) :
    ∑ r ∈ Finset.univ.filter CopyActiveRow, withHelper pub lam chi pad A 26 r = 0 := by
  have h := total_sum_zero pub lam chi pad A hp hbal
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ CopyActiveRow] at h
  have hi := inactive_sum_zero pub lam chi pad A hp
  simp only [copyInactiveRows] at hi
  rw [hi, add_zero] at h
  exact h

/-- `A_H1` of ArithTerminal.originalTotal_zero, in its Boolean-cube form. -/
theorem A_H1 (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (hbal : CopyLinkBalance pub A) :
    bsumB 10 (fun b => withHelper pub lam chi pad A 26 (rowOf b)) = 0 := by
  rw [lane_h1_sum]
  exact total_sum_zero pub lam chi pad A hp hbal

/-- `A_H1inactive` of ArithTerminal.originalTotal_zero, in its Boolean-cube form. -/
theorem A_H1inactive (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) :
    bsumB 10 (fun b => (1 - copyActiveLiteral (copySelectors (rowSel (rowOf b)))) *
      withHelper pub lam chi pad A 26 (rowOf b)) = 0 := by
  rw [lane_inactive_sum]
  exact inactive_sum_zero pub lam chi pad A hp

/-- The host's `state_only_copy_helper_sum` check passes for every prover padding of a balanced
trace (the padded H1 is `rowHelper + pad` on every row, total zero). -/
theorem host_sum_check (pub : Public K) (lam chi : K) (pad : Fin 1024 → K) (A : Trace K)
    (hp : ProverPad pad) (hbal : CopyLinkBalance pub A) :
    ∑ r, (rowHelper pub lam chi A r + pad r) = 0 := by
  rw [← total_sum_zero pub lam chi pad A hp hbal]
  exact Finset.sum_congr rfl (fun r _ => (col26_rust pub lam chi pad A hp r).symm)

#print axioms row0_inactive
#print axioms samplePad_prover
#print axioms samplePad_of_prover
#print axioms pad_inactive_sum
#print axioms pad_total_sum
#print axioms apply_check
#print axioms rowHelper_inactive
#print axioms col26_rust
#print axioms sum_slots
#print axioms rowHelper_slots
#print axioms sum_rowHelper_zero
#print axioms inactive_sum_zero
#print axioms total_sum_zero
#print axioms active_sum_zero
#print axioms A_H1
#print axioms A_H1inactive
#print axioms host_sum_check
end AspisRefine.HonestHelperW2
