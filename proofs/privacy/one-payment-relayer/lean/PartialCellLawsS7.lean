import ReturnTools

/-! Row S7-4 as library laws.  `is_partial_bit_cell base row column` is `(0..30).any(|bit|
partial_bit_cell(base, bit) == (row, column))`.  The translation leaves two standard-library
functions opaque: `Iterator::any` (on `Range<usize>`) and tuple `PartialEq::eq`.  This module states
their documented behaviour as two named hypotheses (new INSTANCES of existing rows; nothing is
adopted by being stated, no axiom is added) and PROVES from them, with the proved totality of
`partial_bit_cell`, that `is_partial_bit_cell` answers true at the cell of every bit below 30.

* `AspisContracts.CoreIteratorAny.rangeUsizeProver`: instance of row `CoreIteratorAny` (existing
  instance `chunksExactU8`, AspisX1, contracts/CoreIteratorAny_chunksExactU8.lean) at the client
  emission's `Range<usize>`, for any `FnMut` closure whose calls on the range return the predicate.
* `AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`: equality of `(usize, usize)` tuples
  is value equality (same shape as `poolOptionU64Eq18`, `Option<u64>` equality); the nearest existing
  equality row. -/
set_option autoImplicit false
noncomputable section
namespace ProverAspis
open Aeneas Aeneas.Std

def _root_.AspisContracts.CoreIteratorAny.rangeUsizeProver : Prop :=
  ∀ {F : Type} (ops : core.ops.function.FnMut F Usize Bool) (f : F) (lo hi : Usize)
      (predicate : Nat → Bool),
    (∀ i : Usize, lo.val ≤ i.val → i.val < hi.val → ops.call_mut f i = .ok (predicate i.val, f)) →
    ∃ next, core.iter.traits.iterator.Iterator.any.default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) ops
      { start := lo, «end» := hi } f =
      .ok ((List.range' lo.val (hi.val - lo.val)).any predicate, next)
end ProverAspis

namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false

/-- `partial_bit_cell` is total (wrapping arithmetic only). -/
theorem partial_bit_cell_total (base bit : Usize) :
    ∃ p, fee_conservation.partial_bit_cell base bit = ok p := by
  unfold fee_conservation.partial_bit_cell
  split_ifs <;> simp [lift]

/-- The consequence used by the column-agreement chain (formerly the assumption of row S7-4). -/
def IsPartialBitCellTrueS7 : Prop :=
  ∀ (base row column bit : Usize), bit.val < 30 →
    fee_conservation.partial_bit_cell base bit = ok (row,column) →
    fee_conservation.is_partial_bit_cell base row column = ok true

theorem is_partial_bit_cell_true
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver) :
    IsPartialBitCellTrueS7 := by
  classical
  intro base row column bit hbit hcell
  let pred : Nat → Bool := fun k =>
    decide (∃ i : Usize, i.val = k ∧ fee_conservation.partial_bit_cell base i = ok (row, column))
  have h0 : (0#usize).val = 0 := by scalar_tac
  have h30 : (30#usize).val = 30 := by scalar_tac
  have hcall : ∀ i : Usize, (0#usize).val ≤ i.val → i.val < (30#usize).val →
      fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        ((base, row, column) : fee_conservation.is_partial_bit_cell.closure) i =
        .ok (pred i.val, ((base, row, column) : fee_conservation.is_partial_bit_cell.closure)) := by
    intro i _ _
    obtain ⟨⟨cell_row, cell_column⟩, hp⟩ := partial_bit_cell_total base i
    have e : fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
        ((base, row, column) : fee_conservation.is_partial_bit_cell.closure) i =
        (do let (cr, cc) ← fee_conservation.partial_bit_cell base i
            if cr = row then ok (decide (cc = column), ((base, row, column) : fee_conservation.is_partial_bit_cell.closure))
            else ok (false, ((base, row, column) : fee_conservation.is_partial_bit_cell.closure))) := rfl
    rw [e, hp]
    simp only [bind_ok]
    change (if cell_row = row
            then ok (decide (cell_column = column), ((base, row, column) : fee_conservation.is_partial_bit_cell.closure))
            else ok (false, ((base, row, column) : fee_conservation.is_partial_bit_cell.closure))) =
           .ok (pred i.val, ((base, row, column) : fee_conservation.is_partial_bit_cell.closure))
    have hpred : (if cell_row = row then decide (cell_column = column) else false) = pred i.val := by
      simp only [pred]
      by_cases hcr : cell_row = row
      · subst hcr
        simp only [ite_true]
        apply Bool.decide_congr
        constructor
        · intro hcc; subst hcc; exact ⟨i, rfl, hp⟩
        · rintro ⟨j, hj, hjc⟩
          have : j = i := UScalar.eq_of_val_eq hj
          subst this
          rw [hp] at hjc
          exact (Prod.mk.inj (Result.ok_injective hjc)).2
      · simp only [hcr, ite_false]
        symm
        rw [decide_eq_false_iff_not]
        rintro ⟨j, hj, hjc⟩
        have : j = i := UScalar.eq_of_val_eq hj
        subst this
        rw [hp] at hjc
        exact hcr (Prod.mk.inj (Result.ok_injective hjc)).1
    by_cases hcr : cell_row = row
    · simp only [hcr, ite_true] at hpred ⊢
      rw [hpred]
    · simp only [hcr, ite_false] at hpred ⊢
      rw [hpred]
  obtain ⟨next, hany⟩ := anyR
    fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool
    ((base, row, column) : fee_conservation.is_partial_bit_cell.closure) 0#usize 30#usize pred hcall
  unfold fee_conservation.is_partial_bit_cell
  rw [hany]
  have hp : pred bit.val = true := by
    simp only [pred, decide_eq_true_eq]
    exact ⟨bit, rfl, hcell⟩
  have hmem : bit.val ∈ List.range' (0#usize).val ((30#usize).val - (0#usize).val) := by
    rw [h0, h30, List.mem_range'_1]
    omega
  have hany' := List.any_eq_true.mpr ⟨bit.val, hmem, hp⟩
  simp only [bind_ok]
  rw [hany']
  rfl

#print axioms is_partial_bit_cell_true
end I2
end
