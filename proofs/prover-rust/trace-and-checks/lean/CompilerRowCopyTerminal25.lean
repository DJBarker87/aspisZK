import CompilerRowCopyModel25
import CompilerRowBoolean22
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- The terminal's four endpoint arrays at a Boolean row `r0`: the value of slot `j` is the sum over the
links whose endpoint lies on row `r0` and slot `j` of `tag + pattern`, the weight the sum of the link
weights (all four statements by induction over the folded `COPY_LINKS`). -/
theorem copy_fold_eval25 (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0 < 1024)
    (hp : ∀ i, i < 10 → (point i).eval x = if (r0 / 2^(9-i)) % 2 = 0 then 0 else 1)
    (pattern : Nat → Polynomial QM31Exact) (append : U64) (variant : CopyVariant) :
    ∀ k, k ≤ 136 → ∀ j, j < 2 →
      (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) pattern append variant k).pv j).eval x =
        ∑ i ∈ Finset.range k, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j then
          baseToQ (absM31 (copyLinks[i]!).tag) + (pattern (copyLinks[i]!).producer.pattern.val).eval x else 0) ∧
      (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) pattern append variant k).pw j).eval x =
        ∑ i ∈ Finset.range k, if (copyLinks[i]!).producer.row.val = r0 ∧ (copyLinks[i]!).producer.slot.val = j then
          copyLinkWeight (copyLinks[i]!) append variant else 0) ∧
      (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) pattern append variant k).cv j).eval x =
        ∑ i ∈ Finset.range k, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j then
          baseToQ (absM31 (copyLinks[i]!).tag) + (pattern (copyLinks[i]!).consumer.pattern.val).eval x else 0) ∧
      (((copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point) pattern append variant k).cw j).eval x =
        ∑ i ∈ Finset.range k, if (copyLinks[i]!).consumer.row.val = r0 ∧ (copyLinks[i]!).consumer.slot.val = j then
          copyLinkWeight (copyLinks[i]!) append variant else 0) := by
  intro k
  induction k with
  | zero =>
    intro _ j _
    rw [copyFoldPolynomial_zero]
    simp [zeroCopyPolyState]
  | succ k ih =>
    intro hk j hj
    obtain ⟨ih1,ih2,ih3,ih4⟩ := ih (by omega) j hj
    rw [copyFoldPolynomial_succ]
    have selp : (rowSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
        (core.convert.num.FromUsizeU16.from (copyLinks[k]!).producer.row)).eval x =
        if (copyLinks[k]!).producer.row.val = r0 then 1 else 0 := by
      rw [rowSelector_boolean point x r0 hr0 hp,core.convert.num.FromUsizeU16.from_val_eq]
    have selc : (rowSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
        (core.convert.num.FromUsizeU16.from (copyLinks[k]!).consumer.row)).eval x =
        if (copyLinks[k]!).consumer.row.val = r0 then 1 else 0 := by
      rw [rowSelector_boolean point x r0 hr0 hp,core.convert.num.FromUsizeU16.from_val_eq]
    have ps : (core.convert.num.FromUsizeU8.from (copyLinks[k]!).producer.slot).val = (copyLinks[k]!).producer.slot.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    have cs : (core.convert.num.FromUsizeU8.from (copyLinks[k]!).consumer.slot).val = (copyLinks[k]!).consumer.slot.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    have pp : (core.convert.num.FromUsizeU8.from (copyLinks[k]!).producer.pattern).val = (copyLinks[k]!).producer.pattern.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    have cp : (core.convert.num.FromUsizeU8.from (copyLinks[k]!).consumer.pattern).val = (copyLinks[k]!).consumer.pattern.val :=
      core.convert.num.FromUsizeU8.from_val_eq _
    simp only [Finset.sum_range_succ]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [copyStepPolynomial,hj,↓reduceIte,endpointValuePolynomial,ps,pp]
      by_cases h1 : j = (copyLinks[k]!).producer.slot.val
      · rw [if_pos h1,eval_add,eval_mul,eval_add,eval_C,selp,ih1]
        by_cases h2 : (copyLinks[k]!).producer.row.val = r0
        · simp [h1,h2]
        · simp [h1,h2]
      · rw [if_neg h1,ih1]
        have hn : ¬ ((copyLinks[k]!).producer.row.val = r0 ∧ (copyLinks[k]!).producer.slot.val = j) := fun h => h1 h.2.symm
        rw [if_neg hn,add_zero]
    · simp only [copyStepPolynomial,hj,↓reduceIte,endpointWeightPolynomial,ps]
      by_cases h1 : j = (copyLinks[k]!).producer.slot.val
      · rw [if_pos h1,eval_add,eval_mul,eval_C,selp,ih2]
        by_cases h2 : (copyLinks[k]!).producer.row.val = r0
        · simp [h1,h2]
        · simp [h1,h2]
      · rw [if_neg h1,ih2]
        have hn : ¬ ((copyLinks[k]!).producer.row.val = r0 ∧ (copyLinks[k]!).producer.slot.val = j) := fun h => h1 h.2.symm
        rw [if_neg hn,add_zero]
    · simp only [copyStepPolynomial,hj,↓reduceIte,endpointValuePolynomial,cs,cp]
      by_cases h1 : j = (copyLinks[k]!).consumer.slot.val
      · rw [if_pos h1,eval_add,eval_mul,eval_add,eval_C,selc,ih3]
        by_cases h2 : (copyLinks[k]!).consumer.row.val = r0
        · simp [h1,h2]
        · simp [h1,h2]
      · rw [if_neg h1,ih3]
        have hn : ¬ ((copyLinks[k]!).consumer.row.val = r0 ∧ (copyLinks[k]!).consumer.slot.val = j) := fun h => h1 h.2.symm
        rw [if_neg hn,add_zero]
    · simp only [copyStepPolynomial,hj,↓reduceIte,endpointWeightPolynomial,cs]
      by_cases h1 : j = (copyLinks[k]!).consumer.slot.val
      · rw [if_pos h1,eval_add,eval_mul,eval_C,selc,ih4]
        by_cases h2 : (copyLinks[k]!).consumer.row.val = r0
        · simp [h1,h2]
        · simp [h1,h2]
      · rw [if_neg h1,ih4]
        have hn : ¬ ((copyLinks[k]!).consumer.row.val = r0 ∧ (copyLinks[k]!).consumer.slot.val = j) := fun h => h1 h.2.symm
        rw [if_neg hn,add_zero]

#print axioms copy_fold_eval25
end I3
