import AspisRR252Link
import AspisRR218Paid

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round253
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- A union over the distinct addresses in a trace, without submission multiplicity. -/
theorem address_union_indicator {A : Type} [DecidableEq A] (addresses : List A) (hit : A → Prop) :
    indicator (∃ a ∈ addresses, hit a) ≤
      ∑ a ∈ addresses.toFinset, indicator (hit a) := by
  by_cases h : ∃ a ∈ addresses, hit a
  · obtain ⟨a, ha, hh⟩ := h
    rw [indicator, if_pos ⟨a, ha, hh⟩]
    have hn : ∀ b ∈ addresses.toFinset, (0 : ℚ) ≤ indicator (hit b) := by
      intro b _
      unfold indicator
      split <;> norm_num
    have hs := Finset.single_le_sum hn (List.mem_toFinset.mpr ha)
    simpa [indicator, hh] using hs
  · rw [indicator, if_neg h]
    apply Finset.sum_nonneg
    intro a _
    unfold indicator
    split <;> norm_num

#print axioms address_union_indicator
end AspisRR.Round253
end
