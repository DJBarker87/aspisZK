import AspisRR272Cut

set_option autoImplicit false
namespace AspisRR.Round272
open AspisRR.Round228 AspisRR.Round243

theorem cut_ends (bs : List KBlk) (hne : cut bs ≠ []) :
    ∃ pre b, cut bs = pre ++ [b] ∧ KBlk.isSub b = true := by
  induction bs with
  | nil => exact False.elim (hne rfl)
  | cons b rest ih =>
    by_cases h : (rest.filter KBlk.isSub).isEmpty = true
    · simp only [cut, h, ite_true] at hne ⊢
      cases hb : KBlk.isSub b
      · simp [hb] at hne
      · exact ⟨[], b, by simp only [hb, ↓reduceIte, List.nil_append], hb⟩
    · simp only [cut, h, ite_false] at hne ⊢
      have hr : cut rest ≠ [] := by
        intro he
        have hf := cut_filter rest
        rw [he] at hf
        simp only [List.filter_nil] at hf
        apply h
        rw [← hf]
        rfl
      obtain ⟨pre, x, hx, hsub⟩ := ih hr
      exact ⟨b :: pre, x, congrArg (List.cons b) hx, hsub⟩

#print axioms cut_ends
end AspisRR.Round272
