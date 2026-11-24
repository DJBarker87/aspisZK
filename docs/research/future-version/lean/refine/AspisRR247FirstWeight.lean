import AspisRR245Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round247
open AspisRR.Round227 AspisRR.Round245

/-- An identified first occurrence contributes its own weight to the score;
    subsequent occurrences of that address have zero count. -/
theorem first_weight_and_later_zero {A E : Type} [DecidableEq A]
    (addr : E → A) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e)
    (pre : List E) (e : E) (post : List E)
    (fresh : addr e ∉ pre.map addr) :
    w e ≤ fscore addr w [] (pre ++ e :: post) ∧
    fcount addr (addr e) (pre.reverse.map addr) [e] = 1 ∧
    fcount addr (addr e) ((pre ++ [e]).reverse.map addr) post = 0 := by
  have fresh' : addr e ∉ pre.reverse.map addr := by simpa using fresh
  have hp := fscore_nonneg addr w hw pre []
  have hs := fscore_nonneg addr w hw post (addr e :: pre.reverse.map addr)
  constructor
  · rw [fscore_append]
    simp only [List.append_nil, fscore, if_neg fresh']
    linarith
  constructor
  · apply fcount_eq_one_of_mem
    · exact fresh'
    · simp
  · apply fcount_zero_of_seen
    simp

#print axioms first_weight_and_later_zero
end AspisRR.Round247
end
