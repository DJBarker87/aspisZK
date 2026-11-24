import AspisRR273Score

set_option autoImplicit false
namespace AspisRR.Round274
open AspisRR.Round228 AspisRR.Round272

/-- A rational-valued contribution at each submission, using its preceding blocks. -/
def prefixScoreQ (f : List KBlk → KBlk → ℚ) (pre bs : List KBlk) : ℚ :=
  match bs with
  | [] => 0
  | b :: rest => (if KBlk.isSub b then f pre b else 0) + prefixScoreQ f (pre ++ [b]) rest

theorem prefixScoreQ_no_sub (f : List KBlk → KBlk → ℚ) (pre tail : List KBlk)
    (ht : tail.filter KBlk.isSub = []) : prefixScoreQ f pre tail = 0 := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b rest ih =>
    have hb : KBlk.isSub b = false := by
      cases h : KBlk.isSub b <;> simp [h] at ht ⊢
    have hr : rest.filter KBlk.isSub = [] := by simpa [hb] using ht
    simp only [prefixScoreQ, hb, Bool.false_eq_true, ite_false, zero_add]
    exact ih _ hr

theorem prefixScoreQ_append_no_sub (f : List KBlk → KBlk → ℚ)
    (pre bs tail : List KBlk) (ht : tail.filter KBlk.isSub = []) :
    prefixScoreQ f pre (bs ++ tail) = prefixScoreQ f pre bs := by
  induction bs generalizing pre with
  | nil => simpa [prefixScoreQ] using prefixScoreQ_no_sub f pre tail ht
  | cons b rest ih =>
    simp only [List.cons_append, prefixScoreQ]
    rw [ih]

theorem prefixScoreQ_cut (f : List KBlk → KBlk → ℚ) (bs : List KBlk) :
    prefixScoreQ f [] bs = prefixScoreQ f [] (cut bs) := by
  obtain ⟨tail, h, ht⟩ := cut_tail bs
  calc
    prefixScoreQ f [] bs = prefixScoreQ f [] (cut bs ++ tail) := congrArg (prefixScoreQ f []) h
    _ = prefixScoreQ f [] (cut bs) := prefixScoreQ_append_no_sub f [] (cut bs) tail ht

#print axioms prefixScoreQ_no_sub
#print axioms prefixScoreQ_append_no_sub
#print axioms prefixScoreQ_cut
end AspisRR.Round274
