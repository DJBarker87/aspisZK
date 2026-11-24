import AspisRR243Honest

set_option autoImplicit false
namespace AspisRR.Round272
open AspisRR.Round228

/-- Retain precisely the blocks through the last submission, preserving submission order. -/
def cut (bs : List KBlk) : List KBlk :=
  match bs with
  | [] => []
  | b :: rest =>
    if (rest.filter KBlk.isSub).isEmpty then
      if KBlk.isSub b then [b] else []
    else b :: cut rest

theorem cut_nil : cut [] = [] := rfl

theorem cut_filter (bs : List KBlk) :
    (cut bs).filter KBlk.isSub = bs.filter KBlk.isSub := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [cut]
    split
    · rename_i h
      have hz : rest.filter KBlk.isSub = [] := List.isEmpty_iff.mp h
      cases hb : KBlk.isSub b <;> simp [hb, hz]
    · cases hb : KBlk.isSub b <;> simp only [List.filter_cons, hb, Bool.false_eq_true, ite_false, ite_true, ih]

theorem cut_no_sub (bs : List KBlk) (h : bs.filter KBlk.isSub = []) : cut bs = [] := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    have hb : KBlk.isSub b = false := by
      cases e : KBlk.isSub b <;> simp [e] at h ⊢
    have hr : rest.filter KBlk.isSub = [] := by simpa [hb] using h
    simp [cut, hb, hr]

theorem cut_tail (bs : List KBlk) :
    ∃ tail, bs = cut bs ++ tail ∧ tail.filter KBlk.isSub = [] := by
  induction bs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons b rest ih =>
    simp only [cut]
    split
    · rename_i h
      have hz : rest.filter KBlk.isSub = [] := List.isEmpty_iff.mp h
      cases hb : KBlk.isSub b
      · exact ⟨b :: rest, by simp [hb], by simp [hb, hz]⟩
      · exact ⟨rest, by simp [hb], hz⟩
    · obtain ⟨tail, he, ht⟩ := ih
      exact ⟨tail, congrArg (List.cons b) he, ht⟩

#print axioms cut_no_sub
#print axioms cut_tail
#print axioms cut_nil
#print axioms cut_filter
end AspisRR.Round272
