import AspisRR273Reuse

set_option autoImplicit false
namespace AspisRR.Round273
open AspisRR.Round228 AspisRR.Round272

/-- Sum a contribution at each submission, parameterized by its preceding blocks. -/
def prefixScore (f : List KBlk → KBlk → Nat) (pre bs : List KBlk) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => (if KBlk.isSub b then f pre b else 0) + prefixScore f (pre ++ [b]) rest

theorem prefixScore_no_sub (f : List KBlk → KBlk → Nat) (pre tail : List KBlk)
    (ht : tail.filter KBlk.isSub = []) : prefixScore f pre tail = 0 := by
  induction tail generalizing pre with
  | nil => rfl
  | cons b rest ih =>
    have hb : KBlk.isSub b = false := by
      cases h : KBlk.isSub b <;> simp [h] at ht ⊢
    have hr : rest.filter KBlk.isSub = [] := by simpa [hb] using ht
    simp only [prefixScore, hb, Bool.false_eq_true, ite_false, Nat.zero_add]
    exact ih _ hr

theorem prefixScore_append_no_sub (f : List KBlk → KBlk → Nat)
    (pre bs tail : List KBlk) (ht : tail.filter KBlk.isSub = []) :
    prefixScore f pre (bs ++ tail) = prefixScore f pre bs := by
  induction bs generalizing pre with
  | nil => simpa [prefixScore] using prefixScore_no_sub f pre tail ht
  | cons b rest ih =>
    simp only [List.cons_append, prefixScore]
    rw [ih]

theorem prefixScore_cut (f : List KBlk → KBlk → Nat) (bs : List KBlk) :
    prefixScore f [] bs = prefixScore f [] (cut bs) := by
  obtain ⟨tail, h, ht⟩ := cut_tail bs
  calc
    prefixScore f [] bs = prefixScore f [] (cut bs ++ tail) := congrArg (prefixScore f []) h
    _ = prefixScore f [] (cut bs) := prefixScore_append_no_sub f [] (cut bs) tail ht

#print axioms prefixScore_no_sub
#print axioms prefixScore_append_no_sub
#print axioms prefixScore_cut
end AspisRR.Round273
