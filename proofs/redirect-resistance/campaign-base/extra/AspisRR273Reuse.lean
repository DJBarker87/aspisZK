import AspisRR272Reuse

set_option autoImplicit false
namespace AspisRR.Round273
open AspisRR.Round228 AspisRR.Round243 AspisRR.Round272

/-- A selected submission cannot lie in a submission-free suffix. -/
theorem selected_before_tail (bs tail pre post : List KBlk) (b : KBlk)
    (ht : tail.filter KBlk.isSub = []) (hb : KBlk.isSub b = true)
    (he : bs ++ tail = pre ++ b :: post) :
    ∃ rest, bs = pre ++ b :: rest := by
  induction bs generalizing pre with
  | nil =>
    simp only [List.nil_append] at he
    have hm : b ∈ tail := by rw [he]; simp
    have hf : b ∈ tail.filter KBlk.isSub := List.mem_filter.mpr ⟨hm, hb⟩
    rw [ht] at hf
    simp at hf
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      exact ⟨xs, rfl⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨rest, hr⟩ := ih ys he
      exact ⟨rest, congrArg (List.cons x) hr⟩

theorem reusedK_full_to_cut (bs : List KBlk) (i : Nat) :
    ReusedK bs i → ReusedK (cut bs) i := by
  obtain ⟨tail, hbs, ht⟩ := cut_tail bs
  rintro ⟨pre, post, L, V, inp, ok, he, hi, p, hp, k, hk, w, hw, hr⟩
  have hh : cut bs ++ tail = pre ++ KBlk.sub L inp ok V :: post := hbs.symm.trans he
  obtain ⟨rest, hrest⟩ := selected_before_tail (cut bs) tail pre post _ ht rfl hh
  exact ⟨pre, rest, L, V, inp, ok, hrest, hi, p, hp, k, hk, w, hw, hr⟩

theorem reusedK_cut_iff (bs : List KBlk) (i : Nat) :
    ReusedK (cut bs) i ↔ ReusedK bs i :=
  ⟨reusedK_cut_to_full bs i, reusedK_full_to_cut bs i⟩

#print axioms selected_before_tail
#print axioms reusedK_full_to_cut
#print axioms reusedK_cut_iff
end AspisRR.Round273
