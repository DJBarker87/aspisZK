import AspisRR272Events

set_option autoImplicit false
namespace AspisRR.Round272
open AspisRR.Round228 AspisRR.Round243

/-- Appending blocks does not erase a previously witnessed reuse event. -/
theorem reusedK_append (bs tail : List KBlk) (i : Nat) :
    ReusedK bs i → ReusedK (bs ++ tail) i := by
  rintro ⟨pre, post, L, V, inp, ok, eq, hi, p, hp, k, hk, w, hw, hr⟩
  exact ⟨pre, post ++ tail, L, V, inp, ok, by simp only [eq, List.append_assoc, List.cons_append],
    hi, p, hp, k, hk, w, hw, hr⟩

/-- In particular, reuse witnessed on the cut persists in the full run. -/
theorem reusedK_cut_to_full (bs : List KBlk) (i : Nat) :
    ReusedK (cut bs) i → ReusedK bs i := by
  obtain ⟨tail, h, _⟩ := cut_tail bs
  intro hr
  have ho := reusedK_append (cut bs) tail i hr
  exact h.symm ▸ ho

#print axioms reusedK_append
#print axioms reusedK_cut_to_full
end AspisRR.Round272
