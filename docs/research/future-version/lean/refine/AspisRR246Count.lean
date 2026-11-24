import AspisRR245Count

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round246
open AspisRR.Round227 AspisRR.Round245

/-- A first read in an earlier segment is charged there exactly once, and a later
segment is not charged for the same address. -/
theorem earlier_segment_owns_charge {A E : Type} [DecidableEq A]
    (addr : E → A) (a : A) (pre earlier between current : List E)
    (fresh : a ∉ pre.map addr) (present : a ∈ earlier.map addr) :
    fcount addr a (pre.reverse.map addr) earlier = 1 ∧
    fcount addr a ((pre ++ earlier ++ between).reverse.map addr) current = 0 := by
  constructor
  · apply fcount_eq_one_of_mem
    · simpa using fresh
    · exact present
  · apply fcount_zero_of_seen
    simp only [List.map_reverse, List.mem_reverse, List.map_append, List.mem_append]
    exact Or.inl (Or.inr present)

/-- A present unseen address contributes at least its minimum entry weight. -/
theorem fscore_ge_weight_of_mem {A E : Type} [DecidableEq A]
    (addr : E → A) (w : E → ℚ) (a : A) (c : ℚ)
    (hw : ∀ e, 0 ≤ w e) (L : List E) :
    ∀ seen : List A, a ∉ seen → a ∈ L.map addr →
      (∀ e ∈ L, addr e = a → c ≤ w e) → c ≤ fscore addr w seen L := by
  induction L with
  | nil => simp
  | cons e es ih =>
    intro seen fresh present bound
    simp only [List.map_cons, List.mem_cons] at present
    simp only [fscore]
    by_cases eq : addr e = a
    · have unseen : addr e ∉ seen := by simpa [eq] using fresh
      rw [if_neg unseen]
      have h := fscore_nonneg addr w hw es (addr e :: seen)
      have he := bound e (by simp) eq
      linarith
    · have fresh' : a ∉ addr e :: seen := by simp [Ne.symm eq, fresh]
      have mem' : a ∈ es.map addr := present.resolve_left (Ne.symm eq)
      have h := ih (addr e :: seen) fresh' mem' (by
        intro x hx hxa
        exact bound x (List.mem_cons_of_mem _ hx) hxa)
      split <;> linarith [hw e]

#print axioms earlier_segment_owns_charge
#print axioms fscore_ge_weight_of_mem
end AspisRR.Round246
end
