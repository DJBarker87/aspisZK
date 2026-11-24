import AspisRR228Score

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round245
open AspisRR.Round227

/-- A present, previously unseen address is charged exactly once. -/
theorem fcount_eq_one_of_mem {A E : Type} [DecidableEq A]
    (addr : E → A) (a : A) (L : List E) :
    ∀ seen : List A, a ∉ seen → a ∈ L.map addr → fcount addr a seen L = 1 := by
  induction L with
  | nil => simp
  | cons e es ih =>
    intro seen unseen mem
    simp only [List.map_cons, List.mem_cons] at mem
    simp only [fcount]
    by_cases eq : addr e = a
    · have fresh : addr e ∉ seen := by simpa [eq] using unseen
      rw [if_pos ⟨eq, fresh⟩, fcount_zero_of_seen addr a es (addr e :: seen) (by simp [eq])]
    · rw [if_neg (by simp [eq])]
      have unseen' : a ∉ addr e :: seen := by simp [eq, unseen, Ne.symm eq]
      have mem' : a ∈ es.map addr := mem.resolve_left (Ne.symm eq)
      simpa using ih (addr e :: seen) unseen' mem'

#print axioms fcount_eq_one_of_mem
end AspisRR.Round245
end
