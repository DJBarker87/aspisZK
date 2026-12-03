import Mathlib.Data.List.Basic
set_option autoImplicit false
namespace AspisRR.BlitzB2c
noncomputable section
variable {A : Type}

def firstWhere (P : A → Prop) [DecidablePred P] : List A → Nat
  | [] => 0
  | a :: xs => if P a then 0 else firstWhere P xs + 1

theorem firstWhere_absent (P : A → Prop) [DecidablePred P] (xs : List A) :
    ∀ a ∈ xs.take (firstWhere P xs), ¬ P a := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    by_cases hb : P b
    · simp [firstWhere, hb]
    · simp only [firstWhere, if_neg hb, List.take_succ_cons, List.mem_cons]
      intro a ha
      rcases ha with rfl | ha
      · exact hb
      · exact ih a ha

theorem firstWhere_hit (P : A → Prop) [DecidablePred P] (xs : List A)
    (existsP : ∃ a ∈ xs, P a) :
    ∃ a, xs[firstWhere P xs]? = some a ∧ P a := by
  induction xs with
  | nil => simpa using existsP
  | cons b xs ih =>
    by_cases hb : P b
    · exact ⟨b, by simp [firstWhere, hb], hb⟩
    · have rest : ∃ a ∈ xs, P a := by
        obtain ⟨a, ha, hp⟩ := existsP
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (hb hp).elim
        · exact ⟨a, ha, hp⟩
      obtain ⟨a, atA, hp⟩ := ih rest
      exact ⟨a, by simpa only [firstWhere, if_neg hb, List.getElem?_cons_succ] using atA, hp⟩

#check @firstWhere_absent
#print axioms firstWhere_absent
#check @firstWhere_hit
#print axioms firstWhere_hit
end
end AspisRR.BlitzB2c
