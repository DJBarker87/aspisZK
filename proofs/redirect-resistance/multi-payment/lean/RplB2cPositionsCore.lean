import RplB2cFrontierCore
set_option autoImplicit false
noncomputable section
namespace ManySpend.Rpl.B2c
open AspisRR.BlitzB2cW2
variable {D : Type}

theorem partial_positions (xs : List Nat) (labels : Nat → Nat → D) (n k : Nat) :
    ∀ j ∈ Opening.positions (buildPartial labels (occupied xs) n k), k*2^n+j ∈ xs := by
  induction n generalizing k with
  | zero =>
    intro j hj
    by_cases h : occupied xs 0 k = true
    · simp only [buildPartial, h, if_true, Opening.positions, List.mem_singleton] at hj
      subst j
      obtain ⟨z,hz,eq⟩ : ∃ z ∈ xs, z = k := by simpa [occupied] using h
      simpa [eq] using hz
    · simp [buildPartial, h, Opening.positions] at hj
  | succ n ih =>
    intro j hj
    by_cases h : occupied xs (n+1) k = true
    · simp only [buildPartial, h, if_true, Opening.positions, List.mem_append] at hj
      rcases hj with hl | hr
      · have hz := ih (2*k) j hl
        convert hz using 1 <;> simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
        have hz := ih (2*k+1) i hi
        convert hz using 1 <;> simp [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc,
          Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
    · simp [buildPartial, h, Opening.positions] at hj

theorem two_subtrees_positions (xs : List Nat) (labels : Nat → Nat → D)
    (n : Nat) (root : D) :
    ∀ j ∈ Opening.positions (.branch root (buildPartial labels (occupied xs) n 0)
      (buildPartial labels (occupied xs) n 1)), j ∈ xs := by
  intro j hj
  rcases List.mem_append.mp hj with hl | hr
  · simpa using partial_positions xs labels n 0 j hl
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    simpa using partial_positions xs labels n 1 i hi

/-- The list may repeat positions; only nonemptiness and the range matter. -/
theorem root_occupied (xs : List Nat) (n : Nat) (nonempty : xs ≠ [])
    (bound : ∀ j ∈ xs, j < 2^n) : occupied xs n 0 = true := by
  classical
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil xs nonempty
  simp only [occupied, decide_eq_true_eq]
  exact ⟨j,hj,Nat.div_eq_of_lt (bound j hj)⟩

#print axioms partial_positions
#print axioms two_subtrees_positions
#print axioms root_occupied
end ManySpend.Rpl.B2c
