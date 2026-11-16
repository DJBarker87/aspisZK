import AspisSecondCoefficientAllocation

namespace AspisRefine
open Aeneas Aeneas.Std

/-- Bind inversion at an emitted pair-pattern continuation, without unfolding
any source computation in its components. -/
theorem second_pair_bind_eq_ok_iff {α β γ : Type} (m : Result (α × β))
    (f : α → β → Result γ) (z : γ) :
    (do let (a,b) ← m; f a b) = .ok z ↔
      ∃ a b, m = .ok (a,b) ∧ f a b = .ok z := by
  simp only [bind_tc_eq]
  rw [second_bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨a,b⟩,hm,hf⟩
    exact ⟨a,b,hm,hf⟩
  · rintro ⟨a,b,hm,hf⟩
    exact ⟨(a,b),hm,hf⟩

/-- The analogous triple-pattern continuation used by second_fold. -/
theorem second_triple_bind_eq_ok_iff {α β γ δ : Type} (m : Result (α × β × γ))
    (f : α → β → γ → Result δ) (z : δ) :
    (do let (a,b,c) ← m; f a b c) = .ok z ↔
      ∃ a b c, m = .ok (a,b,c) ∧ f a b c = .ok z := by
  simp only [bind_tc_eq]
  rw [second_bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩,hm,hf⟩
    exact ⟨a,b,c,hm,hf⟩
  · rintro ⟨a,b,c,hm,hf⟩
    exact ⟨(a,b,c),hm,hf⟩

/-- Direct Std.bind form emitted by Aeneas, whose tuple continuation is a
pure destructuring let rather than a typeclass-do match. -/
theorem second_pair_bind_std_eq_ok_iff {α β γ : Type} (m : Result (α × β))
    (f : α → β → Result γ) (z : γ) :
    Aeneas.Std.bind m (fun p => let (a,b) := p; f a b) = .ok z ↔
      ∃ a b, m = .ok (a,b) ∧ f a b = .ok z := by
  rw [second_bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨a,b⟩,hm,hf⟩
    exact ⟨a,b,hm,hf⟩
  · rintro ⟨a,b,hm,hf⟩
    exact ⟨(a,b),hm,hf⟩

theorem second_triple_bind_std_eq_ok_iff {α β γ δ : Type} (m : Result (α × β × γ))
    (f : α → β → γ → Result δ) (z : δ) :
    Aeneas.Std.bind m (fun p => let (a,b,c) := p; f a b c) = .ok z ↔
      ∃ a b c, m = .ok (a,b,c) ∧ f a b c = .ok z := by
  rw [second_bind_eq_ok_iff]
  constructor
  · rintro ⟨⟨a,b,c⟩,hm,hf⟩
    exact ⟨a,b,c,hm,hf⟩
  · rintro ⟨a,b,c,hm,hf⟩
    exact ⟨(a,b,c),hm,hf⟩

#print axioms second_pair_bind_std_eq_ok_iff
#print axioms second_triple_bind_std_eq_ok_iff

#print axioms second_pair_bind_eq_ok_iff
#print axioms second_triple_bind_eq_ok_iff
end AspisRefine
