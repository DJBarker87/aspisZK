import CompilerRowScheduleZ26
noncomputable section
namespace I3
set_option linter.unusedSimpArgs false

theorem memPT26 (n : Nat) (h : n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) :
    n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (n = 27 ∧ true = true) := by
  rcases h with h | h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))]

theorem memW26 (n : Nat) (h : n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30) :
    n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (n = 27 ∧ false = true) := by
  rcases h with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]

theorem notePT26 (n : Nat) (h : n = 1 ∨ n = 30 ∨ n = 27) : n = 1 ∨ n = 30 ∨ (n = 27 ∧ true = true) := by
  rcases h with h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨h, rfl⟩)]

theorem noteW26 (n : Nat) (h : n = 1 ∨ n = 30) : n = 1 ∨ n = 30 ∨ (n = 27 ∧ false = true) := by
  rcases h with h | h
  exacts [Or.inl h, Or.inr (Or.inl h)]

theorem twoPT26 (n : Nat) (h : n = 3 ∨ n = 32 ∨ n = 29) : I2.TwoSet26 true n := by
  rcases h with h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨rfl, h⟩)]

theorem twoW26 (n : Nat) (h : n = 3 ∨ n = 32) : I2.TwoSet26 false n := by
  rcases h with h | h
  exacts [Or.inl h, Or.inr (Or.inl h)]

theorem eightPT26 (n : Nat) (h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28) :
    I2.EightSet26 true n := by
  rcases h with h | h | h | h | h | h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl h⟩)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr h⟩))))))]

theorem eightW26 (n : Nat) (h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31) :
    I2.EightSet26 false n := by
  rcases h with h | h | h | h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))]

end I3
