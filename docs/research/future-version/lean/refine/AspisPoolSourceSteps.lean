import AspisX2.Funs

namespace AspisRefine.Pool
open Aeneas Aeneas.Std

/-- Successful monadic composition has a successful predecessor. -/
theorem bind_ok_inv {α β : Type} (p : Result α) (f : α → Result β) (b : β)
    (h : Aeneas.Std.bind p f = .ok b) : ∃ a, p = .ok a ∧ f a = .ok b := by
  cases p using Result.cases with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

#print axioms bind_ok_inv
end AspisRefine.Pool
