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
/- Focused source-plumbing tactics, used at known source call positions. -/
set_option hygiene false in
macro "pool_take" : tactic => `(tactic| obtain ⟨x, hx, h⟩ := bind_ok_inv _ _ _ h)

set_option hygiene false in
macro "pool_try" : tactic => `(tactic| (
  obtain ⟨res, hres, h⟩ := bind_ok_inv _ _ _ h
  cases res
  case Err error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h))

set_option hygiene false in
macro "pool_reject_true" : tactic => `(tactic| (
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b
  case true =>
    simp only [ite_true] at h
    first
    | (solve | simp at h)
    | (obtain ⟨pe, hpe, h⟩ := bind_ok_inv _ _ _ h; simp at h)
  simp only [Bool.false_eq_true, ite_false] at h))

set_option hygiene false in
macro "pool_reject_false" : tactic => `(tactic| (
  obtain ⟨b, hb, h⟩ := bind_ok_inv _ _ _ h
  cases b
  case false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨pe, hpe, h⟩ := bind_ok_inv _ _ _ h
    simp at h
  simp only [ite_true] at h))


end AspisRefine.Pool
