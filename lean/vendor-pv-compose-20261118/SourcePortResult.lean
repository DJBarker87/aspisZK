import Aeneas
namespace PVSourcePort
open Aeneas Aeneas.Std Result
@[simp] theorem bind_ok_rw (x : α) (f : α → Result β) :
    (ok x >>= f) = f x := bind_tc_ok x f
@[simp] theorem bind_fail_rw (e : Error) (f : α → Result β) :
    (fail e >>= f) = fail e := bind_tc_fail e f
@[simp] theorem bind_div_rw (f : α → Result β) :
    (div >>= f) = div := bind_tc_div f
@[simp] theorem bind_vis_rw (e k) (f : α → Result β) :
    (Result.vis e k >>= f) = Result.vis e (fun a => k a >>= f) := bind_tc_vis e k f
/-- Convert the native total WP specification into an explicit return equation. -/
theorem spec_iff_ok (r : Result α) (P : α → Prop) :
    (r ⦃ P ⦄) ↔ ∃ v, r = ok v ∧ P v := by
  cases r <;> simp
 theorem bind_return (x : Result α) : (x >>= ok) = x := Aeneas.Std.bind_pure x
 theorem bind_reassociate (x : Result α) (f : α → Result β) (g : β → Result γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by simp
 theorem bind_returns_ok (x : Result α) (f : α → Result β) (a : α) (b : β)
    (hx : x = ok a) (hf : f a = ok b) : (x >>= f) = ok b := by
  rw [hx, bind_ok_rw, hf]
#print axioms bind_ok_rw
#print axioms bind_fail_rw
#print axioms bind_div_rw
#print axioms bind_vis_rw
#print axioms spec_iff_ok
#print axioms bind_return
#print axioms bind_reassociate
#print axioms bind_returns_ok
end PVSourcePort
