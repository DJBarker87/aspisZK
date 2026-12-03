import EarlyRows
import Mathlib.Tactic.Ring

namespace ManySpend.Cover
/-- A quadratic can prescribe both sumcheck boundary and evaluation, in any
characteristic, without dividing by two. -/
theorem quadratic_boundary_eval {F : Type} [Field F] (a b t : F) :
    ∃ c0 c1 c2 : F, 2*c0+c1+c2 = b ∧ c0+c1*a+c2*a^2 = t := by
  by_cases h0 : a = 0
  · subst a
    exact ⟨t,b-2*t,0,by ring,by simp⟩
  by_cases h1 : a = 1
  · subst a
    refine ⟨b-t,2*t-b,0,by ring,?_⟩
    simp only [mul_one,one_pow,mul_zero,zero_mul,add_zero]
    ring
  have hd : a^2-a ≠ 0 := by
    rw [show a^2-a = a*(a-1) by ring]
    exact mul_ne_zero h0 (sub_ne_zero.mpr h1)
  let k := (t-b*a)/(a^2-a)
  refine ⟨0,b-k,k,by ring,?_⟩
  have hk : k*(a^2-a) = t-b*a := div_mul_cancel₀ _ hd
  calc
    0+(b-k)*a+k*a^2 = b*a+k*(a^2-a) := by ring
    _ = t := by rw [hk]; ring

open PTOP.EarlyRows
set_option autoImplicit false

/-- The source wire has enough coefficients for a prescribed boundary and
final evaluation. No 28-point interpolation or concrete recurrence is reduced. -/
theorem wire_boundary_eval {F : Type} [Field F] (a b t : F) :
    ∃ p : Wire F, wireBoundary p = b ∧ wireEval p a = t := by
  obtain ⟨c0,c1,c2,hb,ht⟩ := quadratic_boundary_eval a b t
  refine ⟨(c0,c1,fun i => if i = 0 then c2 else 0),?_,?_⟩
  · simpa [wireBoundary] using hb
  · simpa [wireEval,ite_mul] using ht

/-- A nonempty sumcheck stream can have any boundary and terminal evaluation.
This constructs only the algebraic early record, not a native execution. -/
theorem rounds_boundary_terminal {F : Type} [Field F] (n : Nat) :
    0 < n → ∀ (alpha : Fin n → F) (running terminal : F),
      ∃ p : Rounds F n, boundaries n alpha running p = 0 ∧
        lastEval n alpha running p = terminal := by
  induction n with
  | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro positive alpha running terminal
    by_cases hn : n = 0
    · subst n
      obtain ⟨p,hb,ht⟩ := wire_boundary_eval (alpha 0) running terminal
      refine ⟨Fin.cases p (fun i => Fin.elim0 i),?_,?_⟩
      · funext i
        refine Fin.cases ?_ (fun j => Fin.elim0 j) i
        change wireBoundary p-running = 0
        rw [hb,sub_self]
      · simpa only [lastEval,Fin.cases_zero] using ht
    · obtain ⟨p,hb,ht⟩ := wire_boundary_eval (alpha 0) running 0
      obtain ⟨ps,hps,he⟩ := ih (Nat.pos_of_ne_zero hn) (fun i => alpha i.succ) 0 terminal
      refine ⟨Fin.cases p ps,?_,?_⟩
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change wireBoundary p-running = 0
          rw [hb,sub_self]
        · change boundaries n (fun i => alpha i.succ) (wireEval p (alpha 0)) ps j = 0
          rw [ht]
          exact congrFun hps j
      · change lastEval n (fun i => alpha i.succ) (wireEval p (alpha 0)) ps = terminal
        rw [ht]
        exact he

end ManySpend.Cover
#print axioms ManySpend.Cover.quadratic_boundary_eval
#print axioms ManySpend.Cover.wire_boundary_eval
#print axioms ManySpend.Cover.rounds_boundary_terminal
