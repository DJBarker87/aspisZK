import AspisV8R19.MemoizedProgramLaw

namespace AspisE2E.HarvestLimit
open AspisV8R19.MemoizedProgramLaw
variable {I A X : Type}

/-- Refuse the first excess query before sending it. A final result at
exactly the limit is retained. Every ask, including a repeated input, counts. -/
def limit : Nat → Program I A X → Program I A (Option X)
  | _, .done x => .done (some x)
  | 0, .ask _ _ => .done none
  | n+1, .ask i k => .ask i fun a => limit n (k a)

theorem exact_view (H : I → A) (n : Nat) (p : Program I A X) :
    eval H (limit n p) = ((eval H p).1.take n,
      if (eval H p).1.length ≤ n then some (eval H p).2 else none) := by
  induction n generalizing p with
  | zero => cases p <;> simp [eval, limit]
  | succ n ih =>
    cases p with
    | done => simp [eval, limit]
    | ask i k => simp only [limit, eval, ih, List.take_succ_cons, List.length_cons,
        Nat.succ_le_succ_iff]

theorem bounded (H : I → A) (n : Nat) (p : Program I A X) :
    (eval H (limit n p)).1.length ≤ n := by
  rw [exact_view]
  simp

theorem sufficient (H : I → A) (n : Nat) (p : Program I A X)
    (h : (eval H p).1.length ≤ n) :
    eval H (limit n p) = ((eval H p).1, some (eval H p).2) := by
  rw [exact_view, if_pos h, List.take_of_length_le h]

#print axioms exact_view
#print axioms bounded
#print axioms sufficient
end AspisE2E.HarvestLimit
