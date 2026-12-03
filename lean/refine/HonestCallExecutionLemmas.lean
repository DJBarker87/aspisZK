import HonestCallInterface

/-! Structural interpreter equations only. No probability or security theorem.
All proofs recurse on abstract finite programs, never on the concrete fixture. -/
set_option autoImplicit false
namespace HonestCall
variable {Public Request Publication Q A Ctx R S : Type}

theorem run_bind (H : Q → A) (T : Trace Public Request Publication Q A Ctx R)
    (f : R → Trace Public Request Publication Q A Ctx S) :
    (T.bind f).run H =
      let a := T.run H
      let b := (f a.1).run H
      (b.1, a.2 ++ b.2) := by
  induction T with
  | done r => rfl
  | read o q next ih => simp only [Trace.bind, Trace.run, ih, List.cons_append]
  | mark e next ih => simp only [Trace.bind, Trace.run, ih, List.cons_append]

theorem lift_bind (origin : Origin) (P : Program Q A R) (f : R → Program Q A S) :
    (lift origin (P.bind f) : Trace Public Request Publication Q A Ctx S) =
      (lift origin P).bind (fun r => lift origin (f r)) := by
  induction P with
  | done r => rfl
  | ask q next ih =>
    simp only [Program.bind, lift, Trace.bind]
    congr 1
    funext a
    exact ih a

theorem stopBefore_own_prefix (H : Q → A) (T : Trace Public Request Publication Q A Ctx R)
    (i : Nat) : ((T.stopBefore i).run H).2 = (T.run H).2.take i := by
  induction T generalizing i with
  | done r => cases i <;> rfl
  | read o q next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Trace.stopBefore, Trace.run, List.take_succ_cons, ih]
  | mark e next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Trace.stopBefore, Trace.run, List.take_succ_cons, ih]

#print axioms run_bind
#print axioms lift_bind
#print axioms stopBefore_own_prefix
end HonestCall
