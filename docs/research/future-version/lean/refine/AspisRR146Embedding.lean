import AspisRR146Modes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- The old fixed schedule is a special case, with exactly the old slots. -/
def fixed (m : Nat → Round142.Mode) : Program I A O → Nat → Code I A O
  | .done o, _ => .done o
  | .ask i k, j => .ask (match m j with | .renew => .renew | .cache => .cache)
      i (fun a => fixed m (k a) (j+1))

theorem erase_fixed (m : Nat → Round142.Mode) (p : Program I A O) (j : Nat) :
    erase (fixed m p j) = p := by
  induction p generalizing j with
  | done o => rfl
  | ask i k ih => simp only [fixed,erase]; congr 1; funext a; exact ih a _

theorem fixed_run (memo : Bool) (m : Nat → Round142.Mode) (S : I → Prop)
    (H : I → A) (D own : Table I A) (u : Nat → A) (p : Program I A O)
    (seen : I → Prop) (j : Nat) :
    Core.run memo S H D u (lower (fixed m p j) seen) own j =
      Round142.run memo m S H D u p own j := by
  induction p generalizing own seen j with
  | done o => rfl
  | ask i k ih => cases hm : m j <;>
      simp [fixed,hm,lower,Core.run,Round142.run,ih] <;> cases own i <;> rfl

theorem fixed_event (test : Table I A → I → Prop) (m : Nat → Round142.Mode)
    (S : I → Prop) (H : I → A) (u : Nat → A) (p : Program I A O)
    (seen : I → Prop) (own : Table I A) (j : Nat) :
    Core.event test S H u (lower (fixed m p j) seen) own j =
      Round145.event test m S H u p own j := by
  induction p generalizing own seen j with
  | done o => rfl
  | ask i k ih => cases hm : m j <;>
      simp [fixed,hm,lower,Core.event,Round145.event,ih] <;> cases own i <;> rfl

theorem fixed_valid (m : Nat → Round142.Mode) (p : Program I A O)
    (seen : I → Prop) (j : Nat) :
    Valid (fixed m p j) seen ↔ Round143.Valid m p seen j := by
  induction p generalizing seen j with
  | done o => rfl
  | ask i k ih => cases hm : m j <;>
      simp [fixed,hm,valid_renew,valid_cache,Round143.Valid,ih]

theorem fixed_bound (m : Nat → Round142.Mode) (p : Program I A O)
    (seen : I → Prop) (j n : Nat) :
    Core.Bounded n (lower (fixed m p j) seen) ↔ Round141.Bounded n p := by
  induction n generalizing p seen j with
  | zero => cases p with
    | done o => rfl
    | ask i k => cases hm : m j <;> simp [fixed,hm,lower,Core.Bounded,Round141.Bounded]
  | succ n ih => cases p with
    | done o => rfl
    | ask i k => cases hm : m j <;>
        simp [fixed,hm,lower,Core.Bounded,Round141.Bounded,ih]

/-- The accepted fixed-schedule coupling is reused by application, rather
than recompiling its proof or claiming a change to its statement. -/
theorem fixed_coupling (m : Nat → Round142.Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O)
    (na : ¬Alias S H u (fixed m p 0)) (np : ¬PreAny D S H u (fixed m p 0)) :
    cached S H D u (fixed m p 0) = fresh S H D u (fixed m p 0) := by
  have a : ¬Round145.Alias m S H u p (fun _ => none) 0 := by
    simpa only [Alias,Core.Alias,emptyCode,fixed_event,Round145.Alias] using na
  have b : ¬Round145.PreAny D m S H u p (fun _ => none) 0 := by
    simpa only [PreAny,Core.PreAny,emptyCode,fixed_event,Round145.PreAny] using np
  simpa only [cached,fresh,Core.cached,Core.fresh,emptyCode,fixed_run,
    Round142.cached,Round142.fresh] using Round145.hop12_point m S H D u p a b

#print axioms erase_fixed
#print axioms fixed_run
#print axioms fixed_event
#print axioms fixed_valid
#print axioms fixed_bound
#print axioms fixed_coupling
end AspisRR.Round146
