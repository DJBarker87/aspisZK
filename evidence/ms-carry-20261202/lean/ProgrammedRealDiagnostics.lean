import ProgrammedCoalesceTransport

/-! Canonicalization cannot manufacture programming in a real execution. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q] [DecidableEq A]

theorem coalesce_embed (T : Trace Public Request Publication Q A Ctx R) :
    coalesce (embed T) = embed T := by
  induction T with
  | done r => rfl
  | read o q next ih => exact congrArg (PTrace.read o q) (funext ih)
  | mark e next ih => exact congrArg (PTrace.mark e) ih

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- Two fixed calls use exactly the first two schedule entries. -/
theorem repeated_mode_eq (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (r : Request) (c : Ctx) (st : Store) (ss : SimStore)
    (mode other : Nat → World) (h0 : mode 0 = other 0) (h1 : mode 1 = other 1) :
    pscheduled RP E mode d (.call r true (fun _ => .call r true (fun _ => .stop false))) c st ss 0 0 0 =
    pscheduled RP E other d (.call r true (fun _ => .call r true (fun _ => .stop false))) c st ss 0 0 0 := by
  simp only [pscheduled,h0,h1]

/-- Empty auxiliary journal on the original real world, even after coalescing. -/
theorem canonical_real_aux (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    auxOf (canonicalExecution RP E (fun _ => .real) c C d).journal = [] := by
  unfold canonicalExecution
  rw [pscheduled_real,coalesce_embed]
  have h := runFrom_embed d.oracle
    (game RP.base E .real d C c RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty rfl
  rw [h.2.1,auxOf_map_inl]

theorem canonical_real_programming_zero (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (law : Law (Draw Secrets Q A Seed)) (k : Nat) :
    law.mass (fun d => ProgrammingBad k
      (auxOf (canonicalExecution RP E (fun _ => .real) c C d).journal)) = 0 := by
  classical
  simp [canonical_real_aux,ProgrammingBad,DroppedPatch,ForeignPatchRead,Law.mass]
  induction law.weights.length with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.sum_cons,zero_add] using ih

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.coalesce_embed
#print axioms HonestCall.RevPublic.canonical_real_aux
#print axioms HonestCall.RevPublic.canonical_real_programming_zero

#print axioms HonestCall.RevPublic.repeated_mode_eq
