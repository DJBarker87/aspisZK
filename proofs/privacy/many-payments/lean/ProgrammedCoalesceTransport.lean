import ProgrammedCoalesceCore

/-! Observational transport for the existing interpreter, with canonical
programming lists. Every original Entry survives; only Aux diagnostics change. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx R : Type} [DecidableEq Q] [DecidableEq A]

def coalesce : PTrace Public Request Publication Q A Ctx R → PTrace Public Request Publication Q A Ctx R
  | .done r => .done r
  | .read o q next => .read o q (fun a => coalesce (next a))
  | .mark e next => .mark e (coalesce next)
  | .program i p next => .program i p.eraseDups (coalesce next)

/-- Exact result, original log and final oracle state; covers adaptive reads
and every refusal branch. No consistency, freshness or acceptance premise. -/
theorem coalesce_run (H : Q → A) (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s, ((coalesce T).runFrom H s).result = (T.runFrom H s).result ∧
      entries ((coalesce T).runFrom H s).journal = entries (T.runFrom H s).journal ∧
      ((coalesce T).runFrom H s).final = (T.runFrom H s).final := by
  induction T with
  | done r => intro s; exact ⟨rfl,rfl,rfl⟩
  | read o q next ih =>
    intro s
    have h := ih (effective s.patches H q) {s with reads := (q,o) :: s.reads}
    simp only [coalesce,PTrace.runFrom,entries_inl,entries_append,h.1,h.2.1,h.2.2,and_self]
  | mark e next ih =>
    intro s
    have h := ih s
    simp only [coalesce,PTrace.runFrom,entries_inl,h.1,h.2.1,h.2.2,and_self]
  | program i p next ih =>
    intro s
    have h := ih (install i p s).1
    simp only [coalesce,PTrace.runFrom,entries_append,entries_map_inr,List.nil_append,
      install_eraseDups,h.1,h.2.1,h.2.2,and_self]

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

def canonicalExecution (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :=
  (coalesce (pscheduled RP E mode d C c RP.base.initial RP.base.simInitial 0 0 0)).runFrom
    d.oracle OracleState.empty

@[simp] theorem canonical_result (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    (canonicalExecution RP E mode c C d).result = (pscheduledExecution RP E mode c C d).result :=
  (coalesce_run _ _ _).1

@[simp] theorem canonical_entries (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    entries (canonicalExecution RP E mode c C d).journal = entries (pscheduledExecution RP E mode c C d).journal :=
  (coalesce_run _ _ _).2.1

@[simp] theorem canonical_observation (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (c : Ctx) (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    pobservation (canonicalExecution RP E mode c C d) = pobservation (pscheduledExecution RP E mode c C d) := by
  simp only [pobservation,canonical_result,canonical_entries]

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.coalesce_run
#print axioms HonestCall.RevPublic.canonical_result
#print axioms HonestCall.RevPublic.canonical_entries
#print axioms HonestCall.RevPublic.canonical_observation
