import AspisDig
import AspisV8R19.OracleProgramOps

/-! A finite digest-call syntax, with separate value and query interpreters.
This is a compositional interface, not an automatic reifier of arbitrary Lean
functions. Concrete users must expose and check the emitted bind structure;
value equality alone does not certify the trace. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

inductive DigCode (α : Type) where
  | done (value : α)
  | fail (error : Error)
  | div
  | call (parts : Parts) (next : DigestBytes → DigCode α)

namespace DigCode
variable {α β : Type}

def bind (p : DigCode α) (k : α → DigCode β) : DigCode β :=
  match p with
  | .done a => k a
  | .fail e => .fail e
  | .div => .div
  | .call ps next => .call ps (fun a => bind (next a) k)

def run (D : aspis_core.digest.Digest32 Unit) : DigCode α → Result α
  | .done a => .ok a
  | .fail e => .fail e
  | .div => .div
  | .call ps next => do let a ← D.digest () ps; run D (next a)

/-- Uses the model's existing Program and retains duplicates and failed suffix
prefixes. The trace pairs record both input and oracle reply. -/
def program : DigCode α → Program Bytes State (Result α)
  | .done a => .done (.ok a)
  | .fail e => .done (.fail e)
  | .div => .done (.div)
  | .call ps next => .ask (flatten ps) (fun s => program (next (bytesOf s)))

def trace (H : Oracle) (p : DigCode α) : List Bytes :=
  (eval H p.program).1.map Prod.fst

theorem run_bind (D : aspis_core.digest.Digest32 Unit)
    (p : DigCode α) (k : α → DigCode β) :
    run D (bind p k) = (do let a ← run D p; run D (k a)) := by
  induction p with
  | done a => simp [bind, run]
  | fail e => simp [bind, run]
  | div => simp [bind, run]
  | call ps next ih => simp [bind, run, ih, bind_assoc]

theorem eval_value (H : Oracle) (p : DigCode α) :
    (eval H p.program).2 = run (dig H) p := by
  induction p with
  | done a => rfl
  | fail e => rfl
  | div => rfl
  | call ps next ih => simpa [program, eval, run, dig] using ih (bytesOf (H (flatten ps)))

theorem trace_call (H : Oracle) (ps : Parts) (next : DigestBytes → DigCode α) :
    trace H (.call ps next) = flatten ps :: trace H (next (bytesOf (H (flatten ps)))) := rfl

/-- Successful-prefix sequential composition; failures and divergence do not
silently run the continuation. -/
theorem trace_bind (H : Oracle) (p : DigCode α) (k : α → DigCode β)
    (a : α) (success : run (dig H) p = .ok a) :
    trace H (bind p k) = trace H p ++ trace H (k a) := by
  induction p with
  | done x =>
      have hx : x = a := by simpa [run] using success
      subst x
      rfl
  | fail e => simp [run] at success
  | div => simp [run] at success
  | call ps next ih =>
      have hs : run (dig H) (next (bytesOf (H (flatten ps)))) = .ok a := by
        simpa [run, dig] using success
      simpa [bind, trace_call] using congrArg (List.cons (flatten ps))
        (ih (bytesOf (H (flatten ps))) hs)

#print axioms run_bind
#print axioms eval_value
#print axioms trace_call
#print axioms trace_bind
end DigCode
end AspisRefine
