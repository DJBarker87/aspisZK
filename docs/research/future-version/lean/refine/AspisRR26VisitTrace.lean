import AspisRR25OperationalOrigins
import AspisRR23Execution

/-! Analysis-only call-completion events and four causal query origins.
Events execute no oracle query. Their suffix is the complete later trace,
including sampler, rejected/cached simulator and verifier work. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired

inductive Origin where
  | adversary | sampler | simulator | verifier
  deriving DecidableEq

structure Invocation (Tape : Type) where
  publicInput : Public
  history : History
  call : JointCall Tape
  after : List (Bytes × State)

/-- All fields are execution data, with no support or security certificates. -/
inductive Trace (Tape O : Type) where
  | done (o : O)
  | ask (origin : Origin) (a : Bytes) (next : State → Trace Tape O)
  | visit (x : Public) (h : History) (r : JointCall Tape) (next : Trace Tape O)

variable {Tape O R : Type}

def erase : Trace Tape O → Program Bytes State O
  | .done o => .done o
  | .ask _ a next => .ask a (fun v => erase (next v))
  | .visit _ _ _ next => erase next

def seq : Trace Tape O → (O → Trace Tape R) → Trace Tape R
  | .done o, k => k o
  | .ask origin a next, k => .ask origin a (fun v => seq (next v) k)
  | .visit x h r next, k => .visit x h r (seq next k)

def lift (origin : Origin) : Program Bytes State O → Trace Tape O
  | .done o => .done o
  | .ask a next => .ask origin a (fun v => lift origin (next v))

/-- Interpreter log, public outcome, origins, then chronological invocations.
A completed call is recorded even when its reply is bottom. -/
def run (H : Bytes → State) : Trace Tape O →
    List (Bytes × State) × O × List Origin × List (Invocation Tape)
  | .done o => ([],o,[],[])
  | .ask origin a next =>
      let r := run H (next (H a))
      ((a,H a)::r.1,r.2.1,origin::r.2.2.1,r.2.2.2)
  | .visit x h call next =>
      let r := run H next
      (r.1,r.2.1,r.2.2.1,⟨x,h,call,r.1⟩::r.2.2.2)

theorem erase_lift (origin : Origin) (P : Program Bytes State O) :
    erase (lift (Tape := Tape) origin P) = P := by
  induction P with
  | done o => rfl
  | ask a next ih => simp only [lift, erase]; congr 1; funext v; exact ih v

theorem erase_seq (P : Trace Tape O) (k : O → Trace Tape R) :
    erase (seq P k) = bind (erase P) (fun o => erase (k o)) := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      simp only [seq, erase, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v; exact ih v
  | visit x h r next ih => exact ih

theorem run_projection (H : Bytes → State) (P : Trace Tape O) :
    ((run H P).1,(run H P).2.1) = eval H (erase P) := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      exact congrArg (fun r : List (Bytes × State) × O => ((a,H a)::r.1,r.2)) (ih (H a))
  | visit x h r next ih => exact ih

theorem origins_length (H : Bytes → State) (P : Trace Tape O) :
    (run H P).2.2.1.length = (run H P).1.length := by
  induction P with
  | done o => rfl
  | ask origin a next ih => simp only [run, List.length_cons, ih]
  | visit x h r next ih => exact ih

/-- An invocation's after field is an ACTUAL suffix of this execution.
This does not yet identify the preceding segment with the call record log. -/
theorem invocation_suffix (H : Bytes → State) (P : Trace Tape O)
    (v : Invocation Tape) (member : v ∈ (run H P).2.2.2) :
    ∃ before, (run H P).1 = before ++ v.after := by
  induction P with
  | done o => cases member
  | ask origin a next ih =>
      obtain ⟨before,eq⟩ := ih (H a) member
      exact ⟨(a,H a)::before,congrArg (List.cons (a,H a)) eq⟩
  | visit x h r next ih =>
      rcases List.mem_cons.mp member with eq | member
      · subst v; exact ⟨[],rfl⟩
      · exact ih member

/-- Forget events and choose any one origin as the paid branch. -/
def mark (choose : Origin → Bool) : Trace Tape O → AspisRR.MarkedMass.Marked Bytes State O
  | .done o => .done o
  | .ask origin a next => .ask (choose origin) a (fun v => mark choose (next v))
  | .visit _ _ _ next => mark choose next

theorem erase_mark (choose : Origin → Bool) (P : Trace Tape O) :
    AspisRR.MarkedMass.erase (mark choose P) = erase P := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      simp only [mark, AspisRR.MarkedMass.erase, erase]
      congr 1; funext v; exact ih v
  | visit x h r next ih => exact ih

theorem mark_lift (choose : Origin → Bool) (origin : Origin)
    (P : Program Bytes State O) :
    mark choose (lift (Tape := Tape) origin P) =
      AspisRR.OperationalOrigins.lift (choose origin) P := by
  induction P with
  | done o => rfl
  | ask a next ih =>
      simp only [mark, lift, AspisRR.OperationalOrigins.lift]
      congr 1; funext v; exact ih v

theorem mark_seq (choose : Origin → Bool) (P : Trace Tape O) (k : O → Trace Tape R) :
    mark choose (seq P k) =
      AspisRR.OperationalOrigins.seq (mark choose P) (fun o => mark choose (k o)) := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      simp only [seq, mark, AspisRR.OperationalOrigins.seq]
      congr 1; funext v; exact ih v
  | visit x h r next ih => exact ih

#check @erase_lift
#print axioms erase_lift
#check @erase_seq
#print axioms erase_seq
#check @run_projection
#print axioms run_projection
#check @origins_length
#print axioms origins_length
#check @invocation_suffix
#print axioms invocation_suffix
#check @erase_mark
#print axioms erase_mark
#check @mark_lift
#print axioms mark_lift
#check @mark_seq
#print axioms mark_seq
end AspisRR.VisitTrace
end
