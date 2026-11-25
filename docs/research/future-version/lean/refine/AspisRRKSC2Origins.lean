import AspisRRKSC2D4
import AspisRRKSC1Split
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKSC1

/-- The same oracle program with each read's origin retained by its constructor. -/
inductive OriginProgram (O : Type) : Type where
  | done : O → OriginProgram O
  | ask : Bytes → (State → OriginProgram O) → OriginProgram O
  | honest : Bytes → (State → OriginProgram O) → OriginProgram O

def eraseOrigin {O : Type} : OriginProgram O → Program Bytes State O
  | .done o => .done o
  | .ask a next => .ask a (fun v => eraseOrigin (next v))
  | .honest a next => .ask a (fun v => eraseOrigin (next v))

def markOrigin {O : Type} (ask : Bool) : Program Bytes State O → OriginProgram O
  | .done o => .done o
  | .ask a next => if ask then .ask a (fun v => markOrigin ask (next v))
      else .honest a (fun v => markOrigin ask (next v))

def bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) : OriginProgram R :=
  match p with
  | .done o => next o
  | .ask a tail => .ask a (fun v => bindOrigin (tail v) next)
  | .honest a tail => .honest a (fun v => bindOrigin (tail v) next)

theorem erase_markOrigin {O : Type} (ask : Bool) (p : Program Bytes State O) :
    eraseOrigin (markOrigin ask p) = p := by
  induction p with
  | done o => rfl
  | ask a next ih =>
      cases ask <;> simp only [markOrigin, Bool.false_eq_true, ite_false, ite_true, eraseOrigin]
      all_goals congr 1; funext v; exact ih v

theorem erase_bindOrigin {O R : Type} (p : OriginProgram O) (next : O → OriginProgram R) :
    eraseOrigin (bindOrigin p next) = bind (eraseOrigin p) (fun o => eraseOrigin (next o)) := by
  induction p with
  | done o => rfl
  | ask a tail ih => simp only [bindOrigin,eraseOrigin,AspisV8R19.OracleProgramOps.bind]; congr 1; funext v; exact ih v
  | honest a tail ih => simp only [bindOrigin,eraseOrigin,AspisV8R19.OracleProgramOps.bind]; congr 1; funext v; exact ih v

def originEval {O : Type} (H : Bytes → State) : OriginProgram O → List Tagged × O
  | .done o => ([],o)
  | .ask a next => let rest := originEval H (next (H a)); ((true,(a,H a))::rest.1,rest.2)
  | .honest a next => let rest := originEval H (next (H a)); ((false,(a,H a))::rest.1,rest.2)

/-- Recording returns the origins without adding or changing an oracle read. -/
def recordOrigin {O : Type} : OriginProgram O → Program Bytes State (O × List Tagged)
  | .done o => .done (o,[])
  | .ask a next => .ask a (fun v => bind (recordOrigin (next v))
      (fun rest => .done (rest.1,(true,(a,v))::rest.2)))
  | .honest a next => .ask a (fun v => bind (recordOrigin (next v))
      (fun rest => .done (rest.1,(false,(a,v))::rest.2)))

theorem eraseOrigin_eval {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    eval H (eraseOrigin p) = ((originEval H p).1.map Prod.snd,(originEval H p).2) := by
  induction p with
  | done o => rfl
  | ask a next ih => simp only [eraseOrigin,originEval,eval,ih,List.map_cons]
  | honest a next ih => simp only [eraseOrigin,originEval,eval,ih,List.map_cons]

theorem recordOrigin_eval {O : Type} (H : Bytes → State) (p : OriginProgram O) :
    eval H (recordOrigin p) =
      ((originEval H p).1.map Prod.snd,((originEval H p).2,(originEval H p).1)) := by
  induction p with
  | done o => rfl
  | ask a next ih => simp only [recordOrigin,originEval,eval,eval_bind,ih,List.map_cons,List.append_nil]
  | honest a next ih => simp only [recordOrigin,originEval,eval,eval_bind,ih,List.map_cons,List.append_nil]

#print axioms erase_markOrigin
#print axioms erase_bindOrigin
#print axioms eraseOrigin_eval
#print axioms recordOrigin_eval
end AspisRR.RoundKSC2
end
