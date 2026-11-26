import AspisRR314Tags

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round314
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundKSC2

theorem originEval_bind {O R : Type} (H : Bytes → State) (p : OriginProgram O)
    (f : O → OriginProgram R) :
    originEval H (bindOrigin p f) =
      ((originEval H p).1 ++ (originEval H (f (originEval H p).2)).1,
        (originEval H (f (originEval H p).2)).2) := by
  induction p with
  | done o => rfl
  | ask a next ih => simp only [bindOrigin, originEval, ih, List.cons_append]
  | honest a next ih => simp only [bindOrigin, originEval, ih, List.cons_append]

theorem originEval_mark {O : Type} (H : Bytes → State) (b : Bool) (p : Program Bytes State O) :
    originEval H (markOrigin b p) = ((eval H p).1.map (fun x => (b,x)), (eval H p).2) := by
  induction p with
  | done o => rfl
  | ask a next ih =>
      cases b <;> simp only [markOrigin, Bool.false_eq_true, ite_false, ite_true,
        originEval, eval, ih, List.map_cons]

#print axioms originEval_bind
#print axioms originEval_mark
end AspisRR.Round314
end
