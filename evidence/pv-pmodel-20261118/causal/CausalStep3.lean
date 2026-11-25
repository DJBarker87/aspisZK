import CausalEval
import HonestSemantic

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

def answeredQuery (f : OwnFrame) (v : State) : EEvent :=
  .structured (.ordinary (.query f v false true (v,[])))

/-- Three sequential asks. Advance uses the received absorb answer, exactly
as in Semantic.step; the received squeeze is sampled but is not its operand. -/
def stepCode3 (x : Public) (s : State) (row : Nat) (tag : Fin 256) (p : Bytes) :
    Program Bytes State Semantic.Step :=
  let a := OwnFrame.semantic s row tag p
  .ask (frameAddress x a) fun absorbed =>
  .ask (frameAddress x (.challenge absorbed)) fun squeezed =>
  .ask (frameAddress x (.advance absorbed)) fun advanced =>
  .done ⟨advanced,Semantic.sample squeezed,
    [answeredQuery a absorbed,answeredQuery (.challenge absorbed) squeezed,
     answeredQuery (.advance absorbed) advanced]⟩

def ereads3 (x : Public) (H : Hash) (es : List EEvent) : List (Bytes × State) :=
  es.flatMap (PreludeJoin.eventReads x H)

theorem stepCode3_eval (x : Public) (H : Hash) (s : State) (row : Nat)
    (tag : Fin 256) (p : Bytes) :
    eval H (stepCode3 x s row tag p) =
      (ereads3 x H (Semantic.step x H s row tag p).events,
       Semantic.step x H s row tag p) := by
  simp [stepCode3,eval,Semantic.step,Semantic.query,answeredQuery,ereads3,
    PreludeJoin.eventReads,SEvent.erase,PVSim.Round23.eventReads]

def rowsCode3 (x : Public) (payload : Nat → Fin 256 × Bytes) :
    Nat → Nat → State → Program Bytes State Semantic.Rows
  | row,0,s => .done ⟨s,[],[],row⟩
  | row,n+1,s => bind (stepCode3 x s row (payload row).1 (payload row).2) fun z =>
      bind (rowsCode3 x payload (row+1) n z.state) fun tail =>
      .done ⟨tail.state,z.value::tail.values,z.events ++ tail.events,tail.nextRow⟩

theorem rowsCode3_eval (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) :
    eval H (rowsCode3 x p row n s) =
      (ereads3 x H (Semantic.rows x H p row n s).events,Semantic.rows x H p row n s) := by
  induction n generalizing row s with
  | zero => simp [rowsCode3,Semantic.rows,eval,ereads3]
  | succ n ih =>
    simp [rowsCode3,eval_bind,stepCode3_eval,ih,eval,Semantic.rows,
      ereads3,List.flatMap_append]

theorem rowsCode3_slots (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) :
    (eval H (rowsCode3 x p row n s)).1.length = 3*n := by
  rw [rowsCode3_eval]
  exact Semantic.rows_count x H p row n s

#print axioms stepCode3_eval
#print axioms rowsCode3_eval
#print axioms rowsCode3_slots
end PVSim.Causal
end
