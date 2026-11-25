import AspisRRKS113TableMono
import AspisRR223Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS113
open FS FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Table extension for the actual oracle evaluation, without an extra premise. -/
theorem eval_tableBefore_subtable {O : Type} (H : Bytes → State)
    (P : Program Bytes State O) (f g : Bytes)
    (order : Before (eval H P).1 f g) :
    ∀ a v, tableBefore emptyTable (eval H P).1 f a = some v →
      tableBefore emptyTable (eval H P).1 g a = some v :=
  tableBefore_subtable H (eval H P).1 f g (AspisRR.Round223.eval_log_consistent H P) order

#print axioms eval_tableBefore_subtable
end AspisRR.RoundKS113
end
