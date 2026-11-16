import OraclePortStoredExperimentC4
import OraclePortReplay

/-! Pointwise bridge to existing replay lemmas. The fixed old decision below
is instantiated at one H for a theorem, not installed as an oracle-dependent
experiment or used under a probability law. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortStoredProjectionC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4

def project (P : Prover) : RawCutProverCompiler.Prover :=
  bind P fun i => .done (i.statement,i.proof)

theorem project_eval (P : Prover) (H : Bytes → State) :
    eval H (project P) = ((eval H P).1,((eval H P).2.statement,(eval H P).2.proof)) := by
  simp only [project,eval_bind,eval,List.append_nil]




#print axioms project_eval
end AspisR1.OraclePortStoredProjectionC4
end
