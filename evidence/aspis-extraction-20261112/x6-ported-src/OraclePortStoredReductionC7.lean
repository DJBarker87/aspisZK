import OraclePortActualAcceptanceC6
import OraclePortRowsCanonicalC6
import OraclePortWords
import RWireRawFullPublicRun
import RWireCheckedFormat
import R1FollowAppend
import OraclePortConsumer
import AspisLib_Guard

/-! Fixed stored-input fibres are used only to prove pointwise model facts.
The probability experiment below always runs the original adaptive prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortStoredReductionC7
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4

/-- An oracle-independent map on the prover's result, with no added queries. -/
def fixStored (s : Bytes) (P : Prover) : Prover :=
  bind P fun i => .done {i with stored := s}

theorem fixStored_eval (s : Bytes) (P : Prover) (H : Bytes → State) :
    eval H (fixStored s P) = ((eval H P).1,{(eval H P).2 with stored := s}) := by
  simp only [fixStored,eval_bind,eval,List.append_nil]

def pairProver (s : Bytes) (P : Prover) : RawCutProverCompiler.Prover :=
  OraclePortStoredProjectionC4.project (canon (fixStored s P))

theorem pairProver_eval (s : Bytes) (P : Prover) (H : Bytes → State) :
    eval H (pairProver s P) =
      ((eval H P).1,((eval H P).2.statement,R16CanonReduction.proof (eval H P).2.proof)) := by
  rw [pairProver,OraclePortStoredProjectionC4.project_eval,canon_eval,fixStored_eval]
  rfl




#print axioms fixStored_eval
#print axioms pairProver_eval
end AspisR1.OraclePortStoredReductionC7
end
