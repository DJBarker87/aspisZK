import OraclePortShortCircuitCore
import OraclePortRuntimeBindingC7
import AspisLib_Namespaces

/-! The minimal OUTER repair of dV. It retains dV's padding-first and
recursive child order. It must not be called the exact frozen decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortShortCircuit
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortStoredExperimentC4 OraclePortStoredConsumerC7
open RawCutTranscriptRun (ErasedPrefix ErasedMessage)
attribute [local instance] Classical.propDecidable

def slotPrograms (p : Parsed) (q : Fin 22 → Fin 262144) (ss : List (Nat × Nat)) :=
  ss.map fun s => verifySlot p q s.1 s.2

theorem eager_slots (p : Parsed) (q : Fin 22 → Fin 262144) (ss : List (Nat × Nat)) :
    eager (slotPrograms p q ss) = verifySlots p q ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (bind (verifySlot p q s.1 s.2) fun b =>
      bind (eager (slotPrograms p q ss)) fun c => .done (b && c)) = _
    rw [ih]
    rfl

/-- Short-circuit only between existing dV slot programs. -/
def outerDecision : Decision := fun stored tr _ =>
  if OraclePortAdmission.Guard tr then
    match OraclePortStoredParserC4.parseReached stored tr, queries tr with
    | some p, some q => if Padding p q then
        bind (short (slotPrograms p q slots)) fun ok =>
          .done (ok && OraclePortStoredDecisionDraftC4.arithmetic p q tr)
      else .done false
    | _, _ => .done false
  else .done false





#print axioms eager_slots
end AspisR1.OraclePortShortCircuit
end
