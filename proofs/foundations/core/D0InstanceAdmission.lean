import D0ScheduleAdmission

/-! R16 fields that are actually visible at the erased decision interface.
This module constructs the instance witness on admitted canonical runs. It
makes no claim about recovered-word matching or frozen source equality. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.D0InstanceAdmission
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open RawCutProverCompiler RawCutTranscriptRun RecordedBinaryExperimentBin
open DecoderInstanceBoundaryBin
attribute [local instance] Classical.propDecidable

/-- The two late messages are payloads, hence have no hidden word metadata. -/
def Fields (p : ErasedPrefix) (i : SourceInputs) : Prop :=
  SemanticPublicWire.parsePublic p.statement.pubBytes = some i.decoded ∧
  p.rounds[31]? = some (LiteralTranscript.erase i.m31,
    (TranscriptView.Value.queries (.ok i.queryBytes), i.state31)) ∧
  p.rounds[32]? = some (LiteralTranscript.erase i.m32,
    (TranscriptView.Value.ordinary i.rho, i.state32)) ∧
  LiteralTranscript.valid 31 i.m31 ∧ LiteralTranscript.valid 32 i.m32

def verify (core : ErasedPrefix → ErasedMessage → Bool)
    (p : ErasedPrefix) (m : ErasedMessage) : Bool :=
  D0ScheduleAdmission.withSchedule (fun p m => decide (∃ i, Fields p i) && core p m) p m

theorem accepted_fields (core : ErasedPrefix → ErasedMessage → Bool)
    (p : ErasedPrefix) (m : ErasedMessage) (h : verify core p m = true) :
    ∃ i, Fields p i := by
  by_cases hex : ∃ i, Fields p i
  · exact hex
  · simp [verify, D0ScheduleAdmission.withSchedule, hex] at h

/-- At these two rows erasure is injective on valid constructors. -/
theorem valid_payload_injective (row : Nat) (h0 : row ≠ 0)
    (h2 : row ≠ 2) (h30 : row ≠ 30)
    (a b : LiteralTranscript.Message)
    (ha : LiteralTranscript.valid row a) (hb : LiteralTranscript.valid row b)
    (same : LiteralTranscript.erase a = LiteralTranscript.erase b) : a = b := by
  cases row with
  | zero => exact False.elim (h0 rfl)
  | succ row =>
    cases a <;> cases b <;>
      simp_all [LiteralTranscript.valid, LiteralTranscript.erase]


#print axioms accepted_fields
#print axioms valid_payload_injective
end AspisR1.D0InstanceAdmission
end
