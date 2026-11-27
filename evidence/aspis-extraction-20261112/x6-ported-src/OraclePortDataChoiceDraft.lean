import AspisLib_Guard
import OraclePortConsumer
import D0TypedChecks

/-! Audit the exact data-producing frontier before using any parser witness.
The retained R16 instance predicate does not constrain its data field. -/
set_option autoImplicit false
noncomputable section
namespace AspisR1.OraclePortDataChoiceDraft
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open RecordedBinaryExperimentBin (SourceInputs)
open RawCutTranscriptRun (ErasedPrefix)
open OraclePortExperiment (Decision)
open RawCutProverCompiler (Prover)
attribute [local irreducible] D0TypedChecks.verify MatchingSupport.match0 R15WriterModel.mismatched

def withData (i : SourceInputs) (data : MatchingSupport.Data LiteralTranscript.E) : SourceInputs :=
  { i with data := data }

theorem erased_fields_ignore_data (p : ErasedPrefix) (i : SourceInputs)
    (data : MatchingSupport.Data LiteralTranscript.E) :
    D0InstanceAdmission.Fields p (withData i data) ↔ D0InstanceAdmission.Fields p i := Iff.rfl



/-- Typed verification of two R16 witnesses forces their otherwise free data
to agree. The R16 field predicate alone cannot supply this equality. -/
theorem accepted_data_unique (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (i j : SourceInputs) (hi : D0TypedChecks.verify rs i = true)
    (hj : D0TypedChecks.verify rs j = true) : i.data = j.data := by
  exact Option.some.inj ((D0TypedChecks.accepted_matching rs i hi).symm.trans
    (D0TypedChecks.accepted_matching rs j hj))



#print axioms erased_fields_ignore_data
#print axioms accepted_data_unique
end AspisR1.OraclePortDataChoiceDraft
end
