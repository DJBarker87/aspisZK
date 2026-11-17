import AspisPinnedMergedAll
import AspisPinnedQueryAttachment

/-! Components available for the conditional pinned acceptance assembly.
This is not ModelAccepts: canonical scanning, semantic/arithmetic checks, terminal parsing and the
final decision remain
separate obligations. SHA-256 agreement is MEASURED in F1B, not proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw

/-- Conditional query and authentication components on the fixed stored proof.
The finite recorded-answer condition is the only hypothesis.
RecordedAgreement H is satisfied by the real SHA-256 only as a MEASURED fact
(F1B executable SHA-256 run), not proved. -/
theorem pinned_acceptance_components_of_recorded (D : AspisR1.LiteralByteProtocol.Decoder)
    (E : AspisR1.LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    AspisR1.LiteralQueryRead.queriesAt (pinnedTranscript D E H 40).rounds 31 = some pinnedQueries ∧
    (eval H (AspisOneTx.verifyMergedAll pinnedParsed pinnedQueries)).2 = true :=
  ⟨actual_queries_of_recorded D E H h, merged_all_of_recorded H h⟩

#print axioms pinned_acceptance_components_of_recorded
end AspisRefine.Pinned
