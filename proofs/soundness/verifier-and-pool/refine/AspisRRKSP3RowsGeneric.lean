import AspisR33CleanFactsCore
import AspisR33CleanTagVerifier

/-! Symbolic shape and tag transport before instantiating the actual run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run
open AspisCharge40
attribute [local instance] Classical.propDecidable

attribute [local irreducible] transcriptR33 RWireCheckedFormat.Format FinalShape.LatePayload

theorem guard_take33_tag (tr : RawCutTranscriptRun.ErasedPrefix)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33 tr)) : tr.statement.tag = 2 :=
  guard.1

#print axioms guard_take33_tag

theorem transcript_guard_tag (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat)
    (guard : OraclePortAdmission.Guard (AspisOneTx.take33
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) s H pub pf n)))) :
    pub.tag = 2 := by
  exact (CleanFacts.erased_transcript_tag (pr D) s H pub pf n).symm.trans
    (guard_take33_tag _ guard)

#print axioms transcript_guard_tag

theorem enriched_shapes_of_checks (D : LiteralByteProtocol.Decoder) (s : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (w : CanonicalCutEnrichedTranscript.Words)
    (checks : AspisChecksR33 pub
      (transcriptR33 (pr D) s H pub (RawCutTranscriptRun.proof w pf) 40).rounds)
    (tag : pub.tag = 2) :
    RWireCheckedFormat.Format pf ∧
    RWireCheckedFormat.Format (RawCutTranscriptRun.proof w pf) ∧ pub.tag = 2 ∧
    FinalShape.LatePayload pf ∧ FinalShape.LatePayload (RawCutTranscriptRun.proof w pf) := by
  have fmt := CleanFacts.format_of_checks D s H pub (RawCutTranscriptRun.proof w pf) checks
  have late := FinalShape.latePayload_of_checks D s H pub (RawCutTranscriptRun.proof w pf) checks
  exact ⟨RWireCheckedFormat.format_of_enrich w pf fmt, fmt, tag,
    (FinalShape.latePayload_enrich w pf).mp late, late⟩

#print axioms enriched_shapes_of_checks
end AspisRR.RoundKSP3
end
