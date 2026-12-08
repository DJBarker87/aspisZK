import R2LAttemptCReads

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Parsing is performed before any read. All parser outcomes are retained;
this log records digest reads, so a parse refusal contributes an empty list. -/
def semanticRecordObserved {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    Result ((core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript H) × List ReadReceipt :=
  if row != self.next_row then (ok (.Err (.RowOrder self.next_row row), self), [])
  else match (r1_wire.parse_record row framed).match with
    | .ok (.Ok _) => observeReads dg self.hash (semanticSampleProgram self row framed)
    | .ok (.Err error) => (ok (.Err error, self), [])
    | .div => (.div, [])
    | .vis effect _ => (readAbort effect, [])

/-- Exact emitted unvalidated block, with every parse/digest outcome covered. -/
theorem semantic_record_observed_result {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    (semanticRecordObserved dg self row framed).1 =
      r1_wire.SemanticTranscript.sample_block dg self row framed := by
  rw [semantic_sample_block_spec]
  by_cases order : (row != self.next_row) = true
  · simp only [semanticRecordObserved, order, ite_true]
  · have orderFalse : (row != self.next_row) = false := Bool.eq_false_iff.mpr order
    simp only [semanticRecordObserved, orderFalse, Bool.false_eq_true, ite_false]
    cases parsed : r1_wire.parse_record row framed with
    | ret r =>
      cases r <;> simp only [Result.match.ok, bind_ok, observe_reads_result]
    | div => simp only [Result.match.div, bind_div]
    | vis effect k =>
      simp only [Result.match.vis]
      exact (read_abort_bind effect k _).symm

/-- Malformed records rejected by the actual parser leave the transcript
unchanged and make no digest read, regardless of the digest interpretation. -/
theorem semantic_parse_refusal_no_reads {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8)
    (order : (row != self.next_row) = false) (error : r1_wire.Error)
    (parsed : r1_wire.parse_record row framed = ok (.Err error)) :
    semanticRecordObserved dg self row framed = (ok (.Err error, self), []) := by
  simp only [semanticRecordObserved, order, Bool.false_eq_true, ite_false,
    parsed, Result.match.ok]

/-- Scalar sampling follows the block and makes no digest call of its own.
Its exact emitted sampler result, including failure, is retained with the full
preceding read history; no scalar rejection suffix is discarded. -/
def semanticScalarObserved {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    Result ((core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript H) × List ReadReceipt :=
  if row > 24#u8 then (ok (.Err .InvalidRow, self), [])
  else
    let (out, history) := semanticRecordObserved dg self row framed
    ((do
      let (r, self1) ← out
      semanticSampleResult sampler.qm31_sample r self1), history)

theorem semantic_scalar_observed_result {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : r1_wire.SemanticTranscript H) (row : U8) (framed : Slice U8) :
    (semanticScalarObserved dg self row framed).1 =
      r1_wire.SemanticTranscript.semantic dg self row framed := by
  rw [semantic_scalar_spec]
  unfold semanticScalarObserved
  split
  · rfl
  · change (do
      let (r, self1) ← (semanticRecordObserved dg self row framed).1
      semanticSampleResult sampler.qm31_sample r self1) = _
    rw [semantic_record_observed_result]
    apply congrArg (fun f => r1_wire.SemanticTranscript.sample_block dg self row framed >>= f)
    funext pair
    rcases pair with ⟨r, self1⟩
    rfl

/-- Give local receipts globally distinct offsets when composing calls. This
changes labels only; repeated frames and all reply outcomes are preserved. -/
def offsetReceipts (offset : Nat) (receipts : List ReadReceipt) : List ReadReceipt :=
  receipts.map (fun r => { r with occurrence := offset + r.occurrence })

theorem offset_receipts_append (offset : Nat) (a b : List ReadReceipt) :
    offsetReceipts offset (a ++ b) = offsetReceipts offset a ++ offsetReceipts offset b := by
  exact List.map_append

theorem offset_receipts_frames (offset : Nat) (receipts : List ReadReceipt) :
    (offsetReceipts offset receipts).map ReadReceipt.frame = receipts.map ReadReceipt.frame := by
  simp only [offsetReceipts, List.map_map, Function.comp_def]

theorem offset_receipts_answers (offset : Nat) (receipts : List ReadReceipt) :
    (offsetReceipts offset receipts).map ReadReceipt.answer = receipts.map ReadReceipt.answer := by
  simp only [offsetReceipts, List.map_map, Function.comp_def]

#print axioms semantic_record_observed_result
#print axioms semantic_parse_refusal_no_reads
#print axioms semantic_scalar_observed_result
#print axioms offset_receipts_append
#print axioms offset_receipts_frames
#print axioms offset_receipts_answers
end PTOP.R2L.C
end
