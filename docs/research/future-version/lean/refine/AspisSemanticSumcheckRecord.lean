import AspisSemanticSumcheckWide
import AspisDigCircleClaims
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- A successful strict polynomial-row parse supplies the complete native
frame length and the low-coefficient sequence domain. -/
theorem semantic_polynomial_low_sequence (row : Fin 25) (hr : 15 ≤ row.val)
    (s : Slice U8) (xs : SemanticCoefficientCodec.Coefficients)
    (h : SemanticRecordCodec.decode row (codecModelBytes s)=
      some ⟨.polynomial xs,by simpa only [SemanticRecordCodec.validRow] using hr⟩) :
    s.val.length=5+32*28 ∧
      SelectedFieldSequenceCodec.decodeLow 28
        (codecModelBytes (nativeSlice s 5 (32*28)))=some xs := by
  have hb := (SemanticRecordCodec.encode_of_decode row _ _ h).symm
  change codecModelBytes s=RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients xs) at hb
  have hl := congrArg List.length hb
  refine ⟨?_,?_⟩
  · simpa only [codecModelBytes,List.length_map,RecordFrameCodec.frame,RecordFrameCodec.header,
      List.length_append,List.length_cons,List.length_nil,PublicInitFrame.lengthBytes_length,
      SemanticCoefficientCodec.encodeCoefficients_length] using hl
  · rw [nativeSlice_bytes,hb]
    have hs : slice (RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients xs)) 5 (32*28)=
        SemanticCoefficientCodec.encodeCoefficients xs := by
      simp [RecordFrameCodec.frame,RecordFrameCodec.header,slice,PublicInitFrame.lengthBytes_length,
        SemanticCoefficientCodec.encodeCoefficients_length]
    rw [hs]
    exact SelectedFieldSequenceCodec.decodeLow_encode xs

#print axioms semantic_polynomial_low_sequence
end AspisRefine.Messages
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1 OraclePortCompactDraft
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic

/-- Strict row decoding discharges the frame and coefficient domains of the
one-round wide refinement. Only the native round success and actual record
reader success are premises. -/
theorem semantic_round_strict_equations (H : Oracle) (p : r1_wire.Prefix)
    (t out : T) (alpha alpha' : Array aspis_core.field.QM31 10#usize)
    (running running' : aspis_core.field.QM31) (round : Usize) (hr : round.val < 10)
    (xs : SemanticCoefficientCodec.Coefficients)
    (hread : SemanticRecordCodec.decode ⟨15+round.val,by scalar_tac⟩
      (codecModelBytes (recordAt p (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))))=
      some ⟨.polynomial xs,by simp only [SemanticRecordCodec.validRow]; omega⟩)
    (h : r1_semantic.semantic_round (dig H) p t alpha running round=.ok (.Ok (running',alpha',out))) :
    CanonQM31 running ∧ CanonQM31 running' ∧
    CanonQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩) ∧
    (SemanticCoefficientCodec.polynomial xs).eval 0 +
        (SemanticCoefficientCodec.polynomial xs).eval 1 = maskEmbed (absQM31 running) ∧
    (SemanticCoefficientCodec.polynomial xs).eval
      (maskEmbed (absQM31 (arrayAt alpha' ⟨round.val,by scalar_tac⟩))) =
        maskEmbed (absQM31 running') := by
  obtain ⟨vr,a,q,hvr,_,_,_,_,_⟩ :=
    semantic_round_arithmetic_source H p t out alpha alpha' running running' round h
  have evr := validated_record_success p _ vr hvr
  rw [evr] at hvr
  obtain ⟨hl,hx⟩ := Messages.semantic_polynomial_low_sequence
    ⟨15+round.val,by scalar_tac⟩ (by change 15 ≤ 15+round.val; omega) _ xs hread
  exact semantic_round_wide_equations H p t out alpha alpha' running running' round hr
    _ xs hvr hl hx h

#print axioms semantic_round_strict_equations
end AspisRefine.SemanticTranscript

end
