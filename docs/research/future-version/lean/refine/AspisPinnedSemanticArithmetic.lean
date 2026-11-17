import AspisPinnedBoundarySemantic00
import AspisPinnedCoefficientRead00
import AspisPinnedSemanticDigits00
import AspisPinnedBoundarySemantic01
import AspisPinnedCoefficientRead01
import AspisPinnedSemanticDigits01
import AspisPinnedBoundarySemantic02
import AspisPinnedCoefficientRead02
import AspisPinnedSemanticDigits02
import AspisPinnedBoundarySemantic03
import AspisPinnedCoefficientRead03
import AspisPinnedSemanticDigits03
import AspisPinnedBoundarySemantic04
import AspisPinnedCoefficientRead04
import AspisPinnedSemanticDigits04
import AspisPinnedBoundarySemantic05
import AspisPinnedCoefficientRead05
import AspisPinnedSemanticDigits05
import AspisPinnedBoundarySemantic06
import AspisPinnedCoefficientRead06
import AspisPinnedSemanticDigits06
import AspisPinnedBoundarySemantic07
import AspisPinnedCoefficientRead07
import AspisPinnedSemanticDigits07
import AspisPinnedBoundarySemantic08
import AspisPinnedCoefficientRead08
import AspisPinnedSemanticDigits08
import AspisPinnedBoundarySemantic09
import AspisPinnedCoefficientRead09
import AspisPinnedSemanticDigits09
/-! Stored semantic-polynomial certificates and their actual reached challenge
reads. The final polynomial value is explicit; equality with the model's
semantic terminal function is a separate obligation. This is not acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned
def pinnedSemanticPolynomials : Fin 10 → Polynomial WideExact := ![SemanticCoefficientCodec.polynomial Semantic00Low,SemanticCoefficientCodec.polynomial Semantic01Low,SemanticCoefficientCodec.polynomial Semantic02Low,SemanticCoefficientCodec.polynomial Semantic03Low,SemanticCoefficientCodec.polynomial Semantic04Low,SemanticCoefficientCodec.polynomial Semantic05Low,SemanticCoefficientCodec.polynomial Semantic06Low,SemanticCoefficientCodec.polynomial Semantic07Low,SemanticCoefficientCodec.polynomial Semantic08Low,SemanticCoefficientCodec.polynomial Semantic09Low]
def pinnedSemanticPoints : Fin 10 → WideExact := ![Semantic00Point,Semantic01Point,Semantic02Point,Semantic03Point,Semantic04Point,Semantic05Point,Semantic06Point,Semantic07Point,Semantic08Point,Semantic09Point]
def pinnedSemanticClaim : WideExact := (word 1782571314 573997052 373209414 628468459 0 0 0 0)
def pinnedSemanticLastValue : WideExact := (word 97765112 1541802242 1682355918 66352639 0 0 0 0)
/-- All ten sumcheck boundary equations and the exact last evaluation.
The terminal argument is the computed last value, not an assumed terminal join. -/
theorem pinned_semantic_polynomial_equations :
    R3SemanticEquationCore.Equations pinnedSemanticClaim pinnedSemanticLastValue
      pinnedSemanticPoints pinnedSemanticPolynomials := by
  refine ⟨?_,?_,?_⟩
  · exact Semantic00Boundary
  · intro j
    fin_cases j
    · change (OpeningPolynomialView.polynomial Semantic01Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic01Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic00Coefficients).eval Semantic00Point
      rw [Semantic00Polynomial]
      exact Semantic01Boundary
    · change (OpeningPolynomialView.polynomial Semantic02Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic02Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic01Coefficients).eval Semantic01Point
      rw [Semantic01Polynomial]
      exact Semantic02Boundary
    · change (OpeningPolynomialView.polynomial Semantic03Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic03Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic02Coefficients).eval Semantic02Point
      rw [Semantic02Polynomial]
      exact Semantic03Boundary
    · change (OpeningPolynomialView.polynomial Semantic04Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic04Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic03Coefficients).eval Semantic03Point
      rw [Semantic03Polynomial]
      exact Semantic04Boundary
    · change (OpeningPolynomialView.polynomial Semantic05Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic05Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic04Coefficients).eval Semantic04Point
      rw [Semantic04Polynomial]
      exact Semantic05Boundary
    · change (OpeningPolynomialView.polynomial Semantic06Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic06Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic05Coefficients).eval Semantic05Point
      rw [Semantic05Polynomial]
      exact Semantic06Boundary
    · change (OpeningPolynomialView.polynomial Semantic07Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic07Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic06Coefficients).eval Semantic06Point
      rw [Semantic06Polynomial]
      exact Semantic07Boundary
    · change (OpeningPolynomialView.polynomial Semantic08Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic08Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic07Coefficients).eval Semantic07Point
      rw [Semantic07Polynomial]
      exact Semantic08Boundary
    · change (OpeningPolynomialView.polynomial Semantic09Coefficients).eval 0 +
        (OpeningPolynomialView.polynomial Semantic09Coefficients).eval 1 =
        (OpeningPolynomialView.polynomial Semantic08Coefficients).eval Semantic08Point
      rw [Semantic08Polynomial]
      exact Semantic09Boundary
  · exact Semantic09Polynomial
/-- Coefficients in these equations are the actual stored parser's reads. -/
theorem pinned_semantic_coefficients_read (i : Fin 10) :
    ∃ c : SemanticCoefficientCodec.Coefficients,
      SemanticRecordCodec.decode ⟨15+i.val,by omega⟩ (rowBytes pinnedParsed (15+i.val)) =
        some ⟨.polynomial c,by change 15 ≤ 15+i.val; omega⟩ ∧
      SemanticCoefficientCodec.polynomial c = pinnedSemanticPolynomials i := by
  fin_cases i
  · exact ⟨Semantic00Low,Semantic00Decode,rfl⟩
  · exact ⟨Semantic01Low,Semantic01Decode,rfl⟩
  · exact ⟨Semantic02Low,Semantic02Decode,rfl⟩
  · exact ⟨Semantic03Low,Semantic03Decode,rfl⟩
  · exact ⟨Semantic04Low,Semantic04Decode,rfl⟩
  · exact ⟨Semantic05Low,Semantic05Decode,rfl⟩
  · exact ⟨Semantic06Low,Semantic06Decode,rfl⟩
  · exact ⟨Semantic07Low,Semantic07Decode,rfl⟩
  · exact ⟨Semantic08Low,Semantic08Decode,rfl⟩
  · exact ⟨Semantic09Low,Semantic09Decode,rfl⟩
/-- The points are read from the actual forty-row transcript under finite
recorded agreement. Real SHA-256 agreement is MEASURED, not proved. -/
theorem pinned_semantic_points_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (i : Fin 10) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds (15+i.val) =
      some (pinnedSemanticPoints i) := by
  fin_cases i
  · exact SemanticDigits00Actual D E H h
  · exact SemanticDigits01Actual D E H h
  · exact SemanticDigits02Actual D E H h
  · exact SemanticDigits03Actual D E H h
  · exact SemanticDigits04Actual D E H h
  · exact SemanticDigits05Actual D E H h
  · exact SemanticDigits06Actual D E H h
  · exact SemanticDigits07Actual D E H h
  · exact SemanticDigits08Actual D E H h
  · exact SemanticDigits09Actual D E H h
#print axioms pinned_semantic_polynomial_equations
#print axioms pinned_semantic_coefficients_read
#print axioms pinned_semantic_points_of_recorded
end AspisRefine.PinnedArithmetic
