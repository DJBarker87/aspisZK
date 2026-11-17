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
def pinnedSemanticPolynomials (i : Fin 10) : Polynomial WideExact :=
  match i.val with
  | 0 => OpeningPolynomialView.polynomial Semantic00Coefficients
  | 1 => OpeningPolynomialView.polynomial Semantic01Coefficients
  | 2 => OpeningPolynomialView.polynomial Semantic02Coefficients
  | 3 => OpeningPolynomialView.polynomial Semantic03Coefficients
  | 4 => OpeningPolynomialView.polynomial Semantic04Coefficients
  | 5 => OpeningPolynomialView.polynomial Semantic05Coefficients
  | 6 => OpeningPolynomialView.polynomial Semantic06Coefficients
  | 7 => OpeningPolynomialView.polynomial Semantic07Coefficients
  | 8 => OpeningPolynomialView.polynomial Semantic08Coefficients
  | 9 => OpeningPolynomialView.polynomial Semantic09Coefficients
  | _ => 0
def pinnedSemanticPoints (i : Fin 10) : WideExact :=
  match i.val with
  | 0 => Semantic00Point
  | 1 => Semantic01Point
  | 2 => Semantic02Point
  | 3 => Semantic03Point
  | 4 => Semantic04Point
  | 5 => Semantic05Point
  | 6 => Semantic06Point
  | 7 => Semantic07Point
  | 8 => Semantic08Point
  | 9 => Semantic09Point
  | _ => 0
def pinnedSemanticClaim : WideExact := (word 1782571314 573997052 373209414 628468459 0 0 0 0)
def pinnedSemanticLastValue : WideExact := (word 97765112 1541802242 1682355918 66352639 0 0 0 0)
theorem pinned_semantic_polynomial00 : pinnedSemanticPolynomials ⟨0,by omega⟩ = OpeningPolynomialView.polynomial Semantic00Coefficients := by rfl
theorem pinned_semantic_point00 : pinnedSemanticPoints ⟨0,by omega⟩ = Semantic00Point := by rfl
theorem pinned_semantic_polynomial01 : pinnedSemanticPolynomials ⟨1,by omega⟩ = OpeningPolynomialView.polynomial Semantic01Coefficients := by rfl
theorem pinned_semantic_point01 : pinnedSemanticPoints ⟨1,by omega⟩ = Semantic01Point := by rfl
theorem pinned_semantic_polynomial02 : pinnedSemanticPolynomials ⟨2,by omega⟩ = OpeningPolynomialView.polynomial Semantic02Coefficients := by rfl
theorem pinned_semantic_point02 : pinnedSemanticPoints ⟨2,by omega⟩ = Semantic02Point := by rfl
theorem pinned_semantic_polynomial03 : pinnedSemanticPolynomials ⟨3,by omega⟩ = OpeningPolynomialView.polynomial Semantic03Coefficients := by rfl
theorem pinned_semantic_point03 : pinnedSemanticPoints ⟨3,by omega⟩ = Semantic03Point := by rfl
theorem pinned_semantic_polynomial04 : pinnedSemanticPolynomials ⟨4,by omega⟩ = OpeningPolynomialView.polynomial Semantic04Coefficients := by rfl
theorem pinned_semantic_point04 : pinnedSemanticPoints ⟨4,by omega⟩ = Semantic04Point := by rfl
theorem pinned_semantic_polynomial05 : pinnedSemanticPolynomials ⟨5,by omega⟩ = OpeningPolynomialView.polynomial Semantic05Coefficients := by rfl
theorem pinned_semantic_point05 : pinnedSemanticPoints ⟨5,by omega⟩ = Semantic05Point := by rfl
theorem pinned_semantic_polynomial06 : pinnedSemanticPolynomials ⟨6,by omega⟩ = OpeningPolynomialView.polynomial Semantic06Coefficients := by rfl
theorem pinned_semantic_point06 : pinnedSemanticPoints ⟨6,by omega⟩ = Semantic06Point := by rfl
theorem pinned_semantic_polynomial07 : pinnedSemanticPolynomials ⟨7,by omega⟩ = OpeningPolynomialView.polynomial Semantic07Coefficients := by rfl
theorem pinned_semantic_point07 : pinnedSemanticPoints ⟨7,by omega⟩ = Semantic07Point := by rfl
theorem pinned_semantic_polynomial08 : pinnedSemanticPolynomials ⟨8,by omega⟩ = OpeningPolynomialView.polynomial Semantic08Coefficients := by rfl
theorem pinned_semantic_point08 : pinnedSemanticPoints ⟨8,by omega⟩ = Semantic08Point := by rfl
theorem pinned_semantic_polynomial09 : pinnedSemanticPolynomials ⟨9,by omega⟩ = OpeningPolynomialView.polynomial Semantic09Coefficients := by rfl
theorem pinned_semantic_point09 : pinnedSemanticPoints ⟨9,by omega⟩ = Semantic09Point := by rfl
attribute [local irreducible] pinnedSemanticPolynomials pinnedSemanticPoints word
/-- All ten sumcheck boundary equations and the exact last evaluation.
The terminal argument is the computed last value, not an assumed terminal join. -/
theorem pinned_semantic_polynomial_equations :
    R3SemanticEquationCore.Equations pinnedSemanticClaim pinnedSemanticLastValue
      pinnedSemanticPoints pinnedSemanticPolynomials := by
  refine ⟨?_,?_,?_⟩
  · change (pinnedSemanticPolynomials ⟨0,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨0,by omega⟩).eval 1 = pinnedSemanticClaim
    rw [pinned_semantic_polynomial00,pinnedSemanticClaim]
    exact Semantic00Boundary
  · intro j
    fin_cases j
    · change (pinnedSemanticPolynomials ⟨1,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨1,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨0,by omega⟩).eval (pinnedSemanticPoints ⟨0,by omega⟩)
      rw [pinned_semantic_polynomial01,pinned_semantic_polynomial00,pinned_semantic_point00,Semantic00Polynomial]
      exact Semantic01Boundary
    · change (pinnedSemanticPolynomials ⟨2,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨2,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨1,by omega⟩).eval (pinnedSemanticPoints ⟨1,by omega⟩)
      rw [pinned_semantic_polynomial02,pinned_semantic_polynomial01,pinned_semantic_point01,Semantic01Polynomial]
      exact Semantic02Boundary
    · change (pinnedSemanticPolynomials ⟨3,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨3,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨2,by omega⟩).eval (pinnedSemanticPoints ⟨2,by omega⟩)
      rw [pinned_semantic_polynomial03,pinned_semantic_polynomial02,pinned_semantic_point02,Semantic02Polynomial]
      exact Semantic03Boundary
    · change (pinnedSemanticPolynomials ⟨4,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨4,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨3,by omega⟩).eval (pinnedSemanticPoints ⟨3,by omega⟩)
      rw [pinned_semantic_polynomial04,pinned_semantic_polynomial03,pinned_semantic_point03,Semantic03Polynomial]
      exact Semantic04Boundary
    · change (pinnedSemanticPolynomials ⟨5,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨5,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨4,by omega⟩).eval (pinnedSemanticPoints ⟨4,by omega⟩)
      rw [pinned_semantic_polynomial05,pinned_semantic_polynomial04,pinned_semantic_point04,Semantic04Polynomial]
      exact Semantic05Boundary
    · change (pinnedSemanticPolynomials ⟨6,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨6,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨5,by omega⟩).eval (pinnedSemanticPoints ⟨5,by omega⟩)
      rw [pinned_semantic_polynomial06,pinned_semantic_polynomial05,pinned_semantic_point05,Semantic05Polynomial]
      exact Semantic06Boundary
    · change (pinnedSemanticPolynomials ⟨7,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨7,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨6,by omega⟩).eval (pinnedSemanticPoints ⟨6,by omega⟩)
      rw [pinned_semantic_polynomial07,pinned_semantic_polynomial06,pinned_semantic_point06,Semantic06Polynomial]
      exact Semantic07Boundary
    · change (pinnedSemanticPolynomials ⟨8,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨8,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨7,by omega⟩).eval (pinnedSemanticPoints ⟨7,by omega⟩)
      rw [pinned_semantic_polynomial08,pinned_semantic_polynomial07,pinned_semantic_point07,Semantic07Polynomial]
      exact Semantic08Boundary
    · change (pinnedSemanticPolynomials ⟨9,by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨9,by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨8,by omega⟩).eval (pinnedSemanticPoints ⟨8,by omega⟩)
      rw [pinned_semantic_polynomial09,pinned_semantic_polynomial08,pinned_semantic_point08,Semantic08Polynomial]
      exact Semantic09Boundary
  · change (pinnedSemanticPolynomials ⟨9,by omega⟩).eval (pinnedSemanticPoints ⟨9,by omega⟩) = pinnedSemanticLastValue
    rw [pinned_semantic_polynomial09,pinned_semantic_point09,pinnedSemanticLastValue]
    exact Semantic09Polynomial
/-- Coefficients in these equations are the actual stored parser's reads. -/
theorem pinned_semantic_coefficients_read (i : Fin 10) :
    ∃ c : SemanticCoefficientCodec.Coefficients,
      SemanticRecordCodec.decode ⟨15+i.val,by omega⟩ (rowBytes pinnedParsed (15+i.val)) =
        some ⟨.polynomial c,by change 15 ≤ 15+i.val; omega⟩ ∧
      SemanticCoefficientCodec.polynomial c = pinnedSemanticPolynomials i := by
  fin_cases i
  · exact ⟨Semantic00Low,Semantic00Decode,Semantic00PolynomialModel.trans pinned_semantic_polynomial00.symm⟩
  · exact ⟨Semantic01Low,Semantic01Decode,Semantic01PolynomialModel.trans pinned_semantic_polynomial01.symm⟩
  · exact ⟨Semantic02Low,Semantic02Decode,Semantic02PolynomialModel.trans pinned_semantic_polynomial02.symm⟩
  · exact ⟨Semantic03Low,Semantic03Decode,Semantic03PolynomialModel.trans pinned_semantic_polynomial03.symm⟩
  · exact ⟨Semantic04Low,Semantic04Decode,Semantic04PolynomialModel.trans pinned_semantic_polynomial04.symm⟩
  · exact ⟨Semantic05Low,Semantic05Decode,Semantic05PolynomialModel.trans pinned_semantic_polynomial05.symm⟩
  · exact ⟨Semantic06Low,Semantic06Decode,Semantic06PolynomialModel.trans pinned_semantic_polynomial06.symm⟩
  · exact ⟨Semantic07Low,Semantic07Decode,Semantic07PolynomialModel.trans pinned_semantic_polynomial07.symm⟩
  · exact ⟨Semantic08Low,Semantic08Decode,Semantic08PolynomialModel.trans pinned_semantic_polynomial08.symm⟩
  · exact ⟨Semantic09Low,Semantic09Decode,Semantic09PolynomialModel.trans pinned_semantic_polynomial09.symm⟩
/-- The points are read from the actual forty-row transcript under finite
recorded agreement. Real SHA-256 agreement is MEASURED, not proved. -/
theorem pinned_semantic_points_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (i : Fin 10) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds (15+i.val) =
      some (pinnedSemanticPoints i) := by
  fin_cases i
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 15 = some (pinnedSemanticPoints ⟨0,by omega⟩)
    rw [pinned_semantic_point00]
    exact SemanticDigits00Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 16 = some (pinnedSemanticPoints ⟨1,by omega⟩)
    rw [pinned_semantic_point01]
    exact SemanticDigits01Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 17 = some (pinnedSemanticPoints ⟨2,by omega⟩)
    rw [pinned_semantic_point02]
    exact SemanticDigits02Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 18 = some (pinnedSemanticPoints ⟨3,by omega⟩)
    rw [pinned_semantic_point03]
    exact SemanticDigits03Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 19 = some (pinnedSemanticPoints ⟨4,by omega⟩)
    rw [pinned_semantic_point04]
    exact SemanticDigits04Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 20 = some (pinnedSemanticPoints ⟨5,by omega⟩)
    rw [pinned_semantic_point05]
    exact SemanticDigits05Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 21 = some (pinnedSemanticPoints ⟨6,by omega⟩)
    rw [pinned_semantic_point06]
    exact SemanticDigits06Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 22 = some (pinnedSemanticPoints ⟨7,by omega⟩)
    rw [pinned_semantic_point07]
    exact SemanticDigits07Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 23 = some (pinnedSemanticPoints ⟨8,by omega⟩)
    rw [pinned_semantic_point08]
    exact SemanticDigits08Actual D E H h
  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds 24 = some (pinnedSemanticPoints ⟨9,by omega⟩)
    rw [pinned_semantic_point09]
    exact SemanticDigits09Actual D E H h
#print axioms pinned_semantic_polynomial_equations
#print axioms pinned_semantic_coefficients_read
#print axioms pinned_semantic_points_of_recorded
end AspisRefine.PinnedArithmetic
