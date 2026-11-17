"""Assemble stored semantic boundary and actual challenge certificates."""
from pathlib import Path
import json,sys
p=Path('docs/research/future-version');o=p/'lean/refine';d=json.loads((p/'refine/P3-JOIN-R36-ARITHMETIC-DATA.json').read_text())
s=''.join(f'import AspisPinnedBoundarySemantic{i:02}\nimport AspisPinnedCoefficientRead{i:02}\nimport AspisPinnedSemanticDigits{i:02}\n' for i in range(10))
s+='''/-! Stored semantic-polynomial certificates and their actual reached challenge
reads. The final polynomial value is explicit; equality with the model's
semantic terminal function is a separate obligation. This is not acceptance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned
'''
w=lambda a:'(word '+' '.join(map(str,a))+')'
s+='def pinnedSemanticPolynomials (i : Fin 10) : Polynomial WideExact :=\n  match i.val with\n'
for i in range(10):s+=f'  | {i} => OpeningPolynomialView.polynomial Semantic{i:02}Coefficients\n'
s+='  | _ => 0\n'
s+='def pinnedSemanticPoints (i : Fin 10) : WideExact :=\n  match i.val with\n'
for i in range(10):s+=f'  | {i} => Semantic{i:02}Point\n'
s+='  | _ => 0\n'
s+='def pinnedSemanticClaim : WideExact := '+w([1331167883,278441743,521958331,650578608,0,0,0,0])+'\n' if False else ''
# The boundary certificate's exact first claim comes directly from its source.
import re
claim=re.search(r'theorem Semantic00Boundary :.*?eval 1 = (\(word [0-9 ]+\)) :=', (o/'AspisPinnedBoundarySemantic00.lean').read_text(),re.S)[1]
s+='def pinnedSemanticClaim : WideExact := '+claim+'\n'
s+='def pinnedSemanticLastValue : WideExact := '+w(d[9]['value'])+'\n'
for i in range(10):
 s+=f'theorem pinned_semantic_polynomial{i:02} : pinnedSemanticPolynomials ⟨{i},by omega⟩ = OpeningPolynomialView.polynomial Semantic{i:02}Coefficients := by rfl\n'
 s+=f'theorem pinned_semantic_point{i:02} : pinnedSemanticPoints ⟨{i},by omega⟩ = Semantic{i:02}Point := by rfl\n'
s+='attribute [local irreducible] pinnedSemanticPolynomials pinnedSemanticPoints word\n'
s+='''/-- All ten sumcheck boundary equations and the exact last evaluation.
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
'''
for i in range(9):
 s+=f'    · change (pinnedSemanticPolynomials ⟨{i+1},by omega⟩).eval 0 + (pinnedSemanticPolynomials ⟨{i+1},by omega⟩).eval 1 = (pinnedSemanticPolynomials ⟨{i},by omega⟩).eval (pinnedSemanticPoints ⟨{i},by omega⟩)\n      rw [pinned_semantic_polynomial{i+1:02},pinned_semantic_polynomial{i:02},pinned_semantic_point{i:02},Semantic{i:02}Polynomial]\n      exact Semantic{i+1:02}Boundary\n'
s+='  · change (pinnedSemanticPolynomials ⟨9,by omega⟩).eval (pinnedSemanticPoints ⟨9,by omega⟩) = pinnedSemanticLastValue\n    rw [pinned_semantic_polynomial09,pinned_semantic_point09,pinnedSemanticLastValue]\n    exact Semantic09Polynomial\n'
s+='''/-- Coefficients in these equations are the actual stored parser's reads. -/
theorem pinned_semantic_coefficients_read (i : Fin 10) :
    ∃ c : SemanticCoefficientCodec.Coefficients,
      SemanticRecordCodec.decode ⟨15+i.val,by omega⟩ (rowBytes pinnedParsed (15+i.val)) =
        some ⟨.polynomial c,by change 15 ≤ 15+i.val; omega⟩ ∧
      SemanticCoefficientCodec.polynomial c = pinnedSemanticPolynomials i := by
  fin_cases i
'''
for i in range(10):s+=f'  · exact ⟨Semantic{i:02}Low,Semantic{i:02}Decode,Semantic{i:02}PolynomialModel.trans pinned_semantic_polynomial{i:02}.symm⟩\n'
s+='''/-- The points are read from the actual forty-row transcript under finite
recorded agreement. Real SHA-256 agreement is MEASURED, not proved. -/
theorem pinned_semantic_points_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H)
    (i : Fin 10) :
    LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds (15+i.val) =
      some (pinnedSemanticPoints i) := by
  fin_cases i
'''
for i in range(10):s+=f'  · change LiteralChallengeRead.ordinaryAt (pinnedTranscript D E H 40).rounds {15+i} = some (pinnedSemanticPoints ⟨{i},by omega⟩)\n    rw [pinned_semantic_point{i:02}]\n    exact SemanticDigits{i:02}Actual D E H h\n'
s+='''#print axioms pinned_semantic_polynomial_equations
#print axioms pinned_semantic_coefficients_read
#print axioms pinned_semantic_points_of_recorded
end AspisRefine.PinnedArithmetic
'''
target=o/'AspisPinnedSemanticArithmetic.lean'
if '--check' in sys.argv:assert target.read_text()==s
else:target.write_text(s)
print('Semantic arithmetic summary matches' if '--check' in sys.argv else 'Generated semantic arithmetic summary')
