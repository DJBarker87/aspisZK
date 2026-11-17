import AspisPinnedOpeningMessage28
import AspisPinnedSemanticParse
import AspisPinnedRecordedAnswers
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows
theorem frame28Model_bytes : rowBytes pinnedParsed 28 = row28MessageBytes := row28Model_bytes
theorem frame28Bound : row28MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change row28MessageBytes.length ≤ 3717
  simp only [row28MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row28Carrier : SelectedTranscriptParams.Message := ⟨row28MessageBytes,frame28Bound⟩
theorem row28Erased : LiteralTranscript.erase (pinnedInput.proof 28) = .payload row28Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 28) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (28:Nat) ≠ 0), ite_eq_left (by omega : (28:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame28Model_bytes]
  have bounded : Messages.bounded row28MessageBytes = row28Carrier := Subtype.ext (Messages.bounded_exact _ frame28Bound)
  rw [bounded]
  rfl
def frame28ConcreteAtom000 : Bytes := octets [163,40,176,30,74,127,193,18,129,81,8,247,99,194,136,14,171,217,37,127,38,242,180,181,34,114,113,137,111,138,193,229]
theorem frame28ConcreteAtom000_length : frame28ConcreteAtom000.length = 32 := by rfl
def frame28ConcreteAtom001 : Bytes := octets [0,188]
theorem frame28ConcreteAtom001_length : frame28ConcreteAtom001.length = 2 := by rfl
def frame28ConcreteAtom002 : Bytes := octets [32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame28ConcreteAtom002_length : frame28ConcreteAtom002.length = 36 := by rfl
def frame28ConcreteAtom003 : Bytes := octets [163,40,176,30,74,127,193,18,129,81,8,247,99,194,136,14,171,217,37,127,38,242,180,181,34,114,113,137,111,138,193,229,0,188,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame28ConcreteAtom003_length : frame28ConcreteAtom003.length = 70 := by rfl
def frame28Concrete : Bytes := frame28ConcreteAtom000 ++ frame28ConcreteAtom001 ++ frame28ConcreteAtom002
def frame28ConcreteRight : Bytes := frame28ConcreteAtom003
theorem frame28ConcreteRight_source : request0086 = frame28ConcreteRight := by rfl
attribute [local irreducible] frame28ConcreteAtom000 frame28ConcreteAtom001 frame28ConcreteAtom002 frame28ConcreteAtom003
theorem frame28ConcreteCell000 : slice frame28Concrete 0 64 = slice frame28ConcreteRight 0 64 := by
  simp only [slice, frame28Concrete, frame28ConcreteRight, frame28ConcreteAtom000, frame28ConcreteAtom001, frame28ConcreteAtom002, frame28ConcreteAtom003, frame28ConcreteAtom000_length, frame28ConcreteAtom001_length, frame28ConcreteAtom002_length, frame28ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame28ConcreteCell001 : slice frame28Concrete 64 64 = slice frame28ConcreteRight 64 64 := by
  have dL0 : frame28ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame28ConcreteAtom000_length] <;> omega)
  have dL1 : frame28ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame28ConcreteAtom001_length] <;> omega)
  simp only [slice, frame28Concrete, frame28ConcreteRight, frame28ConcreteAtom002, frame28ConcreteAtom003, frame28ConcreteAtom000_length, frame28ConcreteAtom001_length, frame28ConcreteAtom002_length, frame28ConcreteAtom003_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame28Concrete_eq : frame28Concrete = request0086 := by
  rw [frame28ConcreteRight_source]
  apply eq_from_slices 2 64 _ _ (by simp only [frame28Concrete, frame28ConcreteAtom000_length, frame28ConcreteAtom001_length, frame28ConcreteAtom002_length, frame28ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame28ConcreteRight, frame28ConcreteAtom000_length, frame28ConcreteAtom001_length, frame28ConcreteAtom002_length, frame28ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame28ConcreteCell000
  · exact frame28ConcreteCell001
attribute [local irreducible] row28MessageBytes
theorem frame28Address : RawTranscriptFrameBytes.absorb reply0085 28 row28Carrier.val = request0086 := by
  have stateBytes : bytes reply0085 = octets [163,40,176,30,74,127,193,18,129,81,8,247,99,194,136,14,171,217,37,127,38,242,180,181,34,114,113,137,111,138,193,229] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row28Carrier row28MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame28Concrete_eq
#print axioms row28Erased
#print axioms frame28Address
end AspisRefine.Pinned
