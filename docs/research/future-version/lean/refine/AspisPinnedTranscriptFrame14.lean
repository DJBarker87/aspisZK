import AspisPinnedSemanticMessage14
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
theorem frame14Model_bytes : rowBytes pinnedParsed 14 = sem14MessageBytes := by
  change (pinnedParsed.semantic[14]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem14Logical_bytes
theorem frame14Bound : sem14MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem14MessageBytes.length ≤ 3717
  simp only [sem14MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row14Carrier : SelectedTranscriptParams.Message := ⟨sem14MessageBytes,frame14Bound⟩
theorem row14Erased : LiteralTranscript.erase (pinnedInput.proof 14) = .payload row14Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 14) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (14:Nat) ≠ 0), ite_eq_left (by omega : (14:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame14Model_bytes]
  have bounded : Messages.bounded sem14MessageBytes = row14Carrier := Subtype.ext (Messages.bounded_exact _ frame14Bound)
  rw [bounded]
  rfl
def frame14ConcreteAtom000 : Bytes := octets [36,169,125,163,246,27,76,205,146,13,75,199,245,204,176,145,26,22,179,92,145,124,182,188,250,163,221,143,80,224,40,183]
theorem frame14ConcreteAtom000_length : frame14ConcreteAtom000.length = 32 := by rfl
def frame14ConcreteAtom001 : Bytes := octets [0,174]
theorem frame14ConcreteAtom001_length : frame14ConcreteAtom001.length = 2 := by rfl
def frame14ConcreteAtom002 : Bytes := octets [3,32,0,0,0,50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame14ConcreteAtom002_length : frame14ConcreteAtom002.length = 37 := by rfl
def frame14ConcreteAtom003 : Bytes := octets [36,169,125,163,246,27,76,205,146,13,75,199,245,204,176,145,26,22,179,92,145,124,182,188,250,163,221,143,80,224,40,183,0,174,3,32,0,0,0,50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame14ConcreteAtom003_length : frame14ConcreteAtom003.length = 71 := by rfl
def frame14Concrete : Bytes := frame14ConcreteAtom000 ++ frame14ConcreteAtom001 ++ frame14ConcreteAtom002
def frame14ConcreteRight : Bytes := frame14ConcreteAtom003
theorem frame14ConcreteRight_source : request0043 = frame14ConcreteRight := by rfl
attribute [local irreducible] frame14ConcreteAtom000 frame14ConcreteAtom001 frame14ConcreteAtom002 frame14ConcreteAtom003
theorem frame14ConcreteCell000 : slice frame14Concrete 0 64 = slice frame14ConcreteRight 0 64 := by
  simp only [slice, frame14Concrete, frame14ConcreteRight, frame14ConcreteAtom000, frame14ConcreteAtom001, frame14ConcreteAtom002, frame14ConcreteAtom003, frame14ConcreteAtom000_length, frame14ConcreteAtom001_length, frame14ConcreteAtom002_length, frame14ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame14ConcreteCell001 : slice frame14Concrete 64 64 = slice frame14ConcreteRight 64 64 := by
  have dL0 : frame14ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame14ConcreteAtom000_length] <;> omega)
  have dL1 : frame14ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame14ConcreteAtom001_length] <;> omega)
  simp only [slice, frame14Concrete, frame14ConcreteRight, frame14ConcreteAtom002, frame14ConcreteAtom003, frame14ConcreteAtom000_length, frame14ConcreteAtom001_length, frame14ConcreteAtom002_length, frame14ConcreteAtom003_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame14Concrete_eq : frame14Concrete = request0043 := by
  rw [frame14ConcreteRight_source]
  apply eq_from_slices 2 64 _ _ (by simp only [frame14Concrete, frame14ConcreteAtom000_length, frame14ConcreteAtom001_length, frame14ConcreteAtom002_length, frame14ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame14ConcreteRight, frame14ConcreteAtom000_length, frame14ConcreteAtom001_length, frame14ConcreteAtom002_length, frame14ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame14ConcreteCell000
  · exact frame14ConcreteCell001
attribute [local irreducible] sem14MessageBytes
theorem frame14Address : RawTranscriptFrameBytes.absorb reply0042 14 row14Carrier.val = request0043 := by
  have stateBytes : bytes reply0042 = octets [36,169,125,163,246,27,76,205,146,13,75,199,245,204,176,145,26,22,179,92,145,124,182,188,250,163,221,143,80,224,40,183] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row14Carrier sem14MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame14Concrete_eq
#print axioms row14Erased
#print axioms frame14Address
end AspisRefine.Pinned
