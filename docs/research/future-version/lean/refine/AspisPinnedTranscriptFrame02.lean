import AspisPinnedSemanticMessage02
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
theorem frame02Model_bytes : rowBytes pinnedParsed 2 = sem02MessageBytes := by
  change (pinnedParsed.semantic[2]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem02Logical_bytes
theorem frame02Bound : sem02MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem02MessageBytes.length ≤ 3717
  simp only [sem02MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row02Carrier : SelectedTranscriptParams.Message := ⟨sem02MessageBytes,frame02Bound⟩
theorem row02Erased : LiteralTranscript.erase (pinnedInput.proof 2) = .payload row02Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 2) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (2:Nat) ≠ 0), ite_eq_left (by omega : (2:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame02Model_bytes]
  have bounded : Messages.bounded sem02MessageBytes = row02Carrier := Subtype.ext (Messages.bounded_exact _ frame02Bound)
  rw [bounded]
  rfl
def frame02ConcreteAtom000 : Bytes := octets [119,182,253,100,71,107,2,198,179,4,89,236,75,59,192,21,98,66,129,99,75,160,116,49,208,42,177,72,181,5,141,213]
theorem frame02ConcreteAtom000_length : frame02ConcreteAtom000.length = 32 := by rfl
def frame02ConcreteAtom001 : Bytes := octets [0,162]
theorem frame02ConcreteAtom001_length : frame02ConcreteAtom001.length = 2 := by rfl
def frame02ConcreteAtom002 : Bytes := octets [1,32,0,0,0,107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem frame02ConcreteAtom002_length : frame02ConcreteAtom002.length = 37 := by rfl
def frame02ConcreteAtom003 : Bytes := octets [119,182,253,100,71,107,2,198,179,4,89,236,75,59,192,21,98,66,129,99,75,160,116,49,208,42,177,72,181,5,141,213,0,162,1,32,0,0,0,107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem frame02ConcreteAtom003_length : frame02ConcreteAtom003.length = 71 := by rfl
def frame02Concrete : Bytes := frame02ConcreteAtom000 ++ frame02ConcreteAtom001 ++ frame02ConcreteAtom002
def frame02ConcreteRight : Bytes := frame02ConcreteAtom003
theorem frame02ConcreteRight_source : request0007 = frame02ConcreteRight := by rfl
attribute [local irreducible] frame02ConcreteAtom000 frame02ConcreteAtom001 frame02ConcreteAtom002 frame02ConcreteAtom003
theorem frame02ConcreteCell000 : slice frame02Concrete 0 64 = slice frame02ConcreteRight 0 64 := by
  simp only [slice, frame02Concrete, frame02ConcreteRight, frame02ConcreteAtom000, frame02ConcreteAtom001, frame02ConcreteAtom002, frame02ConcreteAtom003, frame02ConcreteAtom000_length, frame02ConcreteAtom001_length, frame02ConcreteAtom002_length, frame02ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame02ConcreteCell001 : slice frame02Concrete 64 64 = slice frame02ConcreteRight 64 64 := by
  have dL0 : frame02ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame02ConcreteAtom000_length] <;> omega)
  have dL1 : frame02ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame02ConcreteAtom001_length] <;> omega)
  simp only [slice, frame02Concrete, frame02ConcreteRight, frame02ConcreteAtom002, frame02ConcreteAtom003, frame02ConcreteAtom000_length, frame02ConcreteAtom001_length, frame02ConcreteAtom002_length, frame02ConcreteAtom003_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame02Concrete_eq : frame02Concrete = request0007 := by
  rw [frame02ConcreteRight_source]
  apply eq_from_slices 2 64 _ _ (by simp only [frame02Concrete, frame02ConcreteAtom000_length, frame02ConcreteAtom001_length, frame02ConcreteAtom002_length, frame02ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame02ConcreteRight, frame02ConcreteAtom000_length, frame02ConcreteAtom001_length, frame02ConcreteAtom002_length, frame02ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame02ConcreteCell000
  · exact frame02ConcreteCell001
attribute [local irreducible] sem02MessageBytes
theorem frame02Address : RawTranscriptFrameBytes.absorb reply0006 2 row02Carrier.val = request0007 := by
  have stateBytes : bytes reply0006 = octets [119,182,253,100,71,107,2,198,179,4,89,236,75,59,192,21,98,66,129,99,75,160,116,49,208,42,177,72,181,5,141,213] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row02Carrier sem02MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame02Concrete_eq
#print axioms row02Erased
#print axioms frame02Address
end AspisRefine.Pinned
