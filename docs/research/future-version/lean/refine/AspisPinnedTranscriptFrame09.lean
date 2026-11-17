import AspisPinnedSemanticMessage09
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
theorem frame09Model_bytes : rowBytes pinnedParsed 9 = sem09MessageBytes := by
  change (pinnedParsed.semantic[9]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem09Logical_bytes
theorem frame09Bound : sem09MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem09MessageBytes.length ≤ 3717
  simp only [sem09MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row09Carrier : SelectedTranscriptParams.Message := ⟨sem09MessageBytes,frame09Bound⟩
theorem row09Erased : LiteralTranscript.erase (pinnedInput.proof 9) = .payload row09Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 9) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (9:Nat) ≠ 0), ite_eq_left (by omega : (9:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame09Model_bytes]
  have bounded : Messages.bounded sem09MessageBytes = row09Carrier := Subtype.ext (Messages.bounded_exact _ frame09Bound)
  rw [bounded]
  rfl
def frame09ConcreteAtom000 : Bytes := octets [31,82,98,31,219,191,191,109,43,51,26,200,203,9,84,154,149,52,121,159,210,71,243,55,42,131,118,77,2,131,2,202]
theorem frame09ConcreteAtom000_length : frame09ConcreteAtom000.length = 32 := by rfl
def frame09ConcreteAtom001 : Bytes := octets [0,169]
theorem frame09ConcreteAtom001_length : frame09ConcreteAtom001.length = 2 := by rfl
def frame09ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame09ConcreteAtom002_length : frame09ConcreteAtom002.length = 5 := by rfl
def frame09ConcreteAtom003 : Bytes := octets [31,82,98,31,219,191,191,109,43,51,26,200,203,9,84,154,149,52,121,159,210,71,243,55,42,131,118,77,2,131,2,202,0,169,0,0,0,0,0]
theorem frame09ConcreteAtom003_length : frame09ConcreteAtom003.length = 39 := by rfl
def frame09Concrete : Bytes := frame09ConcreteAtom000 ++ frame09ConcreteAtom001 ++ frame09ConcreteAtom002
def frame09ConcreteRight : Bytes := frame09ConcreteAtom003
theorem frame09ConcreteRight_source : request0028 = frame09ConcreteRight := by rfl
attribute [local irreducible] frame09ConcreteAtom000 frame09ConcreteAtom001 frame09ConcreteAtom002 frame09ConcreteAtom003
theorem frame09ConcreteCell000 : slice frame09Concrete 0 64 = slice frame09ConcreteRight 0 64 := by
  simp only [slice, frame09Concrete, frame09ConcreteRight, frame09ConcreteAtom000, frame09ConcreteAtom001, frame09ConcreteAtom002, frame09ConcreteAtom003, frame09ConcreteAtom000_length, frame09ConcreteAtom001_length, frame09ConcreteAtom002_length, frame09ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame09Concrete_eq : frame09Concrete = request0028 := by
  rw [frame09ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame09Concrete, frame09ConcreteAtom000_length, frame09ConcreteAtom001_length, frame09ConcreteAtom002_length, frame09ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame09ConcreteRight, frame09ConcreteAtom000_length, frame09ConcreteAtom001_length, frame09ConcreteAtom002_length, frame09ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame09ConcreteCell000
attribute [local irreducible] sem09MessageBytes
theorem frame09Address : RawTranscriptFrameBytes.absorb reply0027 9 row09Carrier.val = request0028 := by
  have stateBytes : bytes reply0027 = octets [31,82,98,31,219,191,191,109,43,51,26,200,203,9,84,154,149,52,121,159,210,71,243,55,42,131,118,77,2,131,2,202] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row09Carrier sem09MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame09Concrete_eq
#print axioms row09Erased
#print axioms frame09Address
end AspisRefine.Pinned
