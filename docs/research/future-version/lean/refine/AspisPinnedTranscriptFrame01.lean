import AspisPinnedSemanticMessage01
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
theorem frame01Model_bytes : rowBytes pinnedParsed 1 = sem01MessageBytes := by
  change (pinnedParsed.semantic[1]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem01Logical_bytes
theorem frame01Bound : sem01MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem01MessageBytes.length ≤ 3717
  simp only [sem01MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row01Carrier : SelectedTranscriptParams.Message := ⟨sem01MessageBytes,frame01Bound⟩
theorem row01Erased : LiteralTranscript.erase (pinnedInput.proof 1) = .payload row01Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 1) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (1:Nat) ≠ 0), ite_eq_left (by omega : (1:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame01Model_bytes]
  have bounded : Messages.bounded sem01MessageBytes = row01Carrier := Subtype.ext (Messages.bounded_exact _ frame01Bound)
  rw [bounded]
  rfl
def frame01ConcreteAtom000 : Bytes := octets [54,208,234,45,112,238,34,207,190,61,230,111,221,225,77,6,22,72,56,200,31,238,3,181,99,119,81,27,56,244,153,30]
theorem frame01ConcreteAtom000_length : frame01ConcreteAtom000.length = 32 := by rfl
def frame01ConcreteAtom001 : Bytes := octets [0,161]
theorem frame01ConcreteAtom001_length : frame01ConcreteAtom001.length = 2 := by rfl
def frame01ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame01ConcreteAtom002_length : frame01ConcreteAtom002.length = 5 := by rfl
def frame01ConcreteAtom003 : Bytes := octets [54,208,234,45,112,238,34,207,190,61,230,111,221,225,77,6,22,72,56,200,31,238,3,181,99,119,81,27,56,244,153,30,0,161,0,0,0,0,0]
theorem frame01ConcreteAtom003_length : frame01ConcreteAtom003.length = 39 := by rfl
def frame01Concrete : Bytes := frame01ConcreteAtom000 ++ frame01ConcreteAtom001 ++ frame01ConcreteAtom002
def frame01ConcreteRight : Bytes := frame01ConcreteAtom003
theorem frame01ConcreteRight_source : request0004 = frame01ConcreteRight := by rfl
attribute [local irreducible] frame01ConcreteAtom000 frame01ConcreteAtom001 frame01ConcreteAtom002 frame01ConcreteAtom003
theorem frame01ConcreteCell000 : slice frame01Concrete 0 64 = slice frame01ConcreteRight 0 64 := by
  simp only [slice, frame01Concrete, frame01ConcreteRight, frame01ConcreteAtom000, frame01ConcreteAtom001, frame01ConcreteAtom002, frame01ConcreteAtom003, frame01ConcreteAtom000_length, frame01ConcreteAtom001_length, frame01ConcreteAtom002_length, frame01ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame01Concrete_eq : frame01Concrete = request0004 := by
  rw [frame01ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame01Concrete, frame01ConcreteAtom000_length, frame01ConcreteAtom001_length, frame01ConcreteAtom002_length, frame01ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame01ConcreteRight, frame01ConcreteAtom000_length, frame01ConcreteAtom001_length, frame01ConcreteAtom002_length, frame01ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame01ConcreteCell000
attribute [local irreducible] sem01MessageBytes
theorem frame01Address : RawTranscriptFrameBytes.absorb reply0003 1 row01Carrier.val = request0004 := by
  have stateBytes : bytes reply0003 = octets [54,208,234,45,112,238,34,207,190,61,230,111,221,225,77,6,22,72,56,200,31,238,3,181,99,119,81,27,56,244,153,30] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row01Carrier sem01MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame01Concrete_eq
#print axioms row01Erased
#print axioms frame01Address
end AspisRefine.Pinned
