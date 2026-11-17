import AspisPinnedSemanticMessage12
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
theorem frame12Model_bytes : rowBytes pinnedParsed 12 = sem12MessageBytes := by
  change (pinnedParsed.semantic[12]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem12Logical_bytes
theorem frame12Bound : sem12MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem12MessageBytes.length ≤ 3717
  simp only [sem12MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row12Carrier : SelectedTranscriptParams.Message := ⟨sem12MessageBytes,frame12Bound⟩
theorem row12Erased : LiteralTranscript.erase (pinnedInput.proof 12) = .payload row12Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 12) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (12:Nat) ≠ 0), ite_eq_left (by omega : (12:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame12Model_bytes]
  have bounded : Messages.bounded sem12MessageBytes = row12Carrier := Subtype.ext (Messages.bounded_exact _ frame12Bound)
  rw [bounded]
  rfl
def frame12ConcreteAtom000 : Bytes := octets [137,189,97,64,103,239,109,148,155,179,8,181,38,3,123,19,90,28,77,138,40,187,153,89,144,155,6,26,204,136,8,231]
theorem frame12ConcreteAtom000_length : frame12ConcreteAtom000.length = 32 := by rfl
def frame12ConcreteAtom001 : Bytes := octets [0,172]
theorem frame12ConcreteAtom001_length : frame12ConcreteAtom001.length = 2 := by rfl
def frame12ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame12ConcreteAtom002_length : frame12ConcreteAtom002.length = 5 := by rfl
def frame12ConcreteAtom003 : Bytes := octets [137,189,97,64,103,239,109,148,155,179,8,181,38,3,123,19,90,28,77,138,40,187,153,89,144,155,6,26,204,136,8,231,0,172,0,0,0,0,0]
theorem frame12ConcreteAtom003_length : frame12ConcreteAtom003.length = 39 := by rfl
def frame12Concrete : Bytes := frame12ConcreteAtom000 ++ frame12ConcreteAtom001 ++ frame12ConcreteAtom002
def frame12ConcreteRight : Bytes := frame12ConcreteAtom003
theorem frame12ConcreteRight_source : request0037 = frame12ConcreteRight := by rfl
attribute [local irreducible] frame12ConcreteAtom000 frame12ConcreteAtom001 frame12ConcreteAtom002 frame12ConcreteAtom003
theorem frame12ConcreteCell000 : slice frame12Concrete 0 64 = slice frame12ConcreteRight 0 64 := by
  simp only [slice, frame12Concrete, frame12ConcreteRight, frame12ConcreteAtom000, frame12ConcreteAtom001, frame12ConcreteAtom002, frame12ConcreteAtom003, frame12ConcreteAtom000_length, frame12ConcreteAtom001_length, frame12ConcreteAtom002_length, frame12ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame12Concrete_eq : frame12Concrete = request0037 := by
  rw [frame12ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame12Concrete, frame12ConcreteAtom000_length, frame12ConcreteAtom001_length, frame12ConcreteAtom002_length, frame12ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame12ConcreteRight, frame12ConcreteAtom000_length, frame12ConcreteAtom001_length, frame12ConcreteAtom002_length, frame12ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame12ConcreteCell000
attribute [local irreducible] sem12MessageBytes
theorem frame12Address : RawTranscriptFrameBytes.absorb reply0036 12 row12Carrier.val = request0037 := by
  have stateBytes : bytes reply0036 = octets [137,189,97,64,103,239,109,148,155,179,8,181,38,3,123,19,90,28,77,138,40,187,153,89,144,155,6,26,204,136,8,231] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row12Carrier sem12MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame12Concrete_eq
#print axioms row12Erased
#print axioms frame12Address
end AspisRefine.Pinned
