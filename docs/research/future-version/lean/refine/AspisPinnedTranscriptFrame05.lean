import AspisPinnedSemanticMessage05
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
theorem frame05Model_bytes : rowBytes pinnedParsed 5 = sem05MessageBytes := by
  change (pinnedParsed.semantic[5]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem05Logical_bytes
theorem frame05Bound : sem05MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem05MessageBytes.length ≤ 3717
  simp only [sem05MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row05Carrier : SelectedTranscriptParams.Message := ⟨sem05MessageBytes,frame05Bound⟩
theorem row05Erased : LiteralTranscript.erase (pinnedInput.proof 5) = .payload row05Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 5) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (5:Nat) ≠ 0), ite_eq_left (by omega : (5:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame05Model_bytes]
  have bounded : Messages.bounded sem05MessageBytes = row05Carrier := Subtype.ext (Messages.bounded_exact _ frame05Bound)
  rw [bounded]
  rfl
def frame05ConcreteAtom000 : Bytes := octets [143,41,95,246,218,180,148,176,11,171,155,9,249,85,146,41,83,179,138,182,160,45,128,254,29,119,95,212,162,201,142,194]
theorem frame05ConcreteAtom000_length : frame05ConcreteAtom000.length = 32 := by rfl
def frame05ConcreteAtom001 : Bytes := octets [0,165]
theorem frame05ConcreteAtom001_length : frame05ConcreteAtom001.length = 2 := by rfl
def frame05ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame05ConcreteAtom002_length : frame05ConcreteAtom002.length = 5 := by rfl
def frame05ConcreteAtom003 : Bytes := octets [143,41,95,246,218,180,148,176,11,171,155,9,249,85,146,41,83,179,138,182,160,45,128,254,29,119,95,212,162,201,142,194,0,165,0,0,0,0,0]
theorem frame05ConcreteAtom003_length : frame05ConcreteAtom003.length = 39 := by rfl
def frame05Concrete : Bytes := frame05ConcreteAtom000 ++ frame05ConcreteAtom001 ++ frame05ConcreteAtom002
def frame05ConcreteRight : Bytes := frame05ConcreteAtom003
theorem frame05ConcreteRight_source : request0016 = frame05ConcreteRight := by rfl
attribute [local irreducible] frame05ConcreteAtom000 frame05ConcreteAtom001 frame05ConcreteAtom002 frame05ConcreteAtom003
theorem frame05ConcreteCell000 : slice frame05Concrete 0 64 = slice frame05ConcreteRight 0 64 := by
  simp only [slice, frame05Concrete, frame05ConcreteRight, frame05ConcreteAtom000, frame05ConcreteAtom001, frame05ConcreteAtom002, frame05ConcreteAtom003, frame05ConcreteAtom000_length, frame05ConcreteAtom001_length, frame05ConcreteAtom002_length, frame05ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame05Concrete_eq : frame05Concrete = request0016 := by
  rw [frame05ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame05Concrete, frame05ConcreteAtom000_length, frame05ConcreteAtom001_length, frame05ConcreteAtom002_length, frame05ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame05ConcreteRight, frame05ConcreteAtom000_length, frame05ConcreteAtom001_length, frame05ConcreteAtom002_length, frame05ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame05ConcreteCell000
attribute [local irreducible] sem05MessageBytes
theorem frame05Address : RawTranscriptFrameBytes.absorb reply0015 5 row05Carrier.val = request0016 := by
  have stateBytes : bytes reply0015 = octets [143,41,95,246,218,180,148,176,11,171,155,9,249,85,146,41,83,179,138,182,160,45,128,254,29,119,95,212,162,201,142,194] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row05Carrier sem05MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame05Concrete_eq
#print axioms row05Erased
#print axioms frame05Address
end AspisRefine.Pinned
