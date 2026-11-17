import AspisPinnedSemanticMessage03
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
theorem frame03Model_bytes : rowBytes pinnedParsed 3 = sem03MessageBytes := by
  change (pinnedParsed.semantic[3]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem03Logical_bytes
theorem frame03Bound : sem03MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem03MessageBytes.length ≤ 3717
  simp only [sem03MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row03Carrier : SelectedTranscriptParams.Message := ⟨sem03MessageBytes,frame03Bound⟩
theorem row03Erased : LiteralTranscript.erase (pinnedInput.proof 3) = .payload row03Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 3) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (3:Nat) ≠ 0), ite_eq_left (by omega : (3:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame03Model_bytes]
  have bounded : Messages.bounded sem03MessageBytes = row03Carrier := Subtype.ext (Messages.bounded_exact _ frame03Bound)
  rw [bounded]
  rfl
def frame03ConcreteAtom000 : Bytes := octets [128,197,20,167,112,119,188,130,204,55,25,107,48,189,8,120,198,60,176,103,249,46,195,129,183,84,129,229,207,142,152,179]
theorem frame03ConcreteAtom000_length : frame03ConcreteAtom000.length = 32 := by rfl
def frame03ConcreteAtom001 : Bytes := octets [0,163]
theorem frame03ConcreteAtom001_length : frame03ConcreteAtom001.length = 2 := by rfl
def frame03ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame03ConcreteAtom002_length : frame03ConcreteAtom002.length = 5 := by rfl
def frame03ConcreteAtom003 : Bytes := octets [128,197,20,167,112,119,188,130,204,55,25,107,48,189,8,120,198,60,176,103,249,46,195,129,183,84,129,229,207,142,152,179,0,163,0,0,0,0,0]
theorem frame03ConcreteAtom003_length : frame03ConcreteAtom003.length = 39 := by rfl
def frame03Concrete : Bytes := frame03ConcreteAtom000 ++ frame03ConcreteAtom001 ++ frame03ConcreteAtom002
def frame03ConcreteRight : Bytes := frame03ConcreteAtom003
theorem frame03ConcreteRight_source : request0010 = frame03ConcreteRight := by rfl
attribute [local irreducible] frame03ConcreteAtom000 frame03ConcreteAtom001 frame03ConcreteAtom002 frame03ConcreteAtom003
theorem frame03ConcreteCell000 : slice frame03Concrete 0 64 = slice frame03ConcreteRight 0 64 := by
  simp only [slice, frame03Concrete, frame03ConcreteRight, frame03ConcreteAtom000, frame03ConcreteAtom001, frame03ConcreteAtom002, frame03ConcreteAtom003, frame03ConcreteAtom000_length, frame03ConcreteAtom001_length, frame03ConcreteAtom002_length, frame03ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame03Concrete_eq : frame03Concrete = request0010 := by
  rw [frame03ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame03Concrete, frame03ConcreteAtom000_length, frame03ConcreteAtom001_length, frame03ConcreteAtom002_length, frame03ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame03ConcreteRight, frame03ConcreteAtom000_length, frame03ConcreteAtom001_length, frame03ConcreteAtom002_length, frame03ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame03ConcreteCell000
attribute [local irreducible] sem03MessageBytes
theorem frame03Address : RawTranscriptFrameBytes.absorb reply0009 3 row03Carrier.val = request0010 := by
  have stateBytes : bytes reply0009 = octets [128,197,20,167,112,119,188,130,204,55,25,107,48,189,8,120,198,60,176,103,249,46,195,129,183,84,129,229,207,142,152,179] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row03Carrier sem03MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame03Concrete_eq
#print axioms row03Erased
#print axioms frame03Address
end AspisRefine.Pinned
