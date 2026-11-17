import AspisPinnedSemanticMessage11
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
theorem frame11Model_bytes : rowBytes pinnedParsed 11 = sem11MessageBytes := by
  change (pinnedParsed.semantic[11]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem11Logical_bytes
theorem frame11Bound : sem11MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem11MessageBytes.length ≤ 3717
  simp only [sem11MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row11Carrier : SelectedTranscriptParams.Message := ⟨sem11MessageBytes,frame11Bound⟩
theorem row11Erased : LiteralTranscript.erase (pinnedInput.proof 11) = .payload row11Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 11) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (11:Nat) ≠ 0), ite_eq_left (by omega : (11:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame11Model_bytes]
  have bounded : Messages.bounded sem11MessageBytes = row11Carrier := Subtype.ext (Messages.bounded_exact _ frame11Bound)
  rw [bounded]
  rfl
def frame11ConcreteAtom000 : Bytes := octets [194,126,142,117,162,190,118,93,173,101,102,68,219,140,4,19,68,10,168,239,136,185,9,158,164,96,63,158,15,196,250,185]
theorem frame11ConcreteAtom000_length : frame11ConcreteAtom000.length = 32 := by rfl
def frame11ConcreteAtom001 : Bytes := octets [0,171]
theorem frame11ConcreteAtom001_length : frame11ConcreteAtom001.length = 2 := by rfl
def frame11ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame11ConcreteAtom002_length : frame11ConcreteAtom002.length = 5 := by rfl
def frame11ConcreteAtom003 : Bytes := octets [194,126,142,117,162,190,118,93,173,101,102,68,219,140,4,19,68,10,168,239,136,185,9,158,164,96,63,158,15,196,250,185,0,171,0,0,0,0,0]
theorem frame11ConcreteAtom003_length : frame11ConcreteAtom003.length = 39 := by rfl
def frame11Concrete : Bytes := frame11ConcreteAtom000 ++ frame11ConcreteAtom001 ++ frame11ConcreteAtom002
def frame11ConcreteRight : Bytes := frame11ConcreteAtom003
theorem frame11ConcreteRight_source : request0034 = frame11ConcreteRight := by rfl
attribute [local irreducible] frame11ConcreteAtom000 frame11ConcreteAtom001 frame11ConcreteAtom002 frame11ConcreteAtom003
theorem frame11ConcreteCell000 : slice frame11Concrete 0 64 = slice frame11ConcreteRight 0 64 := by
  simp only [slice, frame11Concrete, frame11ConcreteRight, frame11ConcreteAtom000, frame11ConcreteAtom001, frame11ConcreteAtom002, frame11ConcreteAtom003, frame11ConcreteAtom000_length, frame11ConcreteAtom001_length, frame11ConcreteAtom002_length, frame11ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame11Concrete_eq : frame11Concrete = request0034 := by
  rw [frame11ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame11Concrete, frame11ConcreteAtom000_length, frame11ConcreteAtom001_length, frame11ConcreteAtom002_length, frame11ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame11ConcreteRight, frame11ConcreteAtom000_length, frame11ConcreteAtom001_length, frame11ConcreteAtom002_length, frame11ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame11ConcreteCell000
attribute [local irreducible] sem11MessageBytes
theorem frame11Address : RawTranscriptFrameBytes.absorb reply0033 11 row11Carrier.val = request0034 := by
  have stateBytes : bytes reply0033 = octets [194,126,142,117,162,190,118,93,173,101,102,68,219,140,4,19,68,10,168,239,136,185,9,158,164,96,63,158,15,196,250,185] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row11Carrier sem11MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame11Concrete_eq
#print axioms row11Erased
#print axioms frame11Address
end AspisRefine.Pinned
